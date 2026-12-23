"""Build the Lean library, native Verso Blueprint, reading copies and static website."""
from __future__ import annotations

import argparse
from pathlib import Path
import tempfile
import re
import shutil
import sys
import uuid

from book import Edition
from chapters import render_book
from check_site import check_docs, check_site
from checks_page import checks_page
from layout import Site
from native import prepare_native
from package import make_sources
from reading import sync_docs
from reference import reference
from relations import relations
from toolchain import ROOT, OUT, BLUEPRINT, lake, lake_env, verso_packages, run, save, write
from verify import audit, read_export, require, verified_snapshot, digest
from verso import compile_book, checked_render, rendered_files


def test_examples():
    """Compile the README example and all seven uses of the library in a fresh Lean file."""
    text = (ROOT / "README.md").read_text(encoding="utf-8-sig")
    blocks = re.findall(r"^~~~lean\n(.*?)\n~~~$", text, re.M | re.S)
    require(blocks, "No README examples found")
    guide = (ROOT / "docs/examples.md").read_text(encoding="utf-8-sig")
    examples = re.findall(r"^~~~lean\n(.*?)\n~~~$", guide, re.M | re.S)
    require(len(examples) == 8 and examples[0].startswith("import BGG\n"), "Incomplete Lean walkthrough")
    blocks += [examples[0].removeprefix("import BGG\n"), *examples[1:]]
    snippet = OUT / "docs/Examples.lean"
    write(snippet, "\n\n".join(blocks))
    lake("env", "lean", "--threads=1", "--tstack=65536", snippet.relative_to(ROOT))


def public_sources():
    paths = [ROOT / f for f in ("README.md", "docs/examples.md", "CONTRIBUTING.md", "VERIFICATION.md", "LICENSE", "NOTICE")]
    for folder in ("tools", "tools/web", "blueprint", "blueprint/BGGBlueprint", ".github/workflows"):
        paths += [p for p in (ROOT / folder).iterdir() if p.is_file() and p.suffix != ".pyc"]
    return {p.relative_to(ROOT).as_posix():digest(p) for p in paths}


def build_pages(book, modules, api, stats, native, *, compare):
    OUT.mkdir(exist_ok=True, parents=True)
    stage = Path(tempfile.mkdtemp(prefix="site-", dir=OUT))
    print("Rendering a new edition in", stage, flush=True)
    prepare_native(native, stage, book, api)
    # Check the distribution after relocating sources and separating the bulky preview data.
    doc_env = lake_env(BLUEPRINT, verso_packages())
    vbp = shutil.which("vbp", path=doc_env["PATH"])
    require(vbp, "Native vbp unavailable for checking the distributed edition")
    run([vbp, "check", "--site", stage / "verso"], cwd=BLUEPRINT, env=doc_env)
    book.connect(stage / "verso", api)
    pages = Site(stage, book, api, modules, stats, native)
    render_book(pages)
    relations(pages)
    refs = reference(pages)
    checks_page(pages, refs, compare=compare)
    pages.finish_search()
    check_docs()
    archive, sha = make_sources()
    (stage / "downloads").mkdir(exist_ok=True)
    shutil.copyfile(archive, stage / "downloads" / archive.name)
    write(stage / "downloads/SHA256SUMS.txt", sha + "  " + archive.name)
    checks = check_site(stage)
    save(OUT / "docs/site-check.json", checks)
    return stage


def install(stage):
    """Keep earlier generated output. Never replace a directory with unrecognized content."""
    dest = ROOT / "site"
    require(OUT.resolve().parent == ROOT and stage.resolve().parent == OUT.resolve(),
            "Invalid staging directory")
    previous = None
    if dest.exists():
        require(dest.resolve().parent == ROOT and dest.resolve().name == "site" and not dest.is_symlink(),
                "Refusing to replace an indirect site path")
        require((dest / "data/summary.json").is_file() and (dest / "assets/mark.svg").is_file(),
                "The site folder is not a generated BGG site")
        previous = OUT / ("previous-site-" + uuid.uuid4().hex[:12])
        require(previous.resolve().parent == OUT.resolve(), "Invalid backup directory")
        dest.rename(previous)
    try:
        stage.rename(dest)
    except OSError:
        if previous and not dest.exists():
            previous.rename(dest)
        raise
    print("Website ready:", dest / "index.html", flush=True)


def publish(args):
    require(sys.version_info >= (3,10), "Python 3.10 or later is required")
    require(shutil.which("node"), "Install Node.js for the KaTeX pass")
    book = Edition()
    print(book.metrics(), flush=True)
    if not (args.reuse_lean or args.reuse_verso):
        audit(cache=args.cache)
    stats = verified_snapshot()
    modules, api = read_export()
    book.check_declarations(api)
    captured = public_sources()
    test_examples()
    sync_docs(book, api, check=args.check)
    native = checked_render() if args.reuse_verso else compile_book(force=args.force_docs)
    book.connect(native, api)
    stage = build_pages(book, modules, api, stats, native, compare=args.check)
    require(verified_snapshot() == stats and public_sources() == captured, "Inputs changed during publication")
    sync_docs(book, api, check=True)
    files = rendered_files(stage)
    install(stage)
    save(OUT / "docs/site-files.json", files)
    save(OUT / 'docs/published.json', captured)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--cache", action="store_true", help="Request the relevant mathlib cache before compiling.")
    mode.add_argument("--reuse-lean", action="store_true", help="Require a current audit receipt from tools/verify.py.")
    mode.add_argument("--reuse-verso", action="store_true", help="Require current audit and native Verso receipts.")
    mode.add_argument("--force-docs", action="store_true", help="Re-elaborate all document modules.")
    parser.add_argument("--check", action="store_true", help="Compare checked-in Markdown and report instead of writing them.")
    publish(parser.parse_args())
