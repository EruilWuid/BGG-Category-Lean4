"""Create separate, allow-listed source and offline HTML archives after a successful build."""
from __future__ import annotations

import hashlib
from pathlib import Path
import tempfile
import zipfile

from book import Edition
from check_site import check_docs, check_site, ensure_public
from reading import sync_docs
from toolchain import ROOT, OUT, load, write
from verify import read_export, require, verified_snapshot, digest
from verso import binary_hash, rendered_files

DIST = ROOT / "dist"
SITE = ROOT / "site"
FILES = (
    "README.md", "CONTRIBUTING.md", "VERIFICATION.md", "LICENSE", "NOTICE", ".gitignore", ".gitattributes",
    "BGG.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "blueprint/BGGBlueprintMain.lean",
    "blueprint/lakefile.lean", "blueprint/lake-manifest.json", "blueprint/lean-toolchain",
    "blueprint/guide.json", "blueprint/module-notes.json", "blueprint/titles.json", "blueprint/contents.json",
    ".github/workflows/verify.yml", "verification/summary.json",
)


def inputs():
    files = {ROOT / n for n in FILES}
    files.update((ROOT / "BGG").rglob("*.lean"))
    for pattern in ("blueprint/BGGBlueprint/*.lean", "docs/*.md", "tools/*.py", "tools/*.lean",
                    "tools/*.cjs", "tools/web/*.css", "tools/web/*.js", "tools/web/*.svg"):
        files.update(ROOT.glob(pattern))
    for f in sorted(files):
        require(f.resolve().is_relative_to(ROOT) and not f.is_symlink() and f.is_file(), f"Missing input: {f}")
        text = f.read_text(encoding="utf-8-sig")
        ensure_public(f, text)
        name = f.relative_to(ROOT).as_posix()
        require(".lake/" not in name and not name.startswith("site/"), name)
        yield name, text.encode("utf-8")


def pack(target, source):
    """Fixed timestamps and LF text give deterministic archives for a given input tree."""
    target.parent.mkdir(exist_ok=True, parents=True)
    require(target.parent.resolve() == DIST and DIST.resolve().parent == ROOT, "Invalid archive location")
    with tempfile.NamedTemporaryFile(dir=DIST, suffix=".zip", delete=False) as handle:
        scratch = Path(handle.name)
    files = {}
    with zipfile.ZipFile(scratch, mode="w", compression=zipfile.ZIP_DEFLATED) as z:
        for name, blob in source:
            require(not (name.startswith("/") or "\\" in name or ".." in name.split("/")), name)
            require(name not in files, name)
            path = target.stem + "/" + name
            info = zipfile.ZipInfo(path, (2026, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, blob, compress_type=zipfile.ZIP_DEFLATED, compresslevel=6)
            files[name] = hashlib.sha256(blob).hexdigest()
    with zipfile.ZipFile(scratch) as z:
        require(len(z.infolist()) == len(files), "Incomplete archive")
        for p, sha in files.items():
            require(hashlib.sha256(z.read(target.stem + "/" + p)).hexdigest() == sha, f"Corrupt entry: {p}")
    scratch.replace(target)
    print(f"{target.name}: {len(files)} verified files, {target.stat().st_size:,} bytes")
    return binary_hash(target)


def website_inputs():
    for path in sorted(SITE.rglob("*")):
        if path.is_file():
            require(path.resolve().is_relative_to(SITE) and not path.is_symlink(), path)
            yield path.relative_to(SITE).as_posix(), path.read_bytes()


def make_sources():
    archive = DIST / "BGG-Book-source.zip"
    return archive, pack(archive, inputs())


def package():
    stats = verified_snapshot()
    book = Edition()
    sync_docs(book, read_export()[1], check=True)
    check_docs()
    check_site(SITE)
    require(load(SITE / "data/summary.json") == load(ROOT / "verification/summary.json"), "Summary mismatch")
    sources = load(SITE / "data/inputs.json")
    require(stats["inputs"] == sources["formal"], "Stale proof export")
    require(all(digest(ROOT / p) == h for p,h in sources["blueprint"].items()), "Stale book")
    require(all(digest(ROOT / p) == h for p,h in load(OUT / "docs/published.json").items()), "Rerun the website build")
    require(load(OUT / "docs/site-files.json") == rendered_files(SITE), "The generated site was modified")
    archive, digest_source = make_sources()
    require(binary_hash(SITE / "downloads" / archive.name) == digest_source, "Stale source download")
    path = DIST / "BGG-Book-site.zip"
    result = [digest_source + "  " + archive.name, pack(path, website_inputs()) + "  " + path.name]
    write(DIST / "SHA256SUMS.txt", "\n".join(result))
    print("\n".join(result))


if __name__ == "__main__":
    package()
