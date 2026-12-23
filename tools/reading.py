"""Generate browsable GitHub reading copies and a Lean concordance from the Blueprint."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
from urllib.parse import quote

from book import Edition, TOKENS
from catalogue import AREAS, Catalogue
from toolchain import ROOT, BLUEPRINT, load, write
from verify import read_export, read_jsonl, require, verified_snapshot, REPORTS

GUIDE = BLUEPRINT / "guide.json"
DOCS = ROOT / "docs"
BT = chr(96)


def study_guide(book):
    guide = load(GUIDE)
    require(set(guide) == set(book.chapters), "Guide chapters")
    for key, chapter in book.chapters.items():
        labels = {b.label for b in chapter.statements}
        require(set(guide[key]["labels"]) <= labels, "Incorrect reading route in " + key)
        for label in guide[key]["labels"]:
            entry = guide[key]["entryPoints"][label]
            require(entry in book.statements[label].decls, f"Bad Lean entry point for {label}")
    return guide


def source_file(module):
    return module.replace(".", "/") + ".lean"


def lean_link(name, api):
    item = api[name]
    return f"[{BT}{name}{BT}](../{source_file(item['module'])}#L{item['line']})"


def anchor(label):
    return f'<a id="{label}"></a>'


def article_link(book, block):
    slug, mark = book.where(block)
    return f"{slug}.md#{mark}"


def section_link(sec):
    return f"{sec.slug}.md#{sec.tag}"


def md(book, raw):
    def replace(token):
        sign, tex, ref, caption, code, emphasis = token.groups()
        if sign == "$$":
            return "\n\n$$\n" + tex.strip() + "\n$$\n\n"
        if sign:
            return "$" + tex.strip() + "$"
        if ref:
            slug, target = book.refs[ref]
            return f"[{caption}]({slug}.md#{target})"
        if code:
            return BT + code + BT
        return "*" + emphasis + "*"

    text = TOKENS.sub(replace, raw)
    return re.sub(r"\n{3,}", "\n\n", text).strip()


def code_links(names, api):
    return "\n".join("- " + lean_link(name, api) for name in names)


def due_to(book, deps):
    return " · ".join(f"[{book.titles[l]}]({article_link(book, book.statements[l])})" for l in deps)


def navigation(book, ch):
    chapters = list(book.chapters.values())
    i = chapters.index(ch)
    links = ["[Contents](README.md)", "[Lean guide](lean-guide.md)"]
    if i > 0:
        item = chapters[i - 1]
        links.insert(0, f"[← {item.caption}]({item.slug}.md)")
    if i + 1 < len(chapters):
        item = chapters[i + 1]
        links.append(f"[{item.caption} →]({item.slug}.md)")
    return " · ".join(links)


def chapter_text(book, ch, guide, api):
    route = guide[ch.key]
    nav = navigation(book, ch)
    parts = [anchor("top"), f"# {ch.caption}. {ch.title}", nav, f"**{route['question']}**",
             md(book, ch.intro), "## In this chapter" if ch.key.isdigit() else "## In this appendix"]
    parts.append("\n".join(f"- [{s.key}. {md(book, s.title)}](#{s.tag})" for s in ch.sections))
    if route["labels"]:
        parts += ["**Suggested reading order**", due_to(book, route["labels"])]
    if route.get("code"):
        parts += ["**Reading the Lean files**", route["code"]]
    parts.append(f"[Verso source](../{ch.src})")
    for s in ch.sections:
        parts += [anchor(s.tag), f"## {s.key}. {md(book, s.title)}"]
        if s.page:
            parts.append(f"Humphreys, p. {s.page} · [Verso source](../{ch.src}#L{s.line})")
        for b in s.blocks:
            if b.kind == "note":
                parts.append(md(book, b.body))
                continue
            parts.append(anchor(b.anchor))
            if b.kind == "proof":
                original = book.statements[b.label]
                if original.section != b.section:
                    parts.append(f"### Proof of [{b.title}]({article_link(book, original)})")
                else:
                    parts.append("**Proof**")
                parts.append(md(book, b.body))
            else:
                parts += [f"### {b.title}", f"*{b.kind.capitalize()}*", md(book, b.body)]
                proof = book.proofs.get(b.label)
                if proof and proof.section != b.section:
                    parts.append(f"[Proof in §{proof.section}]({article_link(book, proof)})")
                parts += ["**Lean declarations**", code_links(b.decls, api)]
            if b.dependencies:
                parts.append(("Proof dependencies" if b.kind == "proof" else "Statement dependencies")
                             + " · " + due_to(book, b.dependencies))
        parts.append("[Back to the top](#top)")
    parts += ["---", nav]
    return "\n\n".join(parts) + "\n"


def index_text(book, guide):
    parts = [
        "# BGG Category O · Reading guide",
        "[Project](../README.md) · [Lean guide](lean-guide.md) · [Seven examples](examples.md) · [Verification](../VERIFICATION.md)",
        "This companion follows the chapter and section numbers of James E. Humphreys, "
        "*Representations of Semisimple Lie Algebras in the BGG Category O* (AMS, 2008). "
        "It contains original exposition, proofs and links to the Lean sources. "
        "The page numbers below refer to the printed book.",
        "For a first pass, read the [construction of a Verma module](chapter-1.md#book-1-3), "
        "the [rank-one sequence](chapter-1.md#book-1-5) and the [projective cover in rank one]"
        "(chapter-3.md#book-3-12). The [guide to formal statements](appendix-g.md) explains the "
        "correspondence, including corrections and excluded survey material.",
    ]
    for key, ch in book.chapters.items():
        if key == "1":
            parts.append("## Part I. Highest Weight Modules")
        if key == "A":
            parts.append("## Supporting proofs and conventions")
        parts += [f"### [{ch.caption}. {ch.title}]({ch.slug}.md)", guide[key]["summary"]]
        items = []
        for s in ch.sections:
            page = f" · p. {s.page}" if s.page else ""
            items.append(f"- [{s.key}. {md(book, s.title)}]({section_link(s)}){page}")
        parts.append("\n".join(items))
    parts += ["## Editing",
              "These reading copies and their declaration links are generated from the "
              "[Verso modules](../blueprint/BGGBlueprint) and the compiler export. "
              "See [Contributing](../CONTRIBUTING.md) to regenerate them after a change."]
    return "\n\n".join(parts) + "\n"


def lean_guide(book, guide, api, files):
    parts = ["# Reading the Lean library", "[Contents](README.md) · [Seven examples](examples.md) · [Verification](../VERIFICATION.md)",
             "Start with an object, find its universal property, then follow the lemmas that move "
             "between concrete modules and categorical statements. Each chapter below links a short "
             "route through the arguments. Every numbered section in the reading copies contains "
             "its own full list of supporting declarations.",
             "Import " + BT + "BGG" + BT + " for the complete library or copy a module import from "
             "a source file to reduce the startup cost. The section headings follow the book. "
             "The directories group files by mathematical subject, so a single argument can cross directories."]
    parts += ["## All modules by subject",
              "These lists give a short English description and a reading link for every file. "
              "Import paths come from the compiler. They show how to reach a module and can include helpers that "
              "a proof does not use directly.", files.render_links()]
    for key, ch in book.chapters.items():
        guide_entry = guide[key]
        parts += [anchor("guide-" + key.lower()), f"## [{ch.caption}. {ch.title}]({ch.slug}.md)"]
        if guide_entry.get("text"):
            parts += [guide_entry["text"], guide_entry["code"]]
        else:
            parts.append(guide_entry["summary"])
        labels = guide_entry["labels"]
        if not labels:
            continue
        rows = ["| Section | Mathematical step | Lean entry point |", "| --- | --- | --- |"]
        for label in labels:
            b = book.statements[label]
            name = guide_entry["entryPoints"][label]
            rows.append(f"| {b.section} | [{b.title}]({article_link(book, b)}) | {lean_link(name, api)} |")
        parts.append("\n".join(rows))
        modules = sorted({api[n]["module"] for b in ch.statements for n in b.decls})
        parts.append(f"<details>\n<summary>All {len(modules)} modules cited by {ch.caption}</summary>\n\n"
                     + "\n".join(f"- [{BT}{m}{BT}](../{source_file(m)})" for m in modules)
                     + "\n\n</details>")
    return "\n\n".join(parts) + "\n"


def copies(book, api):
    book.check_declarations(api)
    guide = study_guide(book)
    yield "README.md", index_text(book, guide)
    modules = {m["module"]:m for m in read_jsonl(REPORTS / "modules.jsonl")}
    files = Catalogue(book, api, modules)
    yield "lean-guide.md", lean_guide(book, guide, api, files)
    for area in AREAS:
        yield "modules-" + area + ".md", files.render(area)
    for ch in book.chapters.values():
        yield ch.slug + ".md", chapter_text(book, ch, guide, api)


def sync_docs(book, api, *, check=False):
    for name, body in copies(book, api):
        dest = DOCS / name
        if check:
            require(dest.is_file() and dest.read_text(encoding="utf-8") == body, f"Regenerate docs/{name}")
        else:
            write(dest, body)
    print("GitHub reading copies " + ("match the Blueprint." if check else "written."))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true", help="Fail if the reading copies are stale.")
    args = p.parse_args()
    verified_snapshot()
    sync_docs(Edition(), read_export()[1], check=args.check)
