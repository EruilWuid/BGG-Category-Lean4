"""Shared, relative, static navigation. All reader URLs name files explicitly."""
from __future__ import annotations

from collections import defaultdict
from html import escape
from pathlib import Path
from urllib.parse import quote
import json
import re
import shutil

from book import TOKENS
from tutorial import walkthrough
from catalogue import AREAS, Catalogue
from reading import study_guide
from toolchain import ROOT, OUT, run, load, save, write
from verify import require

ASSETS = ROOT / "tools/web"
INDEX = "index.html"
NAV = [("read", "Book"), ("graph", "Graph"), ("api", "Lean API"), ("checks", "Verification")]
LABELS = {"0": "Prerequisites", "1": "Foundations", "2": "Characters", "3": "Methods",
          "4": "Embeddings", "5": "Filtrations", "6": "Resolutions", "7": "Translation",
          "A": "PBW", "B": "Invariants", "C": "Stabilizers", "D": "Length",
          "E": "Exchange", "F": "Parabolic BGG", "G": "Scope"}



def esc(x):
    return escape(str(x), quote=True)


def link(url, label, cls="", attrs=""):
    style = f' class="{cls}"' if cls else ""
    return f'<a href="{esc(url)}"{style}{attrs}>{label}</a>'


def serial(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")


def jump(book, b, pref="../"):
    slug, mark = book.where(b)
    return f"{pref}read/{slug}.html#{mark}"


def entry_url(item, pref="../"):
    return pref + "api/" + item["module"] + ".html#" + quote(item["name"], safe=".-_~")


def source_url(item, pref="../"):
    return f"{pref}source/{item['module']}.html#L{item['line']}"


def badge(text, cls=""):
    return f'<span class="badge {cls}">{esc(text)}</span>'


def trail(items):
    return '<nav class="crumbs" aria-label="Breadcrumb">' + "".join(items) + '</nav>'


def number(text):
    return f'<span class="secno">{esc(text)}</span>'


def chapter_select(book, *, scope="graph"):
    rows = ['<option value="">All chapters</option>']
    for k, ch in book.chapters.items():
        if scope == "graph" and not ch.statements:
            continue
        rows.append(f'<option value="{k}">{esc(ch.caption)} · {esc(LABELS[k])}</option>')
    return '<select aria-label="Filter by chapter" id="chapter-filter">' + "".join(rows) + '</select>'


def search_input(id_, hint):
    return (f'<label class="input"><svg width="18" height="18" viewBox="0 0 24 24" fill="none" '
            'aria-hidden="true" stroke="currentColor" stroke-width="2"><circle cx="10" cy="10" r="6.8"/>'
            '<path d="M15 15 L21 21"/></svg>'
            f'<input type="search" id="{id_}" autocomplete="off" spellcheck="false" '
            f'aria-label="{esc(hint)}" placeholder="{esc(hint)}"></label>')


def math_assets(native, book, dest):
    """Prerender accessible MathML + HTML, sharing the native version of KaTeX and its fonts."""
    render = OUT / "docs"
    render.mkdir(exist_ok=True, parents=True)
    src, data = render / "formulas.json", render / "rendered-math.json"
    save(src, book.formulas + walkthrough()[2])
    katex = native / "-verso-data/katex"
    run(["node", "tools/formulas.cjs", katex / "katex.js", src, data])
    require((dest / "verso/-verso-data/katex/katex.css").exists(), "Missing KaTeX CSS")
    return load(data)


class Site:
    def __init__(self, base, book, api, modules, snapshot, native):
        self.base = Path(base)
        self.book, self.api, self.modules = book, api, modules
        self.guide = study_guide(book)
        self.catalogue = Catalogue(book, api, modules)
        self.stats = snapshot
        self.facts = book.metrics()
        self.pin = snapshot["toolchain"].split(":")[-1]
        self.math = math_assets(native, book, self.base)
        self.by_decl = defaultdict(list)
        self.by_module = defaultdict(list)
        self.search = []
        self.native = native
        for row in api.values():
            self.by_module[row["module"]].append(row)
        for group in self.by_module.values():
            group.sort(key=lambda i: (i["line"], i["name"]))
        for b in book.statements.values():
            for n in b.decls:
                self.by_decl[n].append(b)
        for file in ASSETS.iterdir():
            if file.is_file() and file.suffix in {".js", ".svg", ".css"}:
                (self.base / "assets").mkdir(parents=True, exist_ok=True)
                shutil.copyfile(file, self.base / "assets" / file.name)
        write(self.base / ".nojekyll", "")

    def label_link(self, label, pref="../", cls=""):
        b = self.book.statements[label]
        return link(jump(self.book, b, pref), number(b.section) + esc(b.title), cls)

    def decl_link(self, name, pref="../", *, compact=False):
        a = self.api[name]
        visible = name.removeprefix("BGG.") if compact else name
        return link(entry_url(a, pref), f'<code>{esc(visible)}</code>', "decl-link")

    def tokens(self, value):
        out = []
        pos = 0
        for token in TOKENS.finditer(value):
            out.append(esc(value[pos:token.start()]))
            sign, tex, ref, caption, code, emphasis = token.groups()
            if sign:
                key = ("D" if sign == "$$" else "I") + tex
                out.append(self.math[key])
            elif ref:
                slug, anchor = self.book.refs[ref]
                out.append(link(slug + ".html#" + anchor, esc(caption)))
            elif code:
                out.append(f"<code>{esc(code)}</code>")
            else:
                out.append(f"<em>{esc(emphasis)}</em>")
            pos = token.end()
        out.append(esc(value[pos:]))
        return "".join(out)

    def prose(self, raw):
        chunks = re.split(r"(\$\$\x60[^\x60]*\x60)|\n\s*\n", raw)
        parts = []
        for para in chunks:
            if not para or not para.strip():
                continue
            if para.startswith("$$"):
                parts.append('<div class="equation" tabindex="0">' + self.tokens(para) + "</div>")
            else:
                parts.append("<p>" + self.tokens(para.strip()) + "</p>")
        return "\n".join(parts)

    def page(self, name, title, body, *, group="", scripts=(), math=False, summary=""):
        root = "../" * name.count("/")
        summary = summary or "An English companion to Humphreys, with a checked Lean library and a Verso Blueprint."
        nav = "".join(link(root + k + "/index.html", title_,
                           attrs=' aria-current="page"' if group == k else "") for k, title_ in NAV)
        sources = "".join(f'<script defer src="{root}assets/{a}.js"></script>' for a in ["main", *scripts])
        katex = f'<link rel="stylesheet" href="{root}verso/-verso-data/katex/katex.css">' if math else ""
        home = link(root + INDEX, f'<img src="{root}assets/mark.svg" width="32" height="32" alt="">'
                    '<span>BGG <i>Category O</i></span>', "brand", ' aria-label="BGG Category O home"')
        foot = (link(root + "read/appendix-g.html", "Scope and conventions")
                + link(root + "verso/index.html", "Native Verso")
                + link(root + "checks/index.html#licenses", "Credits"))
        write(self.base / name, f"""<!doctype html>
<html lang="en" data-root="{root}">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)} · BGG Category O</title>
<meta name="description" content="{esc(summary)}">
<link rel="icon" href="{root}assets/mark.svg" type="image/svg+xml">
{katex}
<link rel="stylesheet" href="{root}assets/book.css">
{sources}
</head>
<body id="top" class="view-{group or 'home'}">
<a class="skip" href="#main">Skip to content</a>
<header class="mast"><div class="frame bar">{home}<nav class="main-nav" aria-label="Primary">{nav}</nav>
<button type="button" class="quick" id="search-open" aria-label="Search book and Lean API">
<svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" aria-hidden="true">
<circle cx="10" cy="10" r="6.8"/><path d="M15 15 L21 21"/></svg><span>Search</span><kbd>/</kbd></button>
</div></header>
<main id="main" class="frame">{body}</main>
<footer><div class="frame foot"><span>BGG Category O · Lean {esc(self.pin)} · Verso Blueprint</span><nav aria-label="Further reading">{foot}</nav></div></footer>
<dialog id="finder" aria-labelledby="finder-title">
<div class="between"><strong id="finder-title">Find a topic or Lean declaration</strong><button id="search-close" type="button" aria-label="Close search">Esc</button></div>
{search_input("omni", "Section, keyword, module or declaration")}
<div id="feedback" class="muted small" role="status"></div><div id="results"></div>
</dialog>
</body></html>""")

    def finish_search(self):
        write(self.base / "assets/search-index.js", "window.BGG_SEARCH = " + serial(self.search) + ";")
