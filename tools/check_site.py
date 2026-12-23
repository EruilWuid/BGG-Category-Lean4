"""Static checks for a project mounted under an arbitrary GitHub Pages prefix or opened as files."""
from __future__ import annotations

from collections import defaultdict
from html import unescape
from pathlib import Path
import posixpath
import re
from urllib.parse import urlsplit, unquote

from toolchain import ROOT, load, run
from verify import require

TAGS = re.compile(r'<(a|link|img|script|iframe|base|source)\b([^<>]*)>', re.I)
TARGET = re.compile(r'\b(?:href|src)="([^"]*)"')
ID = re.compile(r'(?<!\S)id="([^"]+)"')
RESOURCE = re.compile(r'url\(\s*["\']?([^)"\']+?)["\']?\s*\)')
PRIVATE = re.compile(r'(?i)(?:\bfile:/{2,}|(?<![\w:])(?:[a-z]:[/\\]+(?:Users|Math|Program Files|Obsidian)[/\\]+|/(?:home|Users|mnt|runner|tmp)/[^ \n"<>]+/(?:BGG|blueprint|\.lake)/)|\\+AppData\\+|\\+[.]elan\\+|\.codex-runtimes[/\\]|\.lake[/\\]+restored-packages)')
TEXT = {".html", ".js", ".css", ".json", ".jsonl", ".mjs", ".ts", ".map", ".txt", ".lean", ".md"}
DOC_LINK = re.compile(r'\]\(([^)<>\s]+)\)')
DOC_ID = re.compile(r'<a id="([^"]+)"></a>')


def ensure_public(name, text):
    hit = PRIVATE.search(text)
    require(hit is None, f"Local environment reference in {name}: {hit[0] if hit else ''}")


def check_docs(root=ROOT):
    docs = [*sorted(root.glob("*.md")), *sorted((root / "docs").glob("*.md"))]
    checked = 0
    links = []
    anchors = {}
    counts = {}
    for p in docs:
        s = p.read_text(encoding="utf-8-sig")
        ensure_public(p, s)
        ids = DOC_ID.findall(s)
        require(len(ids) == len(set(ids)), f"Repeated anchor in {p}")
        anchors[p.resolve()] = set(ids)
        if p.parent.name == "docs":
            block = False
            for i, line in enumerate(s.splitlines(), 1):
                if line == "$$":
                    block = not block
                elif not block:
                    require("$$" not in line and line.count("$") % 2 == 0,
                            f"Unpaired math delimiter in {p.name}:{i}")
                else:
                    require("$" not in line and chr(96) not in line, f"Markup inside display at {p.name}:{i}")
            require(not block, f"Unclosed formula in {p}")
        for url in DOC_LINK.findall(s):
            info = urlsplit(url)
            if info.scheme:
                continue
            t = (p.parent / unquote(info.path)).resolve() if info.path else p.resolve()
            links.append((p, t, info.fragment))
    for p, t, f in links:
        require(t.is_relative_to(root.resolve()) and t.exists(), f"Missing or nonportable Markdown link {p} -> {t}")
        if f and t.suffix == ".lean":
            if t not in counts:
                counts[t] = len(t.read_text(encoding="utf-8-sig").splitlines())
            require(re.fullmatch(r"L[1-9]\d*", f) and int(f[1:]) <= counts[t], f"Bad Lean range {t}#{f}")
        if f and t in anchors:
            require(unquote(f) in anchors[t], f"Bad document target {t}#{f} from {p}")
        checked += 1
    print(f"Checked {len(docs)} Markdown documents and {checked} local links.", flush=True)


def check_site(base):
    base = Path(base)
    require((base / "index.html").is_file(), "Missing home page")
    files = {f.relative_to(base).as_posix() for f in base.rglob("*") if f.is_file()}
    folded = {f.casefold() for f in files}
    require(len(folded) == len(files), "Case-dependent file names")
    errors = []
    ids = {}
    anchors = defaultdict(set)
    checked = 0

    def issue(message):
        if len(errors) < 70 and message not in errors:
            errors.append(message)

    def visit(name, parent, target, resource=False):
        nonlocal checked
        url = urlsplit(unescape(target))
        if url.scheme or url.netloc:
            if resource and url.scheme != "data":
                issue(f"Online asset {name}: {target[:150]}")
            elif url.scheme not in {"https", "http", "mailto", "data"}:
                issue(f"Unexpected protocol {name}: {target[:130]}")
            return
        if not url.path and not url.fragment:
            return
        path = unquote(url.path)
        if path.startswith("/") or "\\" in path or path.endswith("/"):
            issue(f"Nonportable URL {name}: {target[:135]}")
            return
        dest = posixpath.normpath(posixpath.join(parent, path)) if path else name
        if dest not in files:
            issue(f"Dead link {name}: {target[:135]} -> {dest}")
            return
        checked += 1
        if url.fragment and dest.endswith(".html"):
            anchors[dest].add(unquote(url.fragment))

    for name in sorted(files):
        path = base / name
        require(not path.is_symlink() and path.suffix not in {".pdf", ".tex", ".olean"},
                f"Unexpected published asset: {name}")
        require(path.stat().st_size < 99 * 1024 * 1024, f"Large individual asset: {name}")
        if path.suffix not in TEXT:
            continue
        text = path.read_text(encoding="utf-8-sig")
        ensure_public(name, text)
        parent = posixpath.dirname(name)
        if path.suffix == ".css":
            for m in RESOURCE.finditer(text):
                visit(name, parent, m[1], True)
        if path.suffix != ".html":
            continue
        if 'class="bp_build_metadata"' in text or 'class="katex-error"' in text:
            issue("Unknown build details or unrendered math in " + name)
        # Do not mistake HTML strings in the native cross-reference script for live anchors.
        markup = re.sub(r"(<(?:script|style)\b[^>]*>).*?</(?:script|style)>", r"\1", text, flags=re.S | re.I)
        anchors_here = [unescape(a) for a in ID.findall(markup)]
        ids[name] = set(anchors_here)
        if not name.startswith("verso/") and len(anchors_here) != len(ids[name]):
            issue("Duplicate ID on " + name)
        for tag in TAGS.finditer(markup):
            value = TARGET.search(tag[2])
            if not value:
                continue
            kind, url = tag[1].lower(), value[1]
            if kind == "base":
                parent = posixpath.normpath(posixpath.join(parent, url))
                continue
            visit(name, parent, url, kind != "a")
    import json
    for script in ("search-index", "api-index"):
        s = (base / "assets" / (script + ".js")).read_text(encoding="utf-8")
        rows = json.loads(s.split(" = ", 1)[1].strip().removesuffix(";"))
        for row in rows:
            visit(script, "", row[2 if script == "search-index" else 3])
    graph = load(base / "data/dependencies.json")
    for item in graph.values():
        for key in ["href", "proofHref", "native"]:
            if item.get(key):
                visit("graph-data", "", item[key])
    records = load(base / "data/module-map.json")
    imports = {m["module"]: set(m["imports"]) for m in
               (json.loads(row) for row in (base / "data/modules.jsonl").read_text(encoding="utf-8").splitlines())}
    declarations = {row["name"]: row["module"] for row in
                    (json.loads(row) for row in (base / "data/api.jsonl").read_text(encoding="utf-8").splitlines())}
    require(set(records) == set(imports) - {"BGG"}, "Modules missing from the reading index")
    for m, record in records.items():
        path = record["path"]
        if path:
            require(path[-1] == m and all(y in imports[x] for x,y in zip(path, path[1:])),
                    f"Broken import chain for {m}")
            require(all(any(declarations[n] == path[0] for n in graph[label]["lean"])
                        for label in record["statements"]), f"Invalid chapter association of {m}")
        else:
            require(record["relation"] == "related" and not record["statements"], m)
        require(f"api/{m}.html" in files and f"source/{m}.html" in files, f"Module page missing for {m}")
    require(all(n in ids["api/" + module + ".html"] for n, module in declarations.items()),
            "Some indexed declarations lack their own HTML anchor")
    ids["graph/index.html"].update(graph)
    for name, targets in sorted(anchors.items()):
        absent = targets - ids.get(name, set())
        if absent:
            issue(f"Missing anchors in {name}: {len(absent)}, including {sorted(absent)[:4]}")
    for path in sorted((base / "assets").glob("*.js")):
        run(["node", "--check", path])
    report = load(base / "data/summary.json")
    formal = report["formalLibrary"]
    require(len(graph) == report["blueprint"]["nodes"], "Statement count in graph")
    require(sum(len(x) for k,x in ids.items() if k.startswith("api/") and k != "api/index.html")
            >= formal["indexedDeclarations"], "Incomplete API")
    require(len([s for s in files if s.startswith("source/") and s.endswith(".html")])
            == formal["modules"] + 1, "Incomplete code listing")
    print(f"Scanned {len(ids)} HTML files, {len(files)} site files, {checked} relative links and assets.", flush=True)
    require(not errors, "\n".join(errors))
    return {"pages": len(ids), "files": len(files), "links": checked}


if __name__ == "__main__":
    check_docs()
    check_site(ROOT / "site")
