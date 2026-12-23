"""Package native Verso pages with explicit file links and machine-independent provenance.

The original generator output is retained under _build for vbp check. The distributed copy
uses local math assets, adds links to the API, and uses the same checked graph offline.
"""
from __future__ import annotations

import base64
import gzip
from collections import defaultdict
from html import unescape
import json
from pathlib import Path
import re
import shutil
from urllib.parse import parse_qs, urlsplit

from layout import entry_url, esc, jump, link
from toolchain import ROOT, BLUEPRINT, cache_override, load, write
from verify import require

METADATA = re.compile(r'<div class="bp_build_metadata"[^>]*>.*?</div>', re.S)
MARKED = re.compile(r'<script [^>]*src="https://[^"]*/marked[^"]*"[^>]*></script>')
MODULE = re.compile(r'<script type="module" src="([-\w./]+)"></script>')
TITLE = re.compile(r'(<div [^>]*id="--informal-preview-([\w-]+?)--(statement|proof)"[^>]*>)')
ANCHOR = re.compile(r'(<a\s[^<>]*?\bhref=")([^"]*)(")', re.I)
ROOTS = re.compile(r"^(?:file:/+|[A-Za-z]:[\\/]|/(?:home|Users|mnt|opt|tmp|work|root)/)")
TEXT = {".html", ".js", ".css", ".json", ".mjs", ".map", ".ts", ".txt", ".md"}


def library_path():
    root = BLUEPRINT / ".lake/packages/verso"
    overrides = cache_override(BLUEPRINT)
    if overrides:
        for dep in load(overrides)["packages"]:
            if dep["name"] == "verso" and dep.get("type") == "path":
                root = Path(dep["dir"])
    require((root / "vendored-js").exists(), "The pinned Verso sources must be available")
    return root


def credits(src, dest):
    licenses = (src / "src/verso-manual/VersoManual/LicenseInfo/Licenses.lean").read_text(encoding="utf-8")
    items = ["BGG Category O", (ROOT / "NOTICE").read_text(encoding="utf-8"),
             "Verso and Verso Blueprint\nLean FRO LLC · Apache License, Version 2.0\n"
             "https://github.com/leanprover/verso\nhttps://github.com/leanprover/verso-blueprint",
             (ROOT / "LICENSE").read_text(encoding="utf-8")]
    for item in licenses.split("public def ")[1:]:
        dependency = re.search(r'dependency := "([^"]+)"', item)
        text = re.findall(r'r#"(.*?)"#', item, re.S)
        if dependency and text:
            items.extend([dependency[1], "\n\n".join(text)])
    require("KaTeX" in items and "elasticlunr.js" in items, "Review the updated Verso license data")
    items.extend(["Marked", (src / "vendored-js/marked/LICENSE.md").read_text(encoding="utf-8"),
                  (src / "static-web/search/licenses.md").read_text(encoding="utf-8")])
    write(dest / "licenses.txt", "\n\n".join(items))


def safe_paths(value):
    """Replace source locations in the distribution only. Preserve declaration names and ranges."""
    if isinstance(value, dict):
        for k, v in value.items():
            if k in {"sourcePath?", "sourcePath", "path", "fileName"} and isinstance(v, str) and ROOTS.match(v):
                s = v.replace("\\", "/")
                parts = s.split("/")
                keep = next((p for p in ("BGGBlueprint", "BGG", "Mathlib", "VersoBlueprint") if p in parts), None)
                value[k] = "/".join(parts[len(parts)-1-parts[::-1].index(keep):]) if keep else parts[-1]
            elif isinstance(v, (dict, list)):
                safe_paths(v)
    elif isinstance(value, list):
        for v in value:
            if isinstance(v, (dict, list)):
                safe_paths(v)


def native_link(url, xref):
    parsed = urlsplit(unescape(url))
    if parsed.scheme or parsed.netloc:
        return url
    if parsed.path == "find/":
        q = parse_qs(parsed.query)
        entries = xref.get(q.get("domain", [""])[0], {}).get("contents", {}).get(q.get("name", [""])[0])
        if entries and len(entries) == 1:
            ref = entries[0]
            return esc(ref["address"].lstrip("/") + "index.html#" + ref["id"])
    path = parsed.path.lstrip("/")
    if not path or path.endswith("/"):
        path += "index.html"
    return esc(path + (("?" + parsed.query) if parsed.query else "") +
               (("#" + parsed.fragment) if parsed.fragment else ""))


def local_fonts(css, directory):
    """Keep mathematical symbols usable when a browser isolates neighboring local file origins."""
    def embed(m):
        font = directory / "fonts" / m[1]
        require(font.resolve().parent == (directory / "fonts").resolve(), "Unexpected KaTeX path")
        content = base64.b64encode(font.read_bytes()).decode("ascii")
        return "url(data:font/woff2;base64," + content + ")"
    result, count = re.subn(r"url\(fonts/([A-Za-z0-9_-]+\.woff2)\)", embed, css)
    require(count and count == css.count("@font-face"), "A KaTeX font was not embedded")
    return result


def compact_manifest(data, target, api):
    """Keep the original post-sanitization data available as a lossless download.

    The browser uses the renderer’s HTML cache. Point the duplicate render slots
    of successful Lean previews at the API. No missing or failed render becomes
    a successful one, and no theorem, status, range or graph edge is changed.
    """
    full = json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    target.with_name("blueprint-manifest.full.json.gz").write_bytes(gzip.compress(full, compresslevel=6, mtime=0))
    inventory = {p["key"] for p in data["previews"]}
    for p in data["previews"]:
        for ref in (p.get("codeData") or {}).get("externalDecls", []):
            name = ref["canonical"]
            if "ok" not in ref["render"]:
                continue
            require("Informal.LeanCodePreview." + name in inventory and name in api, name)
            ref["render"]["ok"] = {
                "html": link(entry_url(api[name]), "<code>" + esc(name) + "</code>"),
                "hoverPayloads": [],
            }


def install_search(script):
    """The native search module may finish loading after the window load event."""
    listener = 'window.addEventListener("load", () => {'
    require(script.count(listener) == 1, "Review the pinned Verso search initializer")
    return script.replace(listener, '''// BGG edition: also initialize after a deferred HTTP module import.
const whenLoaded = (fn) => {
    if (document.readyState === "complete") fn();
    else window.addEventListener("load", fn, {once: true});
};
whenLoaded(() => {''')


def prepare_native(root, dest, book, api):
    src = library_path()
    folder = dest / "verso"
    folder.mkdir(exist_ok=True, parents=True)
    credits(src, dest)
    marked = src / "vendored-js/marked/marked.umd.min.js"
    write(folder / "marked.js", re.sub(r"//# sourceMappingURL=.*", "", marked.read_text(encoding="utf-8")))
    xref = load(root / "xref.json")
    anchors = defaultdict(list)
    for entries in xref["Verso.Genre.Manual.section"]["contents"].values():
        for entry in entries:
            anchors[entry["address"].lstrip("/") + "index.html"].append(entry["id"])

    def section_header(m):
        tag, label, what = m.groups()
        if label not in book.statements:
            return tag
        b = book.statements[label] if what == "statement" else book.proofs[label]
        details = [
            link(jump(book, b), "Reader"), link("../graph/index.html#" + label, "Graph"),
            link(entry_url(api[book.statements[label].decls[0]]), "API"),
        ]
        return (tag + '<div class="bgg-related"><b>' + esc(b.title) + '</b><span>'
                + " &nbsp; ".join(details) + '</span></div>')

    for p in root.rglob("*"):
        if not p.is_file():
            continue
        rel = p.relative_to(root)
        target = folder / rel
        target.parent.mkdir(exist_ok=True, parents=True)
        if p.suffix not in TEXT:
            shutil.copyfile(p, target)
            continue
        if p.suffix == ".json" and p.name in {"blueprint-manifest.json", "blueprint-html-cache.json"}:
            data = load(p)
            safe_paths(data)
            if p.name == "blueprint-manifest.json":
                compact_manifest(data, target, api)
            write(target, json.dumps(data, ensure_ascii=False, separators=(",", ":")))
            continue
        s = p.read_text(encoding="utf-8-sig")
        if rel.as_posix() == "-verso-search/search-init.js":
            s = install_search(s)
        if rel.as_posix() == "-verso-data/katex/katex.css":
            s = local_fonts(s, p.parent)
        if p.suffix == ".html":
            has_base = "<base " in s
            if has_base:
                s = ANCHOR.sub(lambda m: m[1] + native_link(m[2], xref) + m[3], s)
                aliases = [a for a in anchors.get(rel.as_posix(), []) if f'id="{esc(a)}"' not in s]
                loc = "".join(f'<span id="{esc(a)}"></span>' for a in dict.fromkeys(aliases))
                nav = ('<nav class="bgg-toolbar" aria-label="BGG edition">'
                       '<a href="../index.html">BGG home</a><a href="../read/index.html">Book index</a>'
                       '<a href="../graph/index.html">Graph</a><a href="../api/index.html">Lean API</a>'
                       '<a href="../checks/index.html">Verification</a></nav>')
                s = s.replace("<main>", "<main>" + loc + nav, 1)
                if rel.as_posix() == "part-i/index.html":
                    toc = '<ol class="bgg-part">' + "".join(
                        "<li>" + link(c.native, esc(c.title)) + "</li>"
                        for c in book.chapters.values() if c.key in "1234567") + "</ol>"
                    s = s.replace("</section>", toc + "</section>", 1)
                s = s.replace("</head>", '<link rel="stylesheet" href="../assets/native.css"></head>')
                s = TITLE.sub(section_header, s)
            s = METADATA.sub("", s)
            s = MARKED.sub('<script src="marked.js"></script>', s)
            # Browser module imports are restricted on file: URLs. The ordinary reader and
            # graph do not require modules. Keep all auxiliary preview APIs for HTTP(S).
            s = MODULE.sub(lambda m: '<script type="module">if (location.protocol !== "file:") '
                           + '{import(new URL("' + m[1] + '",document.baseURI).href);}</script>', s)
            s = s.replace("</body>", '<script src="../assets/native.js"></script></body>') if has_base else s
            s = s.replace(", minimum-scale=1, maximum-scale=1", "")
            if '<div class="bp_graph_fullwidth">' in s:
                # The upstream graph widget pulls D3 and a WebAssembly runtime from public CDNs.
                # Embed the local renderer for the already validated manifest instead.
                left = s.index('<div class="bp_graph_fullwidth">')
                end = s.index("</section>", left)
                s = (s[:left] + '<p><a href="../graph/index.html">Open the dependency explorer ↗</a></p>'
                     + '<iframe class="bgg-graph" src="../graph/index.html" title="Blueprint dependencies"></iframe>'
                     + s[end:])
        write(target, s)
