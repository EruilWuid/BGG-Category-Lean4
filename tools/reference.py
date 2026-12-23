"""Static Lean API, reverse references and exact source lines from the checked checkout."""
from collections import defaultdict, Counter
from pathlib import Path
import re

from layout import (AREAS, badge, chapter_select, entry_url, esc, jump, link, number, serial,
                    search_input, source_url, trail)
from reading import source_file
from toolchain import ROOT, save, write
from verify import require


def module_url(name):
    return "../api/" + name + ".html"


def group_of(name):
    return name.split(".")[1] if name != "BGG" else "BGG"


def module_link(name, shorten=True):
    label = name.removeprefix("BGG.") if shorten else name
    return link(module_url(name), f'<code>{esc(label)}</code>')


def list_panel(caption, items, cls=""):
    if not items:
        return ""
    return (f'<details class="refs {cls}"><summary>{esc(caption)} · {len(items)}</summary>'
            f'<div class="ref-links">{"".join(items)}</div></details>')


def mk_source_lines(text, mapping):
    """Style complete tokens without modifying the individual source lines or their anchors."""
    kw = (r"noncomputable|private|import|theorem|instance|example|lemma|def|structure|inductive|abbrev|"
          r"namespace|end|where|by|if|then|else|section|variable|open|export|attribute|infix|set_option|"
          r"universe|include|omit|scoped|local|notation|protected|class|mutual|deriving")
    tactic = (r"have|exact|apply|obtain|refine|intro|intros|let|show|from|simp|rw|simpa|rcases|rintro|"
              r"induction|ext|constructor|fun|calc|rfl|cases|match|with|change|unfold|suffices")
    pat = re.compile(r'/-|-/|--.*|"(?:[^"\\]|\\.)*"|\b(' + kw + r')\b|\b(' + tactic + r')\b')
    comments = re.compile(r"/-|-/")
    depth = 0
    for i, line in enumerate(text.splitlines(), 1):
        output = []
        pos = 0
        while pos < len(line):
            found = (comments if depth else pat).search(line, pos)
            index = found.start() if found else len(line)
            value = esc(line[pos:index])
            if value:
                output.append('<span class="comment">' + value + '</span>' if depth else value)
            if not found:
                break
            piece = found[0]
            category = "comment"
            if piece == "/-":
                depth += 1
            elif piece == "-/":
                depth = max(0, depth - 1)
            elif piece.startswith('"'):
                category = "string"
            elif found[1]:
                category = "kw"
            elif found[2]:
                category = "tac"
            output.append(f'<span class="{category}">{esc(piece)}</span>')
            pos = found.end()
        dest = mapping.get(i)
        tool = link(entry_url(dest), "↗", "src-api", f' aria-label="API for {esc(dest["name"])}"') if dest else ""
        yield (f'<span class="line" id="L{i}"><span class="gutter">'
               f'<a href="#L{i}" aria-label="Line {i}">{i}</a>{tool}</span>'
               f'<code>{"".join(output)}</code></span>')


def source_page(site, name, entries):
    path = source_file(name)
    text = (ROOT / path).read_text(encoding="utf-8-sig")
    write(site.base / "raw" / path, text)
    mapping = {}
    for item in entries:
        mapping.setdefault(item["line"], item)
    crumb = trail([link("../api/index.html", "Lean API"), module_link(name, False), "Source"])
    header = (f'<header class="source-head">{crumb}<div class="between"><h1>{esc(path)}</h1>'
              f'<div class="links">{link(module_url(name),"API")}'
              + link("../raw/" + path, "Raw Lean ↓", attrs=' download')
              + '<button id="wrap" aria-pressed="false" class="slim">Wrap lines</button></div></div></header>')
    body = header + '<pre class="source">' + "\n".join(mk_source_lines(text, mapping)) + "</pre>"
    site.page("source/" + name + ".html", path, body, group="api")


def decl_card(site, item, users, used):
    name = item["name"]
    title = esc(name)
    doc = f'<p class="docstring">{esc(item["doc"].strip())}</p>' if item["doc"].strip() else ""
    references = (list_panel("Uses in this library", [site.decl_link(n) for n in used])
                  + list_panel("Used by", [site.decl_link(n) for n in users]))
    axioms = " · ".join(f'<code>{esc(n)}</code>' for n in sorted(item["axioms"])) or "None"
    tags = "".join(site.label_link(b.label, cls="tagged") for b in site.by_decl.get(name, []))
    card_url = entry_url(item)
    return (f'<article class="declaration" id="{title}"><div class="between"><span class="kind">'
            f'{esc(item["kind"])}</span><div class="links">'
            + link(source_url(item), "Source · L" + str(item["line"]) + " ↗")
            + link(card_url, "#", "perma", f' aria-label="Permalink for {title}"')
            + f'</div></div><h2><code>{title}</code></h2>{tags}{doc}'
            + f'<pre class="signature"><code>{esc(item["type"])}</code></pre>'
            + f'<div class="axioms"><span>Axioms</span> {axioms}</div>{references}</article>')


def reader_context(site, name):
    if name == "BGG":
        return ""
    record = site.catalogue.records[name]
    description = f'<p class="module-note">{esc(record["description"])}</p>'
    sec = site.book.sections[record["section"]]
    if record["relation"] == "related":
        guide = link(f"../read/{sec.slug}.html#{sec.tag}", number(sec.key) + esc(sec.plain))
        return description + f'<div class="from-book"><b>Related reading</b>{guide}</div>'
    labels = record["statements"]
    if record["relation"] == "cited":
        rows = "".join(site.label_link(l) for l in labels)
        return description + f'<div class="from-book"><b>Cited in</b>{rows}</div>'
    parent = record["path"][0]
    links = " <span aria-hidden=\"true\">→</span> ".join(module_link(m) for m in record["path"])
    return (description + '<div class="from-book"><b>Read via</b>' + site.label_link(labels[0])
            + '</div><details class="refs"><summary>Shortest import path from the book</summary>'
            + f'<p class="small">The cited module {module_link(parent)} reaches this file through '
            + 'the imports below. This path does not assert that a particular proof uses every file.</p>'
            + f'<p class="import-path">{links}</p></details>')


def module_page(site, name, entries, imported, callers, references):
    imports = [n for n in site.modules[name]["imports"] if n in site.modules]
    area = AREAS.get(group_of(name), "Library")
    crumb = trail([link("index.html", "Lean API"),
                   link("index.html#group-" + group_of(name), esc(area)) if name != "BGG" else "Entry point"])
    back = link("../source/" + name + ".html", "Read source ↗", "outline")
    import_stmt = esc("import " + name)
    head = (f'<div class="module-head">{crumb}<h1><code>{esc(name)}</code></h1>'
            f'<div class="actions"><code class="import">{import_stmt}</code>'
            f'<button type="button" class="slim" data-copy="{import_stmt}">Copy import</button>{back}</div>'
            + reader_context(site, name)
            + list_panel("Project imports", [module_link(m) for m in sorted(imports)])
            + list_panel("Imported by", [module_link(m) for m in sorted(imported)]) + "</div>")
    index, sections = [], []
    for item in entries:
        n = item["name"]
        index.append(link(entry_url(item), esc(n.split(".")[-1]), "toc-line", f' title="{esc(n)}"'))
        sections.append(decl_card(site, item, sorted(callers[n]), references[n]))
    if entries:
        aside = (f'<aside class="book-aside"><details open class="toc"><summary>{len(entries)} declarations</summary>'
                 f'<nav aria-label="Module declarations">{"".join(index)}</nav></details>'
                 '<a class="muted small" href="#top">Back to top ↑</a></aside>')
        body = f'<div class="api-layout">{aside}<div class="module">{head}{"".join(sections)}</div></div>'
    else:
        body = head + '<p>This entry point imports the full formal library.</p>'
    site.page("api/" + name + ".html", name, body, group="api")


def api_index(site):
    stats = site.stats
    options = lambda pairs: "".join(f'<option value="{esc(k)}">{esc(v)}</option>' for k, v in pairs)
    areas = options(AREAS.items())
    kinds = options((k, k) for k in sorted(stats["kinds"]))
    search = f"""<div class="page-head"><p class="eyebrow">Compiler export</p><h1>Lean API</h1>
<p class="intro">{stats['indexedDeclarations']:,} declarations from {stats['modules']:,} modules.</p>
<p class="muted">Search a name or browse by subject. Each entry lists the type reported by Lean, its source line and its axiom dependencies.
The chapter filter selects declarations cited directly in the text.</p>
<div class="actions">{link("BGG.html","Library entry point ↗","outline")}
{link("../downloads/BGG-Book-source.zip","Download project ↓","outline"," download")}
{link("../checks/index.html#scope","How the API is checked →")}</div></div>
<div class="filters api-filters">
{search_input("api-search", "Search a Lean name or module")}
<select id="area" aria-label="Filter by subject"><option value="">All subjects</option>{areas}</select>
<select id="kind" aria-label="Filter by kind"><option value="">All kinds</option>{kinds}</select>
{chapter_select(site.book)}
<button class="slim" type="button" id="reset">Reset</button></div>
<div id="api-results" hidden><div class="between"><h2>Matches</h2><span class="muted" role="status" id="match-count"></span></div>
<div id="api-list"></div><button id="more" class="outline" type="button">Show more</button></div>"""
    links, categories = [], []
    for k, v in AREAS.items():
        mods = [m for m in sorted(site.modules) if group_of(m) == k]
        if not mods:
            continue
        links.append(link("#group-" + k, esc(v) + f' <span>{len(mods)}</span>', "area-link"))
        items = []
        for m in mods:
            visible = m.removeprefix("BGG." + k + ".")
            items.append(link(module_url(m), f'<code>{esc(visible)}</code>'
                              f'<span>{len(site.by_module[m])}</span>', "module-link"))
        categories.append(f'<section class="subject" id="group-{k}"><div class="between"><h2>{esc(v)}</h2>'
                          + link("#top", "Top ↑", "muted small")
                          + '</div><div class="module-grid">' + "".join(items) + '</div></section>')
    body = (search + '<div id="api-browse"><nav class="area-grid" aria-label="Subjects">'
            + "".join(links) + "</nav>" + "".join(categories) + "</div>")
    site.page("api/index.html", "Lean API", body, group="api", scripts=("api-index", "api"))


def reference(site):
    save(site.base / "data/module-map.json", site.catalogue.records)
    incoming = defaultdict(set)
    refs = {}
    callers = defaultdict(set)
    for m, record in site.modules.items():
        for other in record["imports"]:
            if other in site.modules:
                incoming[other].add(m)
    for name, item in site.api.items():
        # Direct references among indexed project declarations. Generated auxiliaries are not expanded.
        refs[name] = sorted({n for n in item["uses"] if n in site.api and n != name})
        for dep in refs[name]:
            callers[dep].add(name)
    search = []
    for i, m in enumerate(sorted(site.modules)):
        if i % 200 == 0:
            print("Preparing module", i + 1, "of", len(site.modules), flush=True)
        require(m == "BGG" or group_of(m) in AREAS, f"Unclassified API module {m}")
        entries = site.by_module.get(m, [])
        source_page(site, m, entries)
        module_page(site, m, entries, incoming[m], callers, refs)
        site.search.append(["Module", m, "api/" + m + ".html",
                            site.catalogue.records[m]["description"] if m != "BGG" else "Library entry point"])
        for item in entries:
            url = entry_url(item, "")
            name = item["name"]
            chapters = "".join(sorted({b.section[0] for b in site.by_decl.get(name, [])}))
            search.append([item["kind"], name, m, entry_url(item, ""), chapters])
            site.search.append([item["kind"], name, url, m])
    write(site.base / "assets/api-index.js", "window.BGG_API = " + serial(search) + ";")
    api_index(site)
    return sum(map(len, refs.values()))
