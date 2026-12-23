"""Build the searchable dependency explorer from the checked Blueprint graph."""
from layout import chapter_select, esc, jump, link, number, search_input, serial
from toolchain import write, save


def relation_index(site):
    book = site.book
    nodes = {}
    ranks = {}
    for label in book.topological:
        ranks[label] = max((ranks[p] + 1 for p in book.dependencies(label)), default=0)
    for label, item in book.statements.items():
        proof = book.proofs.get(label)
        nodes[label] = {
            "title": item.title, "number": item.number, "section": item.section, "kind": item.kind,
            "href": jump(book, item, ""), "native": "verso/" + item.native, "rank": ranks[label],
            "proofHref": jump(book, proof, "") if proof else None, "lean": item.decls,
            "statement": item.dependencies, "proof": proof.dependencies if proof else [],
            "dependents": book.outgoing[label],
        }
    return nodes


def relations(site):
    book, facts = site.book, site.facts
    data = relation_index(site)
    save(site.base / "data/dependencies.json", data)
    write(site.base / "assets/graph-data.js", "window.BGG_GRAPH = " + serial(data) + ";")
    groups = []
    for ch in book.chapters.values():
        if not ch.statements:
            continue
        rows = []
        for b in ch.statements:
            left = site.label_link(b.label)
            count = len(book.dependencies(b.label))
            rows.append(f'<div class="between">{left}'
                        + link("#" + b.label, f"Explore · {count} in, {len(book.outgoing[b.label])} out →")
                        + "</div>")
        groups.append(f'<details><summary>{esc(ch.caption)}. {esc(ch.title)} · {len(rows)}</summary>'
                      + "".join(rows) + "</details>")
    body = f"""<div class="page-head graph-head">
<h1>Dependency graph</h1>
<p class="intro">{facts['nodes']} statements · {facts['dependencies']:,} links · {facts['crossChapter']} across chapters</p>
<p class="muted">An arrow points from a prerequisite to the result that uses it. Select a statement or trace the full graph.</p>
</div><div class="graph-control filters">
{search_input("graph-search", "Find a topic, section or Lean declaration")}{chapter_select(book)}
<select id="edge-filter" aria-label="Filter by dependency type">
<option value="both">All dependencies</option><option value="proof">Proof dependencies</option>
<option value="statement">Statement dependencies</option></select>
<div class="seg"><button id="focus-tab" type="button" aria-pressed="true">Nearby</button>
<button id="map-tab" type="button" aria-pressed="false">Full graph</button></div></div>
<div class="graph-shell">
<aside class="graph-aside"><div class="between"><strong>Statements</strong><span id="graph-count" role="status"></span></div>
<div class="node-index" id="graph-results"></div></aside>
<div class="graph-main">
<div id="active" aria-live="polite"></div>
<div id="focus">
<div class="network" id="network">
<svg id="connections" aria-hidden="true"></svg>
<div class="column"><h3>Prerequisites</h3><div id="prev-nodes"></div></div>
<div id="focus-node" class="column"></div>
<div class="column"><h3>Used by</h3><div id="next-nodes"></div></div>
</div>
</div>
<div id="full" hidden>
<div class="between graph-tools"><p>Scroll the map or drag to pan. Select a node to highlight its links.</p>
<div class="seg"><button type="button" id="smaller" aria-label="Zoom out">−</button>
<button type="button" id="fit">Fit</button><button type="button" id="larger" aria-label="Zoom in">+</button>
<button type="button" id="center">Locate</button></div></div>
<div class="map" id="map" tabindex="0" role="region" aria-label="Full directed graph">
<svg id="map-svg" xmlns="http://www.w3.org/2000/svg" aria-label="Complete Blueprint dependencies, arrows point right"></svg></div>
<p class="muted small">Horizontal position follows the longest chain of prerequisites. The contents and the statement list keep the book order.</p>
</div>
<div id="graph-caption"><span class="dot pin"></span>Selected <span class="dot"></span>Same chapter
<span class="dot cross"></span>Other chapter</div>
</div></div>
<noscript><p>Interactive tracing needs JavaScript. All statements and their dependencies are also available in the book.</p></noscript>
<section class="graph-browse"><div class="between"><h2>All statements</h2>
{link("../data/dependencies.json", "Dependency data ↓", attrs=' download')}</div>
{"".join(groups)}</section>"""
    site.page("graph/index.html", "Dependency graph", body, group="graph", scripts=("graph-data", "graph"))
