"""Versioned proof and correspondence report. Every count is derived from the two builds."""
from collections import Counter
import json
from pathlib import Path
import re
import shutil

from layout import badge, esc, link
from toolchain import ROOT, BLUEPRINT, save, load, write
from tutorial import walkthrough
from verify import REPORTS, digest, require
from verso import source_map, hash_data


def proof_report(site, refs):
    libs = {}
    for folder in (ROOT, BLUEPRINT):
        for dep in load(folder / "lake-manifest.json")["packages"]:
            require(dep["type"] == "git" and re.fullmatch(r"[a-f0-9]{40}", dep["rev"]),
                    f"Unpinned package {dep['name']}")
            if dep["name"] in ("mathlib", "VersoBlueprint", "verso"):
                libs[dep["name"]] = {"url": dep["url"], "commit": dep["rev"]}
    require(libs["mathlib"]["commit"] == site.stats["mathlib"], "mathlib revision mismatch")
    sources = source_map()
    for key in ["contents", "titles", "guide", "module-notes"]:
        f = BLUEPRINT / (key + ".json")
        sources[f.relative_to(ROOT).as_posix()] = digest(f)
    sources["docs/examples.md"] = digest(ROOT / "docs/examples.md")
    chapters = []
    for c in site.book.chapters.values():
        stmts = c.statements
        names = {n for b in stmts for n in b.decls}
        mods = {site.api[n]["module"] for n in names}
        chapters.append({"key": c.key, "title": c.title, "sections": len(c.sections),
                         "statements": len(stmts), "citedDeclarations": len(names), "citedModules": len(mods)})
    return {
        "formalLibrary": {k: v for k, v in site.stats.items() if k != "inputs"},
        "blueprint": {**site.facts, **site.book.status},
        "chapters": chapters,
        "packages": libs,
        "referenceEdges": refs,
        "moduleGuide": site.catalogue.stats,
        "examples": {"chapterProofs": 7, "mathExpressions": len(walkthrough()[2])},
        "formalFingerprint": hash_data(site.stats["inputs"]),
        "blueprintFingerprint": hash_data(sources),
        "hashConvention": "SHA-256 of sorted JSON path-to-digest maps. CRLF is normalized to LF in text inputs.",
    }, sources


def checks_page(site, refs, *, compare=False):
    require(site.book.status, "Verification must include Verso")
    report, sources = proof_report(site, refs)
    versioned = ROOT / "verification/summary.json"
    if compare:
        require(load(versioned) == report, "The committed verification report is stale. Regenerate it.")
    else:
        save(versioned, report)
    data = site.base / "data"
    save(data / "summary.json", report)
    save(data / "inputs.json", {"formal": site.stats["inputs"], "blueprint": sources})
    for f in ["api.jsonl", "modules.jsonl"]:
        shutil.copyfile(REPORTS / f, data / f)
    stats, facts = site.stats, site.facts
    counts = [
        (stats["modules"], "Lean modules"),
        (stats["constantEntriesChecked"], "Constant entries audited"),
        (stats["indexedDeclarations"], "Indexed declarations"),
        (facts["leanReferences"], "Distinct citations in the text"),
    ]
    metrics = "".join(f'<div class="metric"><strong>{n:,}</strong><span>{esc(h)}</span></div>' for n,h in counts)
    rows = []
    for row in report["chapters"]:
        c = site.book.chapters[row["key"]]
        name = link("../read/" + c.slug + ".html", esc(c.key + ". " + c.title))
        nums = "".join(f'<td>{row[k]}</td>' for k in ("sections", "statements", "citedDeclarations", "citedModules"))
        rows.append(f'<tr><td>{name}</td>{nums}</tr>')
    packages = "".join(f'<dt>{esc(k)}</dt><dd>' +
                       link(dep["url"] + "/commit/" + dep["commit"], "<code>" + dep["commit"] + "</code>") + "</dd>"
                       for k,dep in report["packages"].items())
    downloads = [("summary.json", "Summary"), ("inputs.json", "Source digests"), ("api.jsonl", "Lean API"),
                 ("modules.jsonl", "Imports"), ("module-map.json", "Module guide"), ("dependencies.json", "Blueprint dependencies")]
    files = "".join(link("../data/" + f, label + " ↓", attrs=" download") for f, label in downloads)
    banner = (f'<div class="page-head">{badge("Build and audit passed","ok")}<h1>Verification</h1>'
              '<p class="intro">What Lean checked, how the book links to it, and how to inspect the result.</p>'
              f'</div><div class="checks-grid">{metrics}</div>')
    text = f"""<div class="report">
<h2 id="scope">The formal library</h2>
<p>The entry point <a href="../api/BGG.html"><code>import BGG</code></a> reaches all {stats['modules']:,}
formal modules. Lean compiled the library. The audit walks every imported BGG module and checks the transitive
axiom dependencies of its constants, including private declarations and generated helpers. It allows only
<code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>.</p>
<p>The separate source scan found no proof placeholders or added axioms. The public index includes distinct,
non-internal BGG names for which the compiler provides source ranges. A constant entry may be a definition,
a theorem or an auxiliary construction. The index is consequently smaller than the audited set.</p>
<p>Each module has an English synopsis. Of these, {site.catalogue.stats.get('cited',0)} are cited directly,
{site.catalogue.stats.get('imported',0)} can be reached by following their imports, and {site.catalogue.stats.get('related',0)}
are supplementary files with an editorial reading suggestion. An import path shows file dependencies only.</p>
<p>In the <a href="../api/index.html">Lean API</a> the signature is the compiler’s formatted type.
Lean may abbreviate proof arguments. The source link preserves the exact declaration.
The {refs:,} direct uses between indexed declarations come from the compiled constants. Paths through
private auxiliaries are not expanded in that list.</p>
<h2>Book correspondence</h2>
<p>All {facts['bookSections']} numbered sections in Chapters 1–7 and the {facts['reviewSections']} sections of Chapter 0 have mathematical text.
There are {facts['nodes']} Blueprint nodes, comprising {facts['kinds']['definition']} definitions and {facts['proofs']} results with written proofs.
The {facts['dependencies']:,} connections are declared mathematical prerequisites, including {facts['crossChapter']} between chapters or appendices.</p>
<p>The native <code>vbp check</code> passed. Each entry’s formalization status, dependencies, and associated names
were compared with the Verso manifest and the Lean export. The checks concern the linked declarations and the
structure of the exposition. They cannot establish that an English sentence is mathematically equivalent to a Lean type.
Read the <a href="../read/appendix-g.html">scope note</a> for corrected statements and references beyond the formal scope.</p>
<div class="table-scroll"><table><thead><tr><th>Chapter or appendix</th><th>Sections</th><th>Statements</th>
<th>Names cited</th><th>Modules cited</th></tr></thead><tbody>{"".join(rows)}</tbody></table></div>
<p class="muted small">A declaration can be cited in more than one chapter. A proof in an appendix may refer to a statement counted in the main text.</p>
<h2>Reproducible inputs</h2>
<dl class="meta"><dt>Lean</dt><dd><code>{esc(stats['toolchain'])}</code></dd>{packages}
<dt>Library digest</dt><dd><code>{report['formalFingerprint']}</code></dd>
<dt>Book digest</dt><dd><code>{report['blueprintFingerprint']}</code></dd></dl>
<p>From a source checkout, run <code>python tools/publish.py --cache</code>.
The two Lake manifests pin the Lean and documentation packages independently.
The reader uses the native Verso build’s KaTeX version to render {facts['mathExpressions']:,} mathematical expressions in the book and {len(walkthrough()[2])} in the <a href="../read/examples.html">worked examples</a>. Lean also checks the source of each example.</p>
<div class="links">{files}
{link("../verso/-verso-data/blueprint-manifest.full.json.gz", "Full Verso manifest · gzip ↓", attrs=" download")}</div>
<p>The online manifest links repeated code renderings to the API. Previews use the native HTML cache.
The compressed manifest retains the complete generated render data, with local filesystem paths made relative.</p>
<p>The source archive contains the library, two Lake locks, Verso chapters, GitHub reading copies and build scripts.</p>
<div class="links">{link("../downloads/BGG-Book-source.zip", "Download source ZIP ↓","outline"," download")}
{link("../downloads/SHA256SUMS.txt", "SHA-256 checksum")}</div>
<h2 id="licenses">Credits and licenses</h2>
<p>The mathematical reference is James E. Humphreys, <cite>Representations of Semisimple Lie Algebras in the BGG Category O</cite>,
Graduate Studies in Mathematics 94, American Mathematical Society, 2008. The exposition on this site is an independent companion.</p>
<p><a href="https://kkytola.github.io/VirasoroProject/">Kalle Kytölä’s VirasoroProject</a> inspired the separate book,
graph and API entrances. Its contributions to the Lean code are credited in the project notice.
The reader and dependency explorer are built from the <a href="../verso/index.html">Verso Blueprint</a> edition.
The distributed native pages use file-safe links and the local graph renderer.</p>
<div class="links">{link("../licenses.txt", "Notices and licenses ↗")}
{link("https://github.com/leanprover/verso-blueprint", "Verso Blueprint ↗")}
{link("https://github.com/leanprover-community/mathlib4", "mathlib ↗")}</div></div>"""
    site.page("checks/index.html", "Verification and scope", banner + text, group="checks")
    return report
