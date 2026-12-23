"""Produce a reader page from the same literate example compiled by the website build."""
from __future__ import annotations

import re

from book import MATH, math_title
from toolchain import ROOT, write
from verify import require

GUIDE = ROOT / "docs/examples.md"
TOPICS = ["finite_simple_criterion", "rho_dimension", "proj_reciprocity",
          "verma_nonzero_maps_injective", "bgg_criterion", "dominant_ext_degree", "self_dual_cover"]


def walkthrough():
    content = GUIDE.read_text(encoding="utf-8-sig")
    parts = re.split(r"^## (.+)$", content, flags=re.M)
    intro = parts[0].split("\n\n", 1)[1].strip()
    require(len(parts) == 17, "Expected shared context and one worked example per chapter")
    blocks = []
    expressions = []
    for i, (heading, data) in enumerate(zip(parts[1::2], parts[2::2])):
        before, code, after = re.split(r"^~~~lean\n(.*?)\n~~~$", data, flags=re.S | re.M)
        if i:
            require(heading.startswith(str(i) + ". "), "Examples out of chapter order")
        start, stop = math_title(before.strip()), math_title(after.strip())
        for sign, value in MATH.findall(start + "\n" + stop):
            expressions.append(["Walkthrough " + str(i), sign == "$$", value])
        blocks.append((heading, start, code, stop))
    require(re.findall(r"^example\b", content, flags=re.M) == ["example"] * 7,
            "Expected seven chapter examples")
    return intro, blocks, expressions


def render_tutorial(site):
    from layout import esc, link, jump, entry_url

    intro, blocks, _ = walkthrough()
    full = "\n\n".join(b[2] for b in blocks) + "\n"
    write(site.base / "raw/Walkthrough.lean", full)
    head = (f'<div class="page-head"><p class="eyebrow">Practical guide</p>'
            f'<h1>Seven small Lean proofs</h1><p class="muted">{esc(intro)}</p>'
            + '<div class="actions">' + link("../raw/Walkthrough.lean", "Download Lean file ↓", "primary", " download")
            + link("index.html", "Book contents", "outline") + '</div></div>')
    nav = []
    sections = []
    for i, (name, start, code, stop) in enumerate(blocks):
        tag = "example-" + str(i)
        nav.append(link("#" + tag, esc(name), "toc-line"))
        action = ""
        if i:
            block = site.book.statements[TOPICS[i-1]]
            require(block.section.split(".")[0] == str(i), name)
            matching = next((d for d in block.decls if re.search(r"\b" + re.escape(d.split(".")[-1]) + r"\b", code)), None)
            require(matching, f"No chapter declaration in {name}")
            action = ('<div class="links">' + site.label_link(block.label)
                      + link(entry_url(site.api[matching]), "Lean API ↗") + "</div>")
            site.search.append([f"Example {i}", name[3:], "read/examples.html#" + tag, block.title])
        sections.append(f'<section class="section" id="{tag}"><h2>{esc(name)}</h2>{site.prose(start)}'
                        f'<div class="sample"><button class="slim" type="button" data-copy="{esc(code)}">Copy</button>'
                        f'<pre><code>{esc(code)}</code></pre></div>{site.prose(stop)}{action}</section>')
    aside = ('<aside class="book-aside"><details open class="toc"><summary>Worked examples</summary>'
             '<nav aria-label="Examples">' + "".join(nav) + "</nav></details></aside>")
    site.page("read/examples.html", "Seven small Lean proofs", '<div class="book-layout">' + aside
              + '<div class="reader samples">' + head + "".join(sections) + "</div></div>", group="read", math=True)
