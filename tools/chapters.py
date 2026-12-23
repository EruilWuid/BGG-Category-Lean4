"""Home, chapter guide, statement pages and reading routes."""
from layout import (badge, chapter_select, entry_url, esc, jump, link, number, search_input,
                    source_url, trail)
from tutorial import render_tutorial


def bruhat_figure():
    # The eight actual covers of S3. Longer labels sit above shorter ones.
    points = [(199, 236, "1"), (112, 166, "s₁"), (286, 166, "s₂"),
              (112, 92, "s₁s₂"), (286, 92, "s₂s₁"), (199, 22, "w₀")]
    edges = [(0, 1), (0, 2), (1, 3), (2, 4), (1, 4), (2, 3), (3, 5), (4, 5)]
    out = ['<figure class="orbit"><svg viewBox="0 -6 410 270" role="img" aria-labelledby="fig-title">',
           '<title id="fig-title">Bruhat order for the Weyl group of type A2, with eight covers</title>',
           '<path d="M37 22H352M37 92H352M37 166H352M37 236H352" stroke="currentColor" '
           'opacity=".14" stroke-dasharray="3 5"/>']
    for rank, y in enumerate((236, 166, 92, 22)):
        out.append(f'<text x="375" y="{y+4}" class="rank">{rank}</text>')
    for i, j in edges:
        x, y = points[i][:2]
        u, v = points[j][:2]
        cl = "path" if (i, j) in [(0, 1), (1, 4), (4, 5)] else "edge"
        out.append(f'<path class="{cl}" d="M{x} {y}L{u} {v}"/>')
    for i, (x, y, label) in enumerate(points):
        style = "orbit-node marked" if i in (0, 1, 4, 5) else "orbit-node"
        label = {"1": "1", "s₁": "s1", "s₂": "s2", "s₁s₂": "s1s2", "s₂s₁": "s2s1", "w₀": "w0"}[label]
        if len(label) > 1:
            label = "".join(f'<tspan dy="{-4 if j else 0}">{label[j]}</tspan>'
                            f'<tspan dy="4" font-size="72%">{label[j+1]}</tspan>' for j in range(0,len(label),2))
        out.append(f'<g class="{style}"><rect x="{x-30}" y="{y-17}" width="60" height="34" rx="17"/>'
                   f'<text x="{x}" y="{y+6}" text-anchor="middle">{label}</text></g>')
    out += ['</svg><figcaption><span>Bruhat order · Type A<sub>2</sub></span>',
            link("read/chapter-5.html#book-5-2", "See §5.2 ↗"), "</figcaption></figure>"]
    return "".join(out)


def shelf(site, key, *, pref=""):
    ch = site.book.chapters[key]
    guide = site.guide[key]
    n = len(ch.statements)
    label = ("Chapter " if key.isdigit() else "Appendix ") + key
    figure = f'{len(ch.sections)} sections' + (f' · {n} statements' if n else '')
    return link(pref + ch.slug + ".html", f'<span class="book-index">{esc(label)}</span>'
                f'<span><strong>{esc(ch.title)}</strong><small>{esc(guide["summary"])}</small></span>'
                f'<span class="stats">{figure}</span><span class="arrow" aria-hidden="true">→</span>', "shelf")


def home(site):
    facts, stats = site.facts, site.stats
    links = [("read/index.html", "01", "Read the book", "Follow Humphreys’s section order, with proofs and links to Lean."),
             ("graph/index.html", "02", "Explore dependencies", "Trace a statement’s prerequisites and see what uses it later."),
             ("api/index.html", "03", "Browse the Lean API", "Find signatures, source lines and the axioms used by each declaration.")]
    doors = "".join(link(url, f'<span class="door-no">{idx}</span><strong>{name}</strong>'
                         f'<span class="door-text">{hint}</span><span class="arrow" aria-hidden="true">↗</span>', "door")
                    for url, idx, name, hint in links)
    table = "".join(shelf(site, k, pref="read/") for k in "1234567")
    routes = [
        ("Verma modules", "From a highest vector to the unique simple head.",
         ["verma_universal_property", "verma_weight_basis", "verma_unique_simple_quotient"]),
        ("Reciprocity", "Compute standard multiplicities via projective covers.",
         ["flag_hom", "proj_hom_multiplicity", "proj_reciprocity"]),
        ("One wall", "See which simple survives, then translate back.",
         ["upper_survival", "wall_verma", "rank_one_shuffle"]),
    ]
    trails = "".join(f'<div class="route"><h3>{name}</h3><p>{text}</p>'
                     + "".join(site.label_link(l, "", "route-line") for l in labels)
                     + "</div>" for name, text, labels in routes)
    body = f"""<div class="hero">
<div><p class="eyebrow">A Lean 4 formalization &nbsp; / &nbsp; Chapters 1–7</p>
<h1>BGG <i>Category O</i></h1>
<p class="intro">Representations of semisimple Lie algebras, from highest weights to translation functors.</p>
<p class="lead-note">An English mathematical companion to James E. Humphreys, built with mathlib and Verso Blueprint.</p>
<div class="actions">{link("read/chapter-1.html", "Start Chapter 1 &nbsp; →", "primary")}
{link("read/chapter-0.html", "Review prerequisites", "outline")}</div></div>{bruhat_figure()}</div>
<div class="doors">{doors}</div>
<div class="verified">{badge("Checked", "ok")}<span>{facts['bookSections']} book sections</span>
<span>{facts['nodes']} Blueprint statements</span><span>{stats['indexedDeclarations']:,} Lean declarations</span>
{link("checks/index.html", "Verification report →")}</div>
<section class="home-block"><div class="between"><div><p class="eyebrow">Part I · Highest Weight Modules</p>
<h2>Chapters 1–7</h2></div>{link("read/index.html", "Contents and appendices ↗")}</div>
<div class="shelf-list">{table}</div></section>
<section class="home-block"><p class="eyebrow">Short reading routes</p><h2>Follow an argument</h2>
<div class="routes">{trails}</div></section>
<section class="notice"><div><h2>About this edition</h2>
<p>The chapter numbers follow <cite>Representations of Semisimple Lie Algebras in the BGG Category O</cite> (AMS, 2008).
The seven appendices include the PBW proof, invariant theory and a guide to assumptions and corrections.</p></div>
<div class="links">{link("read/examples.html","Try seven Lean proofs →")}
{link("read/appendix-g.html","Read the scope note →")}
{link("verso/index.html","Open native Verso ↗")}
{link("downloads/BGG-Book-source.zip","Download Lean project ↓", attrs=" download")}</div></section>"""
    site.page("index.html", "Representations of semisimple Lie algebras", body)


def contents(site):
    book = site.book
    groups = []
    for key, ch in book.chapters.items():
        guide = site.guide[key]
        path = ch.slug + ".html"
        site.search.append([ch.caption, ch.title, "read/" + path, guide["summary"]])
        if key == "0":
            groups.append('<h2 id="review">Prerequisites</h2>')
        if key == "1":
            groups.append('<h2 id="chapters">Part I. Highest Weight Modules</h2>')
        if key == "A":
            groups.append('<h2 id="appendices">Appendices</h2>')
        items = []
        for sec in ch.sections:
            href = path + "#" + sec.tag
            txt = number(sec.key) + '<span>' + site.tokens(sec.title) + '</span>'
            if sec.page is not None:
                txt += f'<span class="pageno">p. {sec.page}</span>'
            items.append(link(href, txt, "contents-line"))
            site.search.append(["§" + sec.key, sec.plain, "read/" + href, ch.title])
        groups += [f'<section class="contents-block" id="contents-{key}">', shelf(site, key),
                   '<div class="contents-grid">', *items, '</div></section>']
    subnav = "".join(link("#contents-" + k, esc(c.caption)) for k, c in book.chapters.items())
    body = """<div class="page-head"><p class="eyebrow">Book index</p><h1>Contents</h1>
<p class="intro">Read the mathematical argument in the book’s order. Each section links to Lean declarations and dependencies.</p>
<p class="muted">Page numbers refer to Humphreys (2008). The appendix proofs use independent numbering.</p>
<div class="actions"><a class="primary" href="chapter-1.html">Begin with Chapter 1 →</a>
<a class="outline" href="examples.html">Seven small Lean proofs</a><a class="outline" href="../verso/index.html">Native Verso view ↗</a></div></div>"""
    body += '<div class="contents-layout"><nav class="mini-nav" aria-label="Chapter list">' + subnav
    body += '</nav><div class="contents">' + "".join(groups) + '</div></div>'
    site.page("read/index.html", "Contents", body, group="read", math=True)


def prerequisites(site, b):
    title = "Proof dependencies" if b.kind == "proof" else "Statement dependencies"
    if not b.dependencies:
        return ""
    return (f'<details class="refs"><summary>{title} · {len(b.dependencies)}</summary>'
            + '<div class="ref-links">' + "".join(site.label_link(l) for l in b.dependencies)
            + "</div></details>")


def render_block(site, b):
    book = site.book
    if b.kind == "note":
        return '<div class="note">' + site.prose(b.body) + '</div>'
    if b.kind == "proof":
        original = book.statements[b.label]
        separate = original.section != b.section
        title = 'Proof of ' + esc(original.title) if separate else 'Proof'
        origin = (link(jump(book, original), "Statement in §" + original.section + " ↗", "forward-link")
                  if separate else "")
        return (f'<details class="proof" id="{b.anchor}" open><summary>{title}</summary>'
                f'<div class="proof-body">{origin}{site.prose(b.body)}'
                f'{prerequisites(site, b)}</div></details>')
    proof = book.proofs.get(b.label)
    related = ""
    if proof and proof.section != b.section:
        related = link(jump(book, proof), "Proof in §" + proof.section + " →", "forward-link")
    decls = []
    for name in b.decls:
        a = site.api[name]
        decls.append('<div class="support">' + site.decl_link(name) +
                     link(source_url(a), "Source · L" + str(a["line"]), "src-link") + '</div>')
    text = esc(b.title)
    head = (f'<div class="between"><span class="eyebrow">{esc(b.number)}</span>'
            + link("#" + b.anchor, "§", "perma", f' aria-label="Link to {text}"') + '</div>')
    site.search.append([f"§{b.section} · {b.number}", b.title, jump(book, b, ""),
                        b.label.replace("_", " ") + " " + book.sections[b.section].plain])
    links = link("../graph/index.html#" + b.label, "Graph ↗") + link("../verso/" + b.native, "Verso ↗")
    return (f'<article class="claim {b.kind}" id="{b.anchor}">{head}<h3>{text}</h3>'
            + site.prose(b.body) + related
            + f'<div class="claim-tools"><details class="decls"><summary>Lean · {len(decls)}</summary>'
            + '<div class="support-list">' + "".join(decls) + '</div></details>'
            + '<div class="links">' + links + '</div></div>' + prerequisites(site, b) + '</article>')


def read_chapter(site, ch):
    book, guide = site.book, site.guide[ch.key]
    def chapter_line(c):
        return link(c.slug + ".html", number(c.key) + esc(c.title), "compact-link",
                    ' aria-current="page"' if ch == c else "")

    chapters = list(book.chapters.values())
    pos = chapters.index(ch)
    nav = "".join(link("#" + s.tag, number(s.key) + f"<span>{site.tokens(s.title)}</span>",
                       "toc-line") for s in ch.sections)
    jump_list = "".join(chapter_line(c) for c in chapters)
    aside = f"""<aside class="book-aside">
<details class="switcher"><summary>All chapters</summary><nav aria-label="Switch chapter">{jump_list}</nav></details>
<details class="toc" open><summary>In this {ch.caption.split()[0].lower()}</summary>
<nav aria-label="Sections">{nav}</nav></details>
<div class="aside-tail"><a href="#top">Back to top ↑</a>
{link("../verso/" + ch.native,"Native Verso ↗")}</div></aside>"""
    intro = site.prose(ch.intro)
    route = "".join('<div class="study-step">' + site.label_link(l, cls="route-line")
                    + link(entry_url(site.api[guide["entryPoints"][l]]), "API ↗",
                           "src-link", f' aria-label="Lean API for {esc(book.titles[l])}"') + "</div>"
                    for l in guide["labels"])
    code = ""
    if guide.get("code"):
        code = ("<p>" + esc(guide["text"]) + "</p><p>" + esc(guide["code"]) + "</p>")
    step = (f'<details class="code-guide"><summary>Reading route and Lean guide</summary>'
            f'<div>{code}<div>{route}</div></div></details>') if route else ""
    tools = ('<button class="slim" id="proof-toggle" type="button" aria-pressed="false">Fold proofs</button>'
             if any(b.kind == "proof" for s in ch.sections for b in s.blocks) else "")
    if ch.key in "1234567":
        step += link("examples.html#example-" + ch.key, "Try this chapter’s Lean example →", "forward-link")
    opening = (trail([link("index.html", "Contents"), esc(ch.caption)])
               + f'<h1>{esc(ch.title)}</h1><p class="question">{esc(guide["question"])}</p>'
               + intro + step + '<div class="read-tools">'
               + f'<span>{len(ch.sections)} sections'
               + (f' · {len(ch.statements)} statements' if ch.statements else "") + "</span>" + tools + "</div>")
    sections = []
    for sec in ch.sections:
        page = f'<span class="pageno">Humphreys · p. {sec.page}</span>' if sec.page else ""
        rows = "\n".join(render_block(site, b) for b in sec.blocks)
        sections.append(f'<section class="section" id="{sec.tag}">'
                        f'<div class="between"><a class="section-link" href="#{sec.tag}">§ {esc(sec.key)}</a>{page}</div>'
                        f'<h2>{site.tokens(sec.title)}</h2>{rows}</section>')
    def turn(step_):
        if not (0 <= pos + step_ < len(chapters)):
            return "<span></span>"
        other = chapters[pos + step_]
        direction = "← Previous" if step_ < 0 else "Next →"
        return link(other.slug + ".html", f'<small>{direction}</small>{esc(other.caption)}. {esc(other.title)}')

    pager = '<nav class="pager" aria-label="Continue reading">' + turn(-1) + turn(1) + "</nav>"
    body = ('<div class="book-layout">' + aside + '<div class="reader">' + opening
            + "\n".join(sections) + pager + '</div></div>')
    site.page("read/" + ch.slug + ".html", f"{ch.caption}. {ch.title}", body, group="read",
              math=True, summary=guide["summary"])


def render_book(site):
    home(site)
    contents(site)
    render_tutorial(site)
    for chapter in site.book.chapters.values():
        read_chapter(site, chapter)
