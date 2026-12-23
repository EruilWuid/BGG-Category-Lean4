"""Project the authored Verso blocks to Markdown and offline navigation.

The original #doc modules are authoritative. A successful parse does not count
as a proof. Edition.connect independently checks the native compiler output.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field
from graphlib import TopologicalSorter
import re

from toolchain import BLUEPRINT, ROOT, load
from verify import require

SRC = BLUEPRINT / "BGGBlueprint"
HEAD = re.compile(r'^#doc \(Manual\) "(Chapter|Appendix) ([0-7A-G])\. ([^"]+)" =>\n%%%\n(.*?)\n%%%\n', re.M | re.S)
SEC = re.compile(r"^# ([0-7A-G]\.\d+)\. (.+?)\n%%%\n(.*?)\n%%%\n", re.M | re.S)
NODE = re.compile(r'^:::(theorem|lemma_|definition|corollary|proposition|proof) "(\w+)"'
                  r'(?: \(lean := "([^"]+)"\))?(?: \(uses := "([^"]+)"\))?\n(.*?)\n:::(?=\n|$)', re.M | re.S)
REF = re.compile(r'\{ref "([a-z0-9-]+)"\}\[([^\]]+)\]')
MATH = re.compile(r"(\${1,2})\x60([^\x60]+)\x60")
TOKENS = re.compile(MATH.pattern + "|" + REF.pattern + r"|\x60([^\x60]+)\x60|\*([^*\n]+)\*")


def attr(text, name):
    return re.search(r'^' + name + r' := "([^"]+)"$', text, re.M)[1]


def split_names(text):
    return [s.strip() for s in (text or "").split(",") if s.strip()]


def math_title(text):
    return re.sub(r"\$([^$]+)\$", lambda m: "$" + chr(96) + m[1] + chr(96), text)


@dataclass
class Block:
    kind: str
    label: str
    body: str
    decls: list[str]
    dependencies: list[str]
    section: str
    line: int
    title: str = ""
    native: str = ""
    number: str = ""

    @property
    def anchor(self):
        return ("proof-" if self.kind == "proof" else "stmt-") + self.label


@dataclass
class Section:
    key: str
    title: str
    plain: str
    tag: str
    slug: str
    page: int | None
    line: int
    blocks: list[Block] = field(default_factory=list)

    @property
    def statements(self):
        return [b for b in self.blocks if b.decls]


@dataclass
class Chapter:
    key: str
    title: str
    slug: str
    tag: str
    src: str
    intro: str
    sections: list[Section] = field(default_factory=list)
    native_path: str = ""

    @property
    def caption(self):
        return ("Chapter " if self.key.isdigit() else "Appendix ") + self.key

    @property
    def native(self):
        return self.native_path or (self.slug + "/index.html")

    @property
    def statements(self):
        return [b for s in self.sections for b in s.statements]


class Edition:
    def __init__(self):
        self.chapters = {}
        self.sections = {}
        self.statements = {}
        self.proofs = {}
        self.refs = {}
        self.titles = load(BLUEPRINT / "titles.json")
        self.toc = load(BLUEPRINT / "contents.json")
        self.book_sections = {s["section"]: s for c in self.toc for s in c["sections"]}
        self.formulas = []
        main = (SRC / "Blueprint.lean").read_text(encoding="utf-8-sig")
        include = re.findall(r'^\{include (\d+) BGGBlueprint\.(\w+)\}$', main, re.M)
        want = [(str(int(i != 0)), f"Chapter{i}") for i in range(8)]
        want += [("0", f"Appendix{i}") for i in "ABCDEFG"]
        require(include == want, "Unexpected chapter order or heading level")
        for _, name in include:
            self.read_chapter(SRC / (name + ".lean"))
        self.edges = {}
        self.outgoing = {k: [] for k in self.statements}
        self.check()
        self.status = None

    def read_chapter(self, path):
        text = path.read_text(encoding="utf-8-sig")
        header, = HEAD.finditer(text)
        kind, key, title, opts = header.groups()
        require(path.stem == kind + key, path.name)
        parts = list(SEC.finditer(text))
        require(parts, f"No sections in {path}")
        intro = text[header.end():parts[0].start()].strip()
        require(":::" not in intro and intro, f"Unexpected introduction in {path}")
        ch = Chapter(key, title, attr(opts, "file"), attr(opts, "tag"),
                     path.relative_to(ROOT).as_posix(), intro)
        self.chapters[key] = ch
        self.refs[ch.tag] = (ch.slug, "top")
        if key.isdigit():
            chapter = self.toc[int(key)]
            require(title == chapter["title"], f"Wrong title for {path.name}")
            require(len(parts) == len(chapter["sections"]), f"Section count in {path.name}")
        for i, match in enumerate(parts):
            code, name, opts = match.groups()
            require(code == f"{key}.{i+1}", f"Section order in {path.name} at {code}")
            info = self.book_sections.get(code, {})
            if key.isdigit():
                require(name == math_title(info.get("mathTitle", info["title"])), f"Title of {code}")
            sec = Section(code, name, info.get("title", name), attr(opts, "tag"), ch.slug,
                          info.get("book_page"), text[:match.start()].count("\n") + 1)
            ch.sections.append(sec)
            self.sections[code] = sec
            self.refs[sec.tag] = (ch.slug, sec.tag)
            pos = match.end()
            end = parts[i + 1].start() if i + 1 < len(parts) else len(text)

            def extra(left, right):
                body = text[left:right].strip()
                require(":::" not in body and "%%%" not in body, f"Unparsed directive in {code}")
                if body:
                    sec.blocks.append(Block("note", "", body, [], [], code, text[:left].count("\n") + 1))

            for node in NODE.finditer(text, pos, end):
                extra(pos, node.start())
                style, label, decls, deps, body = node.groups()
                part = Block(style.rstrip("_"), label, body.strip(), split_names(decls),
                             split_names(deps), code, text[:node.start()].count("\n") + 1,
                             self.titles[label])
                proof = style == "proof"
                owner = self.proofs if proof else self.statements
                require(label not in owner, f"Duplicate {style} {label}")
                require(bool(part.decls) != proof, f"Missing or misplaced Lean reference at {label}")
                require(len(set(part.decls)) == len(part.decls), f"Repeated Lean reference at {label}")
                require(part.body and ":::" not in part.body, f"Incomplete block at {label}")
                owner[label] = part
                sec.blocks.append(part)
                pos = node.end()
            extra(pos, end)
            require(sec.blocks and (sec.statements or key.isalpha()), f"Empty section {code}")

    def check(self):
        require(set(self.statements) == set(self.titles), "Title index disagrees with Verso labels")
        require(set(self.proofs) == {l for l, b in self.statements.items() if b.kind != "definition"},
                "A statement has no proof, or a proof is detached")
        for ch in self.chapters.values():
            self.check_text(ch.key, ch.intro)
            for s in ch.sections:
                self.check_text(s.key, s.title)
                for b in s.blocks:
                    self.check_text(s.key, b.body)
                    require(len(set(b.dependencies)) == len(b.dependencies), f"Duplicate use at {b.label}")
                    for dep in b.dependencies:
                        require(dep in self.statements, f"Unknown dependency {dep} in {b.label}")
                        edge = (dep, b.label)
                        if edge not in self.edges:
                            self.outgoing[dep].append(b.label)
                        self.edges.setdefault(edge, set()).add("proof" if b.kind == "proof" else "statement")
        order = TopologicalSorter({k: self.dependencies(k) for k in self.statements})
        self.topological = list(order.static_order())

    def check_text(self, place, text):
        rest = TOKENS.sub("", text)
        require(not re.search(r"[\x60{}\\*$]", rest), f"Unparsed markup in {place}: {rest[:160]}")
        for ref, _ in REF.findall(text):
            require(ref in self.refs, f"Invalid cross-reference {ref}")
        for sign, value in MATH.findall(text):
            require(sign == "$$" or "\n" not in value, f"Broken inline math in {place}: {value}")
            self.formulas.append([place, sign == "$$", value])

    def dependencies(self, label):
        deps = list(self.statements[label].dependencies)
        if label in self.proofs:
            deps.extend(self.proofs[label].dependencies)
        return list(dict.fromkeys(deps))

    def where(self, block):
        return self.sections[block.section].slug, block.anchor

    def metrics(self):
        counts = Counter(n.kind for n in self.statements.values())
        return {
            "chapters": 7,
            "bookSections": sum(len(ch.sections) for k, ch in self.chapters.items() if k in "1234567"),
            "reviewSections": len(self.chapters["0"].sections),
            "appendices": len(self.chapters) - 8,
            "nodes": len(self.statements),
            "kinds": dict(sorted(counts.items())),
            "proofs": len(self.proofs),
            "dependencies": len(self.edges),
            "crossChapter": sum(self.statements[a].section[0] != self.statements[b].section[0]
                                for a, b in self.edges),
            "leanReferences": len({n for b in self.statements.values() for n in b.decls}),
            "mathExpressions": len(self.formulas),
        }

    def check_declarations(self, api):
        missing = {n for b in self.statements.values() for n in b.decls} - set(api)
        require(not missing, f"Blueprint links absent from the Lean API: {sorted(missing)}")

    def connect(self, native, api):
        """Check all hand-authored edges and explicit Lean associations against Verso Blueprint."""
        self.check_declarations(api)
        xref = load(native / "xref.json")["Verso.Genre.Manual.section"]["contents"]
        for ch in self.chapters.values():
            rec, = xref[ch.tag]
            ch.native_path = rec["address"].strip("/") + "/index.html"
            require((native / ch.native).is_file(), f"Missing generated chapter file {ch.native}")
        manifest = load(native / "-verso-data/blueprint-manifest.json")
        graph, = manifest["graphs"]
        nodes = {a["label"]: a for a in graph["nodes"]}
        previews = {a["key"]: a for a in manifest["previews"]}
        require(len(nodes) == len(graph["nodes"]) and set(nodes) == set(self.statements),
                f"Graph mismatch: {set(nodes) ^ set(self.statements)}")
        edges = {(e["source"], e["target"]): set(e["axes"]) for e in graph["edges"]}
        if edges != self.edges:
            diff = [k for k in set(edges) | set(self.edges) if edges.get(k) != self.edges.get(k)]
            raise ValueError(f"{len(diff)} dependency differences between Verso and the reader: {diff[:5]}")
        for label, b in self.statements.items():
            n = nodes[label]
            require(n["kind"] == b.kind and not any(n["warnings"].values()),
                    f"Verso node problem: {label} {n['warnings']}")
            require((n["statementStatus"], n["proofStatus"]) == ("formalized", "formalizedWithAncestors"),
                    f"Incomplete Verso node: {label} {n['proofStatus']}")
            preview = previews[n["previewKey"]]
            declared = preview["codeData"]["externalDecls"]
            require({d["canonical"] for d in declared} == set(b.decls), f"Lean links for {label}")
            for d in declared:
                require(d["present"] and d["provedStatus"] == "proved", f"Missing proof: {d['canonical']}")
            b.native = n["href"].replace("/#", "/index.html#")
            b.number = n["title"]
            if label in self.proofs:
                proof = self.proofs[label]
                proof.native = previews[label + "--proof"]["href"].replace("/#", "/index.html#")
                proof.number = n["title"]
        self.status = {"nodeStatus": "formalizedWithAncestors", "checks": ["vbp check", "native graph",
                       "proof links", "Lean declaration names", "chapter and section order"],
                       "manifestSchema": manifest["vbpInternalSchemaVersion"]}


if __name__ == "__main__":
    print(Edition().metrics())
