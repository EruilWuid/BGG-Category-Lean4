"""Connect every public module to the text without conflating imports with mathematical uses."""
from __future__ import annotations

from collections import Counter, defaultdict, deque

from toolchain import BLUEPRINT, load
from verify import require

AREAS = {"CategoryO": "Category O", "Center": "Center", "Enveloping": "Enveloping algebras",
         "Examples": "Examples", "Jantzen": "Jantzen filtration", "Lie": "Lie theory",
         "Verma": "Verma modules", "Weight": "Weights and roots"}

# A supplementary file may be useful for a section without occurring in an import
# path to a named statement. These explicit suggestions are kept separate from BFS.
RELATED = {
    "BGG.CategoryO.ContravariantSimple": "4.1",
    "BGG.CategoryO.Cyclic": "1.1",
    "BGG.CategoryO.LoewySocleNaturality": "1.11",
    "BGG.CategoryO.StandardFiltrationExtensionProd": "3.7",
    "BGG.CategoryO.TwoFactorExact": "7.14",
    "BGG.CategoryO.VoganWallCohomology": "7.15",
    "BGG.CategoryO.VoganWallComplex": "7.15",
    "BGG.CategoryO.VoganWallHom": "7.15",
    "BGG.Center.Symmetrization": "1.10",
    "BGG.Enveloping.BundledCoefficientRestriction": "5.7",
    "BGG.Enveloping.BundledCoefficientTensor": "5.7",
    "BGG.Enveloping.CoefficientEnvelopingMaps": "5.7",
    "BGG.Enveloping.CoefficientTensorAction": "5.7",
    "BGG.Enveloping.Faithful": "0.5",
    "BGG.Enveloping.Span": "0.7",
    "BGG.Examples.Sl2.TranslationParameters": "7.15",
    "BGG.Lie.CEDegreeTwo": "6.3",
    "BGG.Lie.FilteredExactness": "6.3",
    "BGG.Verma.TensorInducedFiltration": "3.6",
    "BGG.Verma.WeakBGGPrincipalSplitting": "6.5",
    "BGG.Weight.RationalWeylRankOneReflection": "7.3",
    "BGG.Weight.RationalWeylRegularStabilizer": "7.3",
}


class Catalogue:
    def __init__(self, book, api, modules):
        self.book = book
        self.modules = modules
        notes = load(BLUEPRINT / "module-notes.json")
        names = set(modules) - {"BGG"}
        require(set(notes) == names, f"Module guide differs from imports: {set(notes) ^ names}")
        require(all(name.split(".")[1] in AREAS and notes[name].strip() for name in names),
                "Missing module classification or text")
        direct = defaultdict(list)
        counts = Counter(a["module"] for a in api.values())
        for label, item in book.statements.items():
            for n in item.decls:
                mod = api[n]["module"]
                if label not in direct[mod]:
                    direct[mod].append(label)
        # Each step moves from a cited module to one of the files it imports.
        # Ties use the first statement in the book and then sorted module names.
        routes = {k: [k] for k in direct}
        queue = deque(routes)
        while queue:
            m = queue.popleft()
            for dep in sorted(modules[m]["imports"]):
                if dep in names and dep not in routes:
                    routes[dep] = routes[m] + [dep]
                    queue.append(dep)
        extra = names - set(routes)
        require(extra <= set(RELATED), f"Supply a related section for {extra - set(RELATED)}")
        require(set(RELATED) <= names, "An editorial reference names a missing file")
        self.records = {}
        for m in sorted(names):
            route = routes.get(m, [])
            labels = direct[route[0]] if route else []
            section = book.statements[labels[0]].section if labels else RELATED[m]
            require(section in book.sections, f"Unknown section for {m}")
            self.records[m] = {
                "description": notes[m], "declarations": counts[m],
                "relation": ("cited" if m in direct else "imported") if route else "related",
                "section": section, "statements": labels, "path": route,
            }
        self.stats = dict(sorted(Counter(v["relation"] for v in self.records.values()).items()))

    def names(self, area):
        return [k for k in self.records if k.split(".")[1] == area]

    def render_links(self):
        return "\n".join(f"- [{title}](modules-{key}.md) · {len(self.names(key))} modules"
                         for key, title in AREAS.items())

    def render(self, area):
        names = self.names(area)
        parts = [
            "# Lean modules · " + AREAS[area],
            "[Book](README.md) · [Lean guide](lean-guide.md) · [Import conventions](../VERIFICATION.md)",
            f"The {len(names)} modules below are grouped by directory. Each row points to a source file and "
            "one place to read about the mathematics. A **citation** names a declaration in that file. "
            "An **import** follows a shortest path from a cited file to a supporting module. "
            "A **related** section is an editorial suggestion for an additional example or lemma. "
            "The API lists the import path and the other citations.",
        ]
        rows = ["| Lean source | Role | Book entry |", "| --- | --- | --- |"]
        for m in names:
            d = self.records[m]
            s = self.book.sections[d["section"]]
            source = "../" + m.replace(".", "/") + ".lean"
            title = m.removeprefix("BGG." + area + ".")
            note = d["description"].replace("|", "&#124;")
            label = {"cited": "Citation", "related": "Related", "imported": "Import"}[d["relation"]]
            target = self.book.statements[d["statements"][0]].anchor if d["statements"] else s.tag
            rows.append(f"| [{chr(96)}{title}{chr(96)}]({source}) | {note} | "
                        f"[{label} §{s.key}]({s.slug}.md#{target}) |")
        parts.append("\n".join(rows))
        return "\n\n".join(parts) + "\n"
