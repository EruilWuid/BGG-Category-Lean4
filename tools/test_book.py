"""Regression tests for the publication layer. No network or Lean build is needed."""
import unittest

from book import Edition
from toolchain import ROOT, BLUEPRINT, load
from native import install_search, native_link, safe_paths
from reading import md, study_guide
from reference import mk_source_lines
from verify import proof_code


class ContentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.book = Edition()

    def test_book_order_and_coverage(self):
        sections = [c["section"] for h in self.book.toc for c in h["sections"]]
        self.assertEqual(sections, [s for s in self.book.sections if s[0].isdigit()])
        self.assertEqual(self.book.metrics()["bookSections"], 92)
        self.assertEqual(set(study_guide(self.book)), set("01234567ABCDEFG"))
        self.assertEqual(self.book.proofs["integral_stabilizer_theorem"].section, "C.4")
        self.assertEqual(self.book.proofs["gabber_joseph"].section, "F.5")

    def test_all_module_descriptions(self):
        names = {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".")
                 for p in (ROOT / "BGG").rglob("*.lean")}
        notes = load(BLUEPRINT / "module-notes.json")
        self.assertEqual(set(notes), names)
        self.assertTrue(all(x.strip() for x in notes.values()))

    def test_graph_orientation_and_order(self):
        order = {k: i for i, k in enumerate(self.book.topological)}
        for (src, tgt), kind in self.book.edges.items():
            self.assertLess(order[src], order[tgt])
            self.assertIn(src, self.book.dependencies(tgt))
            self.assertIn(tgt, self.book.outgoing[src])
            self.assertLessEqual(kind, {"statement", "proof"})
        self.assertIn("arbitrary_antidominant_flag", self.book.dependencies("jantzen_length"))
        self.assertIn("bgg_euler", self.book.dependencies("weyl_character"))

    def test_missing_lean_declaration_is_fatal(self):
        api = {d for b in self.book.statements.values() for d in b.decls}
        api.remove("BGG.Verma.embeds_iff_strongLinkage")
        with self.assertRaisesRegex(ValueError, "embeds_iff_strongLinkage"):
            self.book.check_declarations(api)

    def test_math_and_internal_references(self):
        raw = 'Let $\x60a\x60 be fixed.\n\n$$\x60a+b=b+a\x60\n\nSee {ref "book-7-8"}[the equivalence].'
        out = md(self.book, raw)
        self.assertIn("Let $a$ be fixed.", out)
        self.assertIn("\n\n$$\na+b=b+a\n$$\n\n", out)
        self.assertIn("[the equivalence](chapter-7.md#book-7-8)", out)
        self.assertNotIn(chr(96), out)

    def test_nested_comments_and_line_numbers(self):
        raw = '/- sorry /- admit -/ axiom -/\n-- sorry\ndef note := "admit"\nexample : True := by sorry'
        clean = proof_code(raw)
        self.assertEqual(clean.count("\n"), 3)
        self.assertEqual(clean.count("sorry"), 1)
        self.assertNotIn("admit", clean)
        self.assertNotIn("axiom", clean)

    def test_explicit_native_links(self):
        xref = {"sections": {"contents": {"first": [{"address": "/part-i/chapter-1/", "id": "book-1-1"}]}}}
        self.assertEqual("part-i/index.html#book-part-i", native_link("part-i/#book-part-i", xref))
        self.assertEqual("index.html", native_link("", xref))
        self.assertEqual("part-i/chapter-1/index.html#book-1-1",
                         native_link("find/?domain=sections&amp;name=first", xref))
        self.assertEqual("https://example.org/", native_link("https://example.org/", xref))

    def test_search_can_initialize_after_load(self):
        src = 'window.addEventListener("load", () => { mount(); });'
        adjusted = install_search(src)
        self.assertIn('document.readyState === "complete"', adjusted)
        self.assertIn("once: true", adjusted)
        self.assertEqual(adjusted.count("mount();"), 1)
        with self.assertRaises(ValueError):
            install_search("an unknown upstream version")

    def test_relative_provenance(self):
        data = {"externalDecls": [{"sourcePath?": "D:" + "/project/lib/BGG/Verma/Hom.lean",
                 "location":{"path":"/" + "home/test/blueprint/BGGBlueprint/Chapter1.lean"}}]}
        safe_paths(data)
        item = data["externalDecls"][0]
        self.assertEqual(item["sourcePath?"], "BGG/Verma/Hom.lean")
        self.assertEqual(item["location"]["path"], "BGGBlueprint/Chapter1.lean")

    def test_source_projection(self):
        code = '/- outer\n  /- inner -/ still outer -/\n\nexample : 1 < 2 := by decide\n'
        lines = list(mk_source_lines(code, {}))
        self.assertEqual(len(lines), 4)
        self.assertIn('id="L3"', lines[2])
        self.assertIn("&lt;", lines[3])
        self.assertNotIn("1 < 2", lines[3])
        self.assertIn('class="comment"', lines[1])


if __name__ == "__main__":
    unittest.main()
