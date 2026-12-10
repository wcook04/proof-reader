"""The parts of the pipeline that decide whether a link is real."""

import hashlib
import json
import sys
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import paper
import reading
import transcribe


def words(*texts):
    return [{"page": 1, "box": [i * 10.0, 100.0, i * 10.0 + 8, 110.0], "text": t} for i, t in enumerate(texts)]


class FindQuote(unittest.TestCase):
    def test_finds_a_plain_quote(self):
        self.assertEqual(paper.find_quote("the quick fox", words("see", "the", "quick", "fox", "run")), [1])

    def test_joins_a_word_split_at_a_line_break(self):
        self.assertEqual(paper.find_quote("type-safe unembedding", words("type-safe", "unem-", "bedding")), [0])

    def test_curly_and_straight_quotes_match(self):
        self.assertEqual(paper.find_quote("a ‘closed world’ axiom", words("a", "'closed", "world'", "axiom")), [0])

    def test_reports_each_occurrence(self):
        self.assertEqual(paper.find_quote("the fox", words("the", "fox", "and", "the", "fox")), [0, 3])

    def test_misses_words_that_are_not_there(self):
        self.assertEqual(paper.find_quote("the wolf", words("the", "fox")), [])

    def test_a_partial_last_word_still_needs_its_letters(self):
        self.assertEqual(paper.find_quote("the foxes", words("the", "fox")), [])


class NumberedPdfIndex(unittest.TestCase):
    listing = """
Page  Destination                 Name
   1 [ XYZ   80  500 null      ] "theorem.6.2"
   1 [ XYZ   80  620 null      ] "theorem.6.1"
   1 [ XYZ  280  580 null      ] "equation.6.2"
   1 [ XYZ   80  720 null      ] "page.1"
"""
    words = [
        {"page": 1, "box": [80, 178, 147, 189], "text": "Hypothesis"},
        {"page": 1, "box": [150, 178, 165, 189], "text": "6.1"},
        {"page": 1, "box": [512, 216, 536, 228], "text": "(6.2)"},
        {"page": 1, "box": [80, 298, 129, 309], "text": "Theorem"},
        {"page": 1, "box": [132, 298, 150, 309], "text": "6.2."},
    ]

    def index(self, entries=None, *, words=None):
        passages = {"hypothesis": {"lean": ["Example.Premise"]}, "outline": {"lean": []}}
        argument = {"nodes": [{"id": "hypothesis", "status": "open"}]}
        with patch.object(paper.subprocess, "check_output", return_value=self.listing):
            return paper.numbered_pdf_index(
                Path("example.pdf"), [(612, 792)], self.words if words is None else words,
                entries or {}, passages, argument,
            )

    def test_orders_destinations_and_distinguishes_colliding_numbers(self):
        index = self.index({
            "theorem.6.1": {"title": "The remaining premise",
                            "lean_link": {"passage": "hypothesis", "relation": "direct"}},
            "equation.6.2": {"title": "Required bound",
                             "lean_link": {"passage": "hypothesis", "relation": "related"}},
        })
        self.assertEqual([entry["id"] for entry in index], ["theorem.6.1", "equation.6.2", "theorem.6.2"])
        self.assertEqual([entry["label"] for entry in index], ["Hypothesis 6.1", "Equation (6.2)", "Theorem 6.2"])
        self.assertEqual(index[1]["point"], [280, 212])
        self.assertEqual(index[1]["label_rect"], [512, 216, 536, 228])
        self.assertEqual(index[0]["status"], "open")
        self.assertNotIn("status", index[1])
        self.assertNotIn("lean_link", index[2])

    def test_rejects_unconfirmed_headings_and_links(self):
        with self.assertRaisesRegex(paper.PaperError, "unique printed label for theorem.6.1"):
            self.index(words=self.words[1:])
        with self.assertRaisesRegex(paper.PaperError, "no numbered PDF destination for figure.1"):
            self.index({"figure.1": {"title": "An absent figure"}})
        with self.assertRaisesRegex(paper.PaperError, "needs a resolved Lean passage"):
            self.index({"theorem.6.1": {"lean_link": {"passage": "outline", "relation": "direct"}}})


class NumberedPdfReferences(unittest.TestCase):
    def test_keeps_local_links_by_destination_in_source_order(self):
        import tempfile
        from pypdf import PdfWriter
        from pypdf.generic import NameObject, TextStringObject

        writer = PdfWriter()
        writer.add_blank_page(612, 792)
        writer.add_blank_page(612, 792)
        writer.add_annotation(0, {
            "/Subtype": NameObject("/Link"), "/Rect": [110, 500, 130, 512],
            "/A": {"/S": NameObject("/GoTo"), "/D": TextStringObject("theorem.6.2")},
        })
        direct = writer.add_annotation(0, {"/Subtype": NameObject("/Link"), "/Rect": [40, 600, 60, 612]})
        direct[NameObject("/Dest")] = NameObject("/equation.6.2")
        writer.add_annotation(0, {
            "/Subtype": NameObject("/Link"), "/Rect": [210, 490, 230, 502],
            "/A": {"/S": NameObject("/GoToR"), "/D": TextStringObject("theorem.6.2")},
        })
        writer.add_annotation(1, {
            "/Subtype": NameObject("/Link"), "/Rect": [40, 600, 60, 612],
            "/A": {"/S": NameObject("/GoTo"), "/D": TextStringObject("cite.other")},
        })
        writer.add_annotation(1, {
            "/Subtype": NameObject("/Link"), "/Rect": [80, 600, 100, 612],
            "/A": {"/S": NameObject("/GoTo"), "/D": NameObject("/theorem.6.2")},
        })
        with tempfile.TemporaryDirectory() as scratch:
            pdf = Path(scratch) / "references.pdf"
            writer.write(pdf)
            sizes = [(612, 792)] * 2
            reader = paper.pdf_annotation_reader(pdf, sizes)
            references = paper.pdf_reference_positions(reader, sizes, {"theorem.6.2", "equation.6.2"})
            transcription_links, _, _ = transcribe.read_links(pdf)

        self.assertEqual(references, [
            {"page": 1, "rect": [40, 180, 60, 192], "target": "equation.6.2"},
            {"page": 1, "rect": [110, 280, 130, 292], "target": "theorem.6.2"},
            {"page": 2, "rect": [80, 180, 100, 192], "target": "theorem.6.2"},
        ])
        self.assertEqual(transcription_links[1][2]["target"], "theorem.6.2")
        self.assertEqual(transcription_links[2][0]["target"], "cite.other")


class PdfBibliography(unittest.TestCase):
    def test_keeps_the_printed_entry_and_its_wrapped_link_label(self):
        reader = SimpleNamespace(
            named_destinations={"cite.archive": SimpleNamespace(left=0, top=695)},
            pages=[SimpleNamespace(mediabox=SimpleNamespace(height=792))],
            get_destination_page_number=lambda dest: 0,
        )
        entry_words = words("[1]", "An", "example.")
        entry_words.extend([
            {"page": 1, "box": [10, 115, 18, 125], "text": "Original"},
            {"page": 1, "box": [10, 130, 18, 140], "text": "archive."},
        ])
        metadata = {"cite.archive": {"title": "An example", "text": "[1] An example. Original archive."}}
        url = "https://example.org/archive"
        annotations = [
            {"uri": True, "target": url, "box": [9, 114, 19, 126]},
            {"uri": True, "target": url, "box": [9, 129, 19, 141]},
            {"uri": True, "target": "https://example.org/other", "box": [9, 150, 20, 164]},
        ]
        with patch.object(paper, "pdf_link_boxes", return_value={1: annotations}):
            result = paper.pdf_bibliography(reader, entry_words, metadata)
            with self.assertRaisesRegex(paper.PaperError, "cannot locate the printed text"):
                paper.pdf_bibliography(reader, entry_words, {"cite.archive": {
                    "title": "An example", "text": "[2] An example. Original archive.",
                }})
        self.assertEqual(result, [{
            "id": "cite.archive", "label": "[1]", "page": 1,
            "title": "An example", "text": "[1] An example. Original archive.",
            "rects": [[0, 100, 28, 110], [10, 115, 18, 125], [10, 130, 18, 140]],
            "links": [{"url": url, "label": "Original archive"}],
        }])


class WrittenNames(unittest.TestCase):
    """A written name must meet the name Lean compiled, or the declaration drops out of the page."""

    def test_guillemets_only_quote_a_name(self):
        self.assertEqual(paper.written_name("«Sort»"), "Sort")

    def test_root_only_places_a_name(self):
        self.assertEqual(paper.written_name("_root_.BSmtLibSpec.Lexer.Handed.received"), "BSmtLibSpec.Lexer.Handed.received")

    def test_an_ordinary_name_is_unchanged(self):
        self.assertEqual(paper.written_name("Term.Valid"), "Term.Valid")


class Statements(unittest.TestCase):
    def test_a_theorem_ends_at_its_assignment(self):
        lines = ["theorem a {x : Nat}", "  : x = x := by", "  rfl"]
        self.assertEqual(paper.statement_end(lines, 1, 3, "theorem"), 2)

    def test_an_assignment_on_its_own_line_is_not_the_statement(self):
        lines = ["def a : Nat -> Nat", "  := fun x => x"]
        self.assertEqual(paper.statement_end(lines, 1, 2, "def"), 1)

    def test_equations_are_the_body(self):
        lines = ["def a : Nat -> Nat", "  | 0 => 0", "  | n => n"]
        self.assertEqual(paper.statement_end(lines, 1, 3, "def"), 1)

    def test_a_named_argument_inside_brackets_does_not_end_it(self):
        lines = ["theorem a (h : f (x := 1) = 2) : True := by", "  trivial"]
        self.assertEqual(paper.statement_end(lines, 1, 2, "theorem"), 1)

    def test_an_instance_ends_at_where(self):
        lines = ["instance a : B where", "  c := 1"]
        self.assertEqual(paper.statement_end(lines, 1, 2, "instance"), 1)

    def test_a_type_is_read_whole(self):
        self.assertEqual(paper.statement_end(["inductive A where", "  | b : A"], 1, 2, "inductive"), 2)

    def test_finds_the_comment_directly_above(self):
        lines = ["/-", "why", "-/", "", "theorem a : True := trivial"]
        self.assertEqual(paper.comment_above(lines, 5), [1, 3])

    def test_code_above_is_no_comment(self):
        self.assertIsNone(paper.comment_above(["def b := 1", "theorem a : True := trivial"], 2))


class PlainTitles(unittest.TestCase):
    def test_words_pass(self):
        self.assertIsNone(paper.plain_problem("isoR", "Contextual round trip"))

    def test_the_raw_name_is_not_a_title(self):
        self.assertIn("Lean name", paper.plain_problem("isoR", "isoR"))

    def test_a_camel_case_name_is_not_a_title(self):
        self.assertIn("Lean name", paper.plain_problem("isoR", "fromIndexOf"))

    def test_a_title_fits_a_card(self):
        self.assertIn("characters", paper.plain_problem("a", "a very long title that will never fit inside a small card"))

    def test_empty_is_refused(self):
        self.assertIn("empty", paper.plain_problem("a", " "))


class Mentions(unittest.TestCase):
    def test_finds_names_inside_punctuation(self):
        found = paper.find_mentions(words("the", "(unembed),", "unembedded"), ["unembed"])
        self.assertEqual([m["name"] for m in found], ["unembed"])

    def test_prefers_the_longer_name(self):
        found = paper.find_mentions(words("STLCCtx"), ["STLC", "STLCCtx"])
        self.assertEqual([m["name"] for m in found], ["STLCCtx"])


class Ink(unittest.TestCase):
    def test_finds_the_box_of_dark_pixels(self):
        white, black = 255, 0
        rows = [[white] * 4, [white, black, white, white], [white, white, black, white]]
        image = b"P5\n4 3\n255\n" + bytes(sum(rows, []))
        self.assertEqual(paper.dark_box(image), (1, 1, 3, 3))

    def test_a_blank_page_has_no_box(self):
        self.assertIsNone(paper.dark_box(b"P5\n2 2\n255\n" + bytes([255] * 4)))


class Rects(unittest.TestCase):
    def test_one_rectangle_per_printed_line(self):
        row = words("one", "two")
        row[1]["box"] = [0.0, 120.0, 8.0, 130.0]
        page, rects, last = paper.span_rects("one two", 0, row)
        self.assertEqual((page, last, len(rects)), (1, 1, 2))


class DeclarationLine(unittest.TestCase):
    def test_a_docstring_above_an_attribute_is_still_its_comment(self):
        self.assertEqual(paper.comment_above(["/-- Adding zero. -/", "@[simp]", "theorem a : True := trivial"], 3), [1, 1])

    def test_a_plain_declaration_stays_where_it_is(self):
        self.assertEqual(paper.declaration_line(["theorem a : True := trivial"], 1, 1), 1)

    def test_skips_a_docstring(self):
        lines = ["/-- Adding zero.", "theorem in prose, not code. -/", "theorem a : True := trivial"]
        self.assertEqual(paper.declaration_line(lines, 1, 3), 3)

    def test_skips_an_attribute_on_its_own_line(self):
        lines = ["/-- Adding zero. -/", "@[simp]", "theorem a : True :=", "  trivial"]
        self.assertEqual(paper.declaration_line(lines, 1, 4), 3)


class Written(unittest.TestCase):
    def test_keeps_what_people_write(self):
        for line in ("theorem isoL", "private def x", "@[simp] theorem y", "instance foo : Bar", "axiom closedWorld", "noncomputable def z"):
            self.assertTrue(paper.WRITTEN.match(line), line)

    def test_reads_the_declared_name(self):
        self.assertEqual(paper.WRITTEN.match("inductive Ty : Type").group(2), "Ty")
        self.assertEqual(paper.WRITTEN.match("theorem isoL {ts : Ctx}").group(2), "isoL")
        self.assertEqual(paper.WRITTEN.match("class ReifyIndex (ts : Ctx)").group(2), "ReifyIndex")
        self.assertEqual(paper.WRITTEN.match("instance : Foo").group(2), "")

    def test_skips_constructors_and_fields(self):
        for line in ("  | Var : Index ts t -> STLC ts t", "  reify : ProxyTop ts t -> Index ts' t", "deriving Repr"):
            self.assertFalse(paper.WRITTEN.match(line), line)


class Reachable(unittest.TestCase):
    def test_follows_uses_from_the_goals_and_stops(self):
        uses = {"a": {"b": "value"}, "b": {"c": "value"}, "c": {}, "d": {"a": "value"}}
        self.assertEqual(paper.reachable(["a"], uses), {"a", "b", "c"})


class WordForWord(unittest.TestCase):
    """The reading copy may differ from the PDF only where a line end split a word."""

    def differs(self, theirs, ours):
        return bool(reading.compare(theirs.split(), ours.split())[1])

    def test_the_same_words_pass(self):
        self.assertFalse(self.differs("one two three", "one two three"))

    def test_a_changed_word_is_caught(self):
        self.assertTrue(self.differs("this is a straightforward induction", "this is a simple induction"))

    def test_a_changed_symbol_in_code_is_caught(self):
        self.assertTrue(self.differs("data Ty = Unit | Ty :-> Ty", "data Ty = Unit | Ty :=> Ty"))

    def test_a_dropped_word_is_caught(self):
        self.assertTrue(self.differs("one two three four", "one two four"))

    def test_an_added_word_is_caught(self):
        self.assertTrue(self.differs("one two three", "one two extra three"))

    def test_a_word_split_at_a_line_end_passes(self):
        self.assertFalse(self.differs("type-safe unem- bedding is hard", "type-safe unembedding is hard"))

    def test_a_real_hyphen_broken_at_a_line_end_passes(self):
        self.assertFalse(self.differs("the co-de- Bruijn form", "the co-de-Bruijn form"))

    def test_a_footnote_moved_up_the_page_passes(self):
        theirs = "first words of the page then the end 1 a note at the foot of it"
        ours = "first words of the page 1 a note at the foot of it then the end"
        self.assertFalse(self.differs(theirs, ours))

    def test_a_formula_spaced_differently_passes(self):
        self.assertFalse(self.differs("term λx . ( x , x ) drops", "term λx.(x,x) drops"))

    def test_each_of_our_words_learns_its_pdf_word(self):
        found, _ = reading.compare(["a", "b", "c"], ["a", "b", "c"])
        self.assertEqual(found, {0: 0, 1: 1, 2: 2})


class Setting(unittest.TestCase):
    def test_blocks_end_words(self):
        self.assertEqual(reading.parse("<p>one</p><p>two</p>").visible.split(), ["one", "two"])

    def test_tags_do_not_end_words(self):
        self.assertEqual(reading.parse("<p>un<em>embed</em></p>").visible.split(), ["unembed"])

    def test_entities_read_as_the_reader_sees_them(self):
        self.assertEqual(reading.parse("<p>a -&gt; b</p>").visible.split(), ["a", "->", "b"])

    def test_a_formula_is_one_piece_with_its_reading(self):
        page = reading.parse('<p>so <span class="m" data-m="3">λx.x</span> holds</p>')
        self.assertEqual([p.raw for p in page.parts if p.kind == "math"], ["3"])
        self.assertEqual(page.visible.split(), ["so", "λx.x", "holds"])

    def test_a_script_cannot_get_in(self):
        for source in ("<script>x</script>", '<img src=x onerror="y">', '<a href="javascript:z">', "<iframe>"):
            with self.assertRaises(reading.ReadingError):
                reading.check_tags(source)

    def test_the_tags_a_paper_needs_pass(self):
        reading.check_tags('<figure id="fig-1"><figcaption>x</figcaption></figure><div class="code-columns"></div>')


class Placing(unittest.TestCase):
    def test_a_quote_is_found_across_code_and_prose(self):
        page = reading.parse("<p>We add <code>Star</code>, which introduces it.</p>")
        spots, errors = reading.locate(page, [{"id": "a", "quote": "We add Star, which"}])
        self.assertEqual(errors, [])
        self.assertEqual(page.visible[spots["a"][0]:spots["a"][1]].strip(), "We add Star, which")

    def test_a_quote_that_is_not_there_is_an_error(self):
        _, errors = reading.locate(reading.parse("<p>one two</p>"), [{"id": "a", "quote": "three"}])
        self.assertEqual(len(errors), 1)

    def test_a_repeated_quote_needs_telling_apart(self):
        page = reading.parse("<p>one two</p><p>one two</p>")
        self.assertEqual(len(reading.locate(page, [{"id": "a", "quote": "one two"}])[1]), 1)
        self.assertEqual(reading.locate(page, [{"id": "a", "quote": "one two", "nth": 2}])[1], [])

    def test_only_code_counts_as_a_lean_name(self):
        page = reading.parse("<p>An Index is here, and <code>Index</code> there.</p>")
        found = reading.names_in(page, ["Index"], [], None)
        self.assertEqual(len(found), 1)
        self.assertEqual(page.visible[found[0][0]:found[0][1]], "Index")

    def test_names_keep_to_the_sections_the_lean_covers(self):
        source = '<h2 id="s-3">T</h2><p><code>Ty</code></p><h2 id="s-4">U</h2><p><code>Ty</code></p>'
        page = reading.parse(source)
        ranges = reading.section_ranges(page, [{"id": "s-3"}, {"id": "s-4"}])
        self.assertEqual(len(reading.names_in(page, ["Ty"], ranges, ["3"])), 1)

    def test_a_mark_crossing_code_stays_well_formed(self):
        page = reading.parse("<p>We add <code>Star</code> here</p>")
        spots, _ = reading.locate(page, [{"id": "a", "quote": "add Star here"}])
        out = reading.weave(page, spots, [], {}, [], "./#/x")
        self.assertEqual(out.count('<span class="q" data-p="a">'), 3)
        self.assertEqual(out.count("<code>"), 1)


class Drafting(unittest.TestCase):
    def run_of(self, left, top, text="abcd"):
        font = transcribe.Font(13, "Inconsolata", "#000000", True, False, False, False, False)
        return transcribe.Run(1, top, left, len(text) * 6.7, 17, font, text)

    def test_columns_with_rows_out_of_step_come_apart(self):
        runs = [self.run_of(80, top) for top in (100, 116, 132, 148)] + [self.run_of(114, top, "abcdefghijklmn") for top in (100, 116, 132, 148)]
        runs += [self.run_of(212, top, "wxyz") for top in (108, 124, 140, 156)]
        self.assertEqual(len(transcribe.split_columns(runs)), 2)

    def test_code_in_one_column_stays_whole(self):
        runs = [self.run_of(80, top) for top in (100, 116, 132)] + [self.run_of(120, top) for top in (100, 116, 132)]
        self.assertEqual(len(transcribe.split_columns(runs)), 1)

    def prose(self, left, top, text="some words here"):
        font = transcribe.Font(15, "Libertine", "#000000", False, False, False, False, False)
        return transcribe.Run(1, top, left, 200, 14, font, text)

    def test_a_two_column_page_reads_down_each_column(self):
        runs = [self.prose(50, top) for top in range(100, 400, 18)] + [self.prose(320, top) for top in range(100, 400, 18)]
        parts = transcribe.columns_of(runs, 600)
        self.assertEqual([len(part) for part in parts], [17, 17])
        self.assertTrue(all(run.left == 50 for run in parts[0]))

    def test_a_full_width_title_stays_above_its_columns(self):
        title = self.prose(50, 60, "a title running right across the page")
        title.width = 470
        runs = [title] + [self.prose(50, top) for top in range(100, 300, 18)] + [self.prose(320, top) for top in range(100, 300, 18)]
        parts = transcribe.columns_of(runs, 600)
        self.assertEqual(parts[0], [title])
        self.assertEqual(len(parts), 3)

    def test_code_side_by_side_does_not_make_two_columns(self):
        runs = [self.run_of(50, top) for top in range(100, 300, 18)] + [self.run_of(320, top) for top in range(100, 300, 18)]
        self.assertEqual(len(transcribe.columns_of(runs, 600)), 1)

    def test_a_citation_bracket_stays_outside_its_link(self):
        self.assertEqual(transcribe.tidy_links("[de Bruijn \\[1972](#cite-a)\\]"), "[de Bruijn \\[1972\\]](#cite-a)")

    def test_a_section_sign_joins_its_link(self):
        self.assertEqual(transcribe.tidy_links("(§[3.2](#s-3.2))"), "([§3.2](#s-3.2))")


if __name__ == "__main__":
    unittest.main()


class PrintedAxioms(unittest.TestCase):
    def test_reads_a_list_and_an_empty_report(self):
        output = "'a' depends on axioms: [closedWorld, propext]\n'b' does not depend on any axioms\n"
        self.assertEqual(paper.parse_axioms(output), {"a": ["closedWorld", "propext"], "b": []})

    def test_axioms_parser_reads_names_with_primes(self):
        output = "'Foo.bar'' does not depend on any axioms\n'baz''' depends on axioms: [propext]\n"
        self.assertEqual(paper.parse_axioms(output), {"Foo.bar'": [], "baz''": ["propext"]})

    def test_reads_a_list_wrapped_over_lines(self):
        output = "'a' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]"
        self.assertEqual(paper.parse_axioms(output), {"a": ["propext", "Classical.choice", "Quot.sound"]})

    def test_finds_each_check_with_its_docstring(self):
        text = "import CE\n\n/-- A value.\nby hand. -/\ndef v : Nat := 1\n\n/-- It is one. -/\ntheorem t : v = 1 := rfl\n\n#print axioms t\n"
        found = paper.check_declarations(text)
        self.assertEqual([(c["name"], c["keyword"], c["line"], c["end_line"]) for c in found],
                         [("v", "def", 3, 5), ("t", "theorem", 7, 8)])
        self.assertEqual(found[0]["doc"], "A value. by hand.")
        self.assertTrue(found[1]["code"].startswith("/-- It is one. -/\ntheorem t"))


class Fidelity(unittest.TestCase):
    written = {"isoR": {}, "closedWorld": {}}
    ids = {"proven"}

    def entry(self, **change):
        return {"verdict": "same", "text": "The Lean says what the paper says.", "because": ["proven"], "checks": [], **change}

    def problems(self, fidelity, checks=(), required=("isoR", "closedWorld")):
        return paper.fidelity_problems(fidelity, self.written, self.ids, set(checks), list(required))

    def test_a_full_comparison_passes(self):
        self.assertEqual(self.problems({"isoR": self.entry(), "closedWorld": self.entry(verdict="stronger", checks=["c"])}, ["c"]), [])

    def test_a_missing_comparison_is_named(self):
        errors = self.problems({"isoR": self.entry()})
        self.assertTrue(any("missing: closedWorld" in e for e in errors), errors)

    def test_a_verdict_outside_the_list_is_refused(self):
        errors = self.problems({"isoR": self.entry(verdict="close"), "closedWorld": self.entry()})
        self.assertTrue(any("verdict" in e for e in errors), errors)

    def test_an_unknown_check_is_refused(self):
        errors = self.problems({"isoR": self.entry(checks=["nowhere"]), "closedWorld": self.entry()})
        self.assertTrue(any("no check called nowhere" in e for e in errors), errors)

    def test_an_unknown_passage_or_name_is_refused(self):
        errors = self.problems({"isoR": self.entry(because=["gone"]), "closedWorld": self.entry(), "other": self.entry()})
        self.assertTrue(any("`because`" in e for e in errors) and any("called other" in e for e in errors), errors)

    def test_held_comparisons_skip_the_step_and_carry_none(self):
        held = {"fidelity_held": "Held until the authors have seen them."}
        self.assertEqual(paper.comparison_problems(held, self.written, self.ids, set(), ["isoR"]), [])
        both = {**held, "fidelity": {"isoR": self.entry()}}
        self.assertTrue(paper.comparison_problems(both, self.written, self.ids, set(), ["isoR"]))
        self.assertTrue(paper.comparison_problems({}, self.written, self.ids, set(), ["isoR"]))

    def test_a_changed_check_file_is_stale(self):
        import hashlib
        import tempfile
        with tempfile.TemporaryDirectory() as scratch:
            folder = Path(scratch)
            (folder / "checks").mkdir()
            path = folder / "checks" / "F.lean"
            path.write_text("theorem t : True := trivial\n")
            recorded = {"checks/F.lean": hashlib.sha256(path.read_bytes()).hexdigest()}
            self.assertEqual(paper.stale_checks(folder, recorded), [])
            path.write_text("theorem t : True := by trivial\n")
            self.assertEqual(paper.stale_checks(folder, recorded), ["checks/F.lean"])
            self.assertEqual(paper.stale_checks(folder, {}), ["checks/F.lean"])


class ShelfExample(unittest.TestCase):
    """The one linked sentence the front page shows beside its Lean lines."""

    lean = ["-- head", "theorem isoR {e : E}", "  : back (forth e) = e := by", "  induction e with",
            "  | CStar => rfl", "  | CLam f ih => simp", "                 funext x", "                 rfl", "", "def after := 1"]
    written = {"isoR": {"module": "CE", "line": 2, "end_line": 8, "keyword": "theorem"}}
    quote = "isoR’s CLam case, which requires function extensionality."
    config = {"lean": {"project": "lean"}, "reading": {"page_label": "191:{page}"}, "shelf": {"example": "isoR-clam"}}

    def passage(self, **extra):
        return {"id": "isoR-clam", "section": "3.3", "lean": ["isoR"], "quote": self.quote, "page": 7, **extra}

    def example(self, config=None, passage=None, paragraphs=None):
        return paper.shelf_example(config or self.config, [passage or self.passage(lines=[6, 8])], paragraphs or {},
                                   self.written, {"CE": "\n".join(self.lean) + "\n"}, {"isoR": "Contextual round trip"})

    def test_the_paragraph_splits_round_the_quote(self):
        source = ('<p>The interesting cases are: <code>isoL</code>’s case; and <code>isoR</code>’s <code>CLam</code> '
                  'case, which requires\n function extensionality.</p><p>Next.</p>')
        page = reading.parse(source)
        spots, errors = reading.locate(page, [{"id": "isoR-clam", "quote": self.quote}])
        self.assertEqual(errors, [])
        found = reading.paragraph(page, *spots["isoR-clam"], self.quote)
        self.assertEqual(found["before"] + self.quote + found["after"], found["text"])
        self.assertEqual(found["text"], "The interesting cases are: isoL’s case; and " + " ".join(self.quote.split()))
        built = self.example(paragraphs={"isoR-clam": found})
        self.assertEqual(built["quote"], self.quote)
        self.assertEqual(built["before"] + built["quote"] + built["after"], found["text"])

    def test_a_quote_across_two_paragraphs_has_no_paragraph(self):
        page = reading.parse("<p>one two</p><p>three four</p>")
        spots, _ = reading.locate(page, [{"id": "a", "quote": "two three"}])
        self.assertIsNone(reading.paragraph(page, *spots["a"], "two three"))
        built = self.example()
        self.assertEqual((built["before"], built["after"]), ("", ""))

    def test_the_code_is_the_authors_lines(self):
        built = self.example()
        self.assertEqual((built["first"], built["last"], built["decl_first"], built["decl_last"]), (6, 8, 2, 8))
        self.assertEqual(built["code"], [{"n": n, "text": self.lean[n - 1]} for n in range(4, 9)])
        self.assertEqual((built["name"], built["plain"], built["keyword"], built["file"], built["page_label"]),
                         ("isoR", "Contextual round trip", "theorem", "lean/CE.lean", "191:7"))

    def test_the_code_stays_inside_its_declaration(self):
        built = self.example(passage=self.passage(lines=[2, 3]))
        self.assertEqual([line["n"] for line in built["code"]], [2, 3])

    def test_a_passage_without_lines_shows_the_statement(self):
        built = self.example(passage=self.passage())
        self.assertEqual((built["first"], built["last"]), (2, 3))

    def test_an_unknown_passage_stops_the_build(self):
        config = {**self.config, "shelf": {"example": "nowhere"}}
        self.assertIn("nowhere", paper.shelf_problem(config, [self.passage()]))
        with self.assertRaises(paper.PaperError):
            self.example(config=config)

    def test_no_shelf_table_gives_no_example(self):
        config = {k: v for k, v in self.config.items() if k != "shelf"}
        self.assertIsNone(paper.shelf_problem(config, []))
        self.assertIsNone(self.example(config=config))
        self.assertEqual(self.examples(config, []), [])

    def other(self):
        return {"id": "isoR-stmt", "section": "3.2", "role": "states", "lean": ["isoR"], "quote": "isoR holds.", "page": 6}

    def examples(self, config, passages):
        return paper.shelf_examples(config, passages, {}, self.written, {"CE": "\n".join(self.lean) + "\n"},
                                    {"isoR": "Contextual round trip"})

    def test_a_list_builds_in_order(self):
        passages = [self.passage(lines=[6, 8], role="proves"), self.other()]
        config = {**self.config, "shelf": {"example": ["isoR-stmt", "isoR-clam"]}}
        self.assertIsNone(paper.shelf_problem(config, passages))
        built = self.examples(config, passages)
        self.assertEqual([(e["id"], e["role"], e["page_label"]) for e in built],
                         [("isoR-stmt", "states", "191:6"), ("isoR-clam", "proves", "191:7")])
        self.assertEqual(paper.shelf_example(config, passages, {}, self.written, {"CE": "\n".join(self.lean) + "\n"},
                                             {"isoR": "Contextual round trip"}), built[0])

    def test_a_string_still_works(self):
        built = self.examples(self.config, [self.passage(lines=[6, 8], role="proves")])
        self.assertEqual([(e["id"], e["role"]) for e in built], [("isoR-clam", "proves")])

    def test_a_duplicate_fails(self):
        config = {**self.config, "shelf": {"example": ["isoR-clam", "isoR-clam"]}}
        self.assertIn("twice", paper.shelf_problem(config, [self.passage()]))
        with self.assertRaises(paper.PaperError):
            self.examples(config, [self.passage()])

    def test_an_unknown_id_in_a_list_fails_naming_it(self):
        config = {**self.config, "shelf": {"example": ["isoR-clam", "nowhere"]}}
        self.assertIn("'nowhere'", paper.shelf_problem(config, [self.passage()]))
        with self.assertRaises(paper.PaperError) as caught:
            self.examples(config, [self.passage()])
        self.assertIn("'nowhere'", str(caught.exception))

    def test_a_passage_without_lean_in_a_list_fails_naming_it(self):
        bare = {**self.other(), "lean": []}
        config = {**self.config, "shelf": {"example": ["isoR-clam", "isoR-stmt"]}}
        self.assertIn("'isoR-stmt'", paper.shelf_problem(config, [self.passage(), bare]))


class RealShelfExamples(unittest.TestCase):
    """The contextual-embeddings front page: each example reads as its paragraph and its authors' lines."""

    slug = "contextual-embeddings"

    @classmethod
    def setUpClass(cls):
        cls.built = paper.edition(cls.slug)

    def test_the_three_examples_in_order(self):
        examples = self.built["shelf"]["examples"]
        self.assertEqual([e["id"] for e in examples], ["isoR-clam", "closed-world", "indexIsoL"])
        self.assertEqual(self.built["shelf"]["example"], examples[0])
        links = paper.load_links(paper.PAPERS / self.slug)
        roles = {p["id"]: p["role"] for p in links["passages"]}
        self.assertEqual([e["role"] for e in examples], [roles[e["id"]] for e in examples])

    def test_a_pdf_sourced_paper_has_no_set_quotes(self):
        passages = self.built["passages"]
        self.assertTrue(passages)
        self.assertFalse([p["id"] for p in passages if "quote_html" in p or p.get("source_quote")])

    def test_each_example_is_its_paragraph(self):
        page = reading.parse(self.built["reading_html"])
        for example in self.built["shelf"]["examples"]:
            with self.subTest(example["id"]):
                spots, errors = reading.locate(page, [{"id": example["id"], "quote": example["quote"]}])
                self.assertEqual(errors, [])
                found = reading.paragraph(page, *spots[example["id"]], example["quote"])
                self.assertIsNotNone(found)
                self.assertEqual(example["before"] + example["quote"] + example["after"], found["text"])

    def test_each_example_is_the_authors_lines(self):
        for example in self.built["shelf"]["examples"]:
            with self.subTest(example["id"]):
                lines = (paper.PAPERS / self.slug / example["file"]).read_text(encoding="utf-8").splitlines()
                self.assertTrue(example["code"])
                for line in example["code"]:
                    self.assertEqual(line["text"], lines[line["n"] - 1])
                self.assertEqual(example["code"][-1]["n"], min(example["last"], example["decl_last"]))


class ComparatorEvidence(unittest.TestCase):
    """Comparator's run files become data for the page only when they match its receipt."""

    challenge = ("import X\n\nnamespace PCP\n\ntheorem first (n : Nat) :\n    n = n := by\n  sorry\n\nend PCP\n\n"
                 "namespace PCP.Inner\n\ntheorem second : True := by\n  sorry\n\nend PCP.Inner\n")

    def setUp(self):
        import tempfile
        self.scratch = tempfile.TemporaryDirectory()
        self.addCleanup(self.scratch.cleanup)
        root = Path(self.scratch.name)
        self.saved = paper.ROOT, paper.PAPERS
        paper.ROOT, paper.PAPERS = root, root / "papers"
        self.addCleanup(lambda: setattr(paper, "ROOT", self.saved[0]) or setattr(paper, "PAPERS", self.saved[1]))
        self.folder = root / "papers" / "one"
        self.runs = self.folder / "comparator"
        (self.runs / "negative").mkdir(parents=True)
        names = ["PCP.first", "PCP.Inner.second"]
        files = {"Challenge.lean": self.challenge, "Solution.lean": "import Y\n",
                 "comparator.json": json.dumps({"theorem_names": names, "permitted_axioms": ["propext"]}),
                 "negative/Challenge.lean": self.challenge.replace("n = n", "n = n + 0"),
                 "negative/comparator.json": "{}"}
        for name, text in files.items():
            (self.runs / name).write_text(text, encoding="utf-8")
        self.receipt = {
            "run": "https://github.com/o/r/actions/runs/1", "date": "2026-11-16", "toolchain": "leanprover/lean4:v4.35.0",
            "sandbox": "bubblewrap 0.9.0", "mode": "standard; sandboxed; --paranoid was not completed",
            "permitted_axioms": ["propext"],
            "accepted": {"config": "comparator.json", "theorem_names": names, "exit": 0,
                         "output": ["Lean default kernel accepts the solution", "Your solution is okay!"]},
            "rejected_control": {"config": "negative/comparator.json", "change": "n + 0 in place of n", "exit": 1,
                                 "output": ["error: Challenge and solution theorem statement do not match: 'PCP.first'"]},
            "sha256": {name: hashlib.sha256((self.runs / name).read_bytes()).hexdigest()
                       for name in ("Challenge.lean", "Solution.lean", "comparator.json", "negative/Challenge.lean")},
            "limits": "Comparator does not compare the statements with the paper.",
        }
        self.write_receipt()
        self.config = {"comparator": {"evidence": "comparator"}}

    def write_receipt(self):
        (self.runs / "receipt.json").write_text(json.dumps(self.receipt), encoding="utf-8")

    def evidence(self, config=None):
        import os
        old = os.environ.get("PROOF_READER_COMMIT")
        os.environ["PROOF_READER_COMMIT"] = "a" * 40
        try:
            return paper.comparator_evidence(self.folder, config or self.config)
        finally:
            if old is None:
                del os.environ["PROOF_READER_COMMIT"]
            else:
                os.environ["PROOF_READER_COMMIT"] = old

    def test_reads_each_statement_under_its_full_name(self):
        found = paper.challenge_statements(self.challenge)
        self.assertEqual(found, {"PCP.first": [5, 6], "PCP.Inner.second": [13, 13]})

    def test_builds_the_statement_and_fixed_links(self):
        built = self.evidence()
        first = built["theorems"]["PCP.first"]
        self.assertEqual(first["statement"], "theorem first (n : Nat) :\n    n = n := by")
        self.assertTrue(first["url"].endswith(f"/blob/{'a' * 40}/papers/one/comparator/Challenge.lean#L5-L6"))
        self.assertTrue(built["links"]["receipt"].endswith("/papers/one/comparator/receipt.json"))
        self.assertTrue(built["links"]["control"].endswith("/papers/one/comparator/negative/Challenge.lean"))
        self.assertEqual((built["kernel"], built["paranoid"], built["control"]["theorem"]),
                         ("Lean default kernel", "not completed", "PCP.first"))

    def test_another_paper_shares_the_folder(self):
        other = paper.PAPERS / "two"
        other.mkdir()
        built = paper.comparator_evidence(other, {"comparator": {"evidence": "../one/comparator"}})
        self.assertEqual(built["folder"], "papers/one/comparator")

    def test_no_key_means_no_evidence(self):
        self.assertIsNone(paper.comparator_evidence(self.folder, {}))

    def test_a_file_that_does_not_match_its_hash_stops_the_build(self):
        (self.runs / "Challenge.lean").write_text(self.challenge.replace("n = n", "n = 0"), encoding="utf-8")
        with self.assertRaisesRegex(paper.PaperError, "Challenge.lean does not match the sha256"):
            self.evidence()

    def test_a_theorem_the_challenge_does_not_state_stops_the_build(self):
        names = ["PCP.first", "PCP.third"]
        (self.runs / "comparator.json").write_text(json.dumps({"theorem_names": names, "permitted_axioms": ["propext"]}))
        self.receipt["accepted"]["theorem_names"] = names
        self.receipt["sha256"]["comparator.json"] = hashlib.sha256((self.runs / "comparator.json").read_bytes()).hexdigest()
        self.write_receipt()
        with self.assertRaisesRegex(paper.PaperError, "states no theorem called PCP.third"):
            self.evidence()

    def test_a_run_that_did_not_pass_stops_the_build(self):
        self.receipt["accepted"]["exit"] = 1
        self.write_receipt()
        with self.assertRaisesRegex(paper.PaperError, "accepted run"):
            self.evidence()

    def test_a_folder_outside_papers_is_refused(self):
        with self.assertRaisesRegex(paper.PaperError, "folder under papers/"):
            self.evidence({"comparator": {"evidence": "../../.."}})


class EveryFolderChecks(unittest.TestCase):
    def test_every_folder_in_papers_passes_check(self) -> None:
        # The publishing workflow runs `paper.py check` on every folder in papers/, including
        # the Physlib API map, which has no paper.toml.
        import subprocess
        root = Path(__file__).resolve().parent.parent
        for folder in sorted((root / "papers").iterdir()):
            if folder.is_dir():
                run = subprocess.run([sys.executable, "tools/paper.py", "check", folder.name], cwd=root,
                                     capture_output=True, text=True)
                self.assertEqual(run.returncode, 0, f"{folder.name}: {run.stderr[-800:]}")
