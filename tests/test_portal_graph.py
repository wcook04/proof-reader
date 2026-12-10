"""The labelled Figure 11 (portal.json): its data must agree with a recomputation from graph.json."""

import json
import random
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import paper  # noqa: E402
import portal_graph  # noqa: E402

SLUG = "adriazola-arithmetic-criterion"
FOLDER = ROOT / "papers" / SLUG


class PortalGraph(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.edition = paper.edition(SLUG)
        cls.edition.pop("reading_html", None)
        with tempfile.TemporaryDirectory() as out:
            portal_graph.build(FOLDER, cls.edition, Path(out))
            cls.portal = json.loads((Path(out) / "portal.json").read_text(encoding="utf-8"))
        cls.graph = json.loads((FOLDER / "portal" / "graph.json").read_text(encoding="utf-8"))
        cls.links = json.loads((FOLDER / "links.json").read_text(encoding="utf-8"))
        nodes = cls.portal["nodes"]
        cls.rows = nodes["rows"]
        cls.index = {row["name"]: k for k, row in enumerate(cls.rows)}
        # Uses among the drawn nodes, recomputed from graph.json.
        g = cls.graph
        n_proj = len(g["nodes"])
        names = [r[0] for r in g["nodes"]] + [r[0] for r in g["gems"]]
        kept = {}
        for old, name in enumerate(names):
            if name in cls.index and old not in kept:
                key = "gem" if old >= n_proj else "decl"
                row = cls.rows[cls.index[name]]
                if (key == "gem") == ("mathlib_module" in row):
                    kept[old] = cls.index[name]
        cls.succ = {k: set() for k in range(len(cls.rows))}
        for s, t in g["edges"]:
            if s in kept and t in kept:
                cls.succ[kept[s]].add(kept[t])
        results = [cls.index[n] for n in cls.edition["lean"]["provenance"]["author_audit"]["declarations"]]
        cls.succ[cls.portal["root"]] = set(results)

    def reachable(self, start, blocked=None):
        seen, stack = {start}, [start]
        while stack:
            for nxt in self.succ[stack.pop()]:
                if nxt != blocked and nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        return seen

    def test_root_and_portal_exist(self):
        root, portal = self.portal["root"], self.portal["portal"]
        self.assertEqual(root, 0)
        self.assertEqual(self.portal["nodes"]["parent"][root], -1)
        self.assertEqual(self.portal["nodes"]["cls"][root], portal_graph.ROOT)
        self.assertIn("JustRH.arithmetic_rh", self.index)
        # Hypothesis 6.1 is the open numbered item; links.json ties its passage to OneShiftArithmetic.
        item = self.links["numbered_index"]["theorem.6.1"]
        passage = next(p for p in self.links["passages"] if p["id"] == item["lean_link"]["passage"])
        self.assertEqual(passage["lean"], ["JustRH.OneShiftArithmetic"])
        self.assertEqual(self.rows[portal]["name"], "JustRH.OneShiftArithmetic")
        self.assertEqual(self.rows[portal]["result"], "Hypothesis 6.1")

    def test_every_audited_result_is_a_labelled_node(self):
        audited = self.edition["lean"]["provenance"]["author_audit"]["declarations"]
        self.assertEqual(len(audited), 15)
        labelled = {self.rows[l["node"]]["name"] for l in self.portal["labels"] if l["kind"] == "result"}
        for name in audited + ["JustRH.OneShiftArithmetic"]:
            self.assertIn(name, self.index)
            self.assertIn(name, labelled)
            self.assertRegex(self.rows[self.index[name]]["result"], r"^(Lemma|Theorem|Proposition|Corollary|Hypothesis) \d+\.\d+( \(.+\))?$")
        self.assertEqual(self.rows[self.index["JustRH.arithmetic_rh"]]["result"], "Theorem 6.2")
        self.assertEqual(self.rows[self.index["JustRH.field_window"]]["result"], "Proposition 4.2")

    def test_dominator_parents_lie_on_every_root_path(self):
        parent = self.portal["nodes"]["parent"]
        root = self.portal["root"]
        everything = self.reachable(root)
        self.assertEqual(len(everything), len(self.rows))
        rng = random.Random(11)
        sample = rng.sample(range(1, len(self.rows)), 150)
        for v in sample:
            p = parent[v]
            if p == root:
                continue
            # Removing the parent cuts every path from the root to v.
            self.assertNotIn(v, self.reachable(root, blocked=p), self.rows[v]["name"])
        # Random walks from the root to sampled nodes pass through every tree ancestor.
        for v in sample[:40]:
            ancestors, a = set(), parent[v]
            while a != -1:
                ancestors.add(a)
                a = parent[a]
            path, node, seen = [root], root, {root}
            back = {v}
            stack = [v]
            preds = {}
            for s, ts in self.succ.items():
                for t in ts:
                    preds.setdefault(t, []).append(s)
            while stack:  # the nodes that can still reach v
                for q in preds.get(stack.pop(), []):
                    if q not in back:
                        back.add(q)
                        stack.append(q)
            while node != v:
                options = sorted(t for t in self.succ[node] if t in back and t not in seen)
                self.assertTrue(options)
                node = rng.choice(options)
                seen.add(node)
                path.append(node)
            self.assertLessEqual(ancestors, set(path), self.rows[v]["name"])

    def test_colour_classes_match_module_provenance(self):
        modules = self.portal["modules"]
        source = {m["name"]: m["class"] for m in self.graph["modules"]}
        for k, row in enumerate(self.rows):
            cls = self.portal["nodes"]["cls"][k]
            if k == self.portal["root"]:
                continue
            if cls == portal_graph.GEM:
                self.assertNotIn("module", row)
                self.assertTrue(self.portal["mathlib_modules"][row["mathlib_module"]].startswith("Mathlib."))
                self.assertIn(row["kind"], {"theorem", "lemma"})
                continue
            module = modules[row["module"]]
            self.assertEqual(module["class"], source[module["name"]])
            expected = portal_graph.AUTHOR if module["class"] == "author" else portal_graph.ARCHIVE
            self.assertEqual(cls, expected, row["name"])
            self.assertEqual(module["name"].startswith("JustRHLean.Upstream."), cls == portal_graph.ARCHIVE)

    def test_counts_match_a_recomputation(self):
        nodes = self.portal["nodes"]
        counts = self.portal["counts"]
        cls = nodes["cls"]
        self.assertEqual(counts["author"], cls.count(portal_graph.AUTHOR))
        self.assertEqual(counts["archive"], cls.count(portal_graph.ARCHIVE))
        self.assertEqual(counts["gems"], cls.count(portal_graph.GEM))
        uses = sum(len(ts) for k, ts in self.succ.items() if k != self.portal["root"])
        self.assertEqual(counts["uses"], uses)
        self.assertEqual(counts["tree_uses"] + counts["bundled_uses"], uses)
        self.assertEqual(len(self.portal["uses"]), 2 * counts["bundled_uses"])
        cites = [0] * len(self.rows)
        for k, ts in self.succ.items():
            if k != self.portal["root"]:
                for t in ts:
                    cites[t] += 1
        self.assertEqual(nodes["cites"], cites)
        size = [1] * len(self.rows)
        for k in sorted(range(len(self.rows)), key=lambda k: -nodes["depth"][k]):
            if nodes["parent"][k] >= 0:
                size[nodes["parent"][k]] += size[k]
        self.assertEqual(nodes["size"], size)
        self.assertEqual(counts["graph_declarations"], len(self.graph["nodes"]))
        self.assertEqual(counts["graph_gems"], len(self.graph["gems"]))

    def test_provenance_stays_source_read(self):
        prov = self.portal["provenance"]
        self.assertEqual(prov["kind"], "source-read")
        self.assertEqual(prov["edition_lean_kind"], "source-read")
        self.assertNotIn("kernel", json.dumps(prov).lower())
        manifest = json.loads((FOLDER / "lean" / "lake-manifest.json").read_text())
        mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
        self.assertEqual(prov["mathlib"]["revision"], mathlib["rev"])
        self.assertEqual(prov["lean_revision"], "a2961ca27047a5af607afc42a85296b28f3496ce")

    def test_branch_labels_name_drawn_nodes(self):
        curated = json.loads((FOLDER / "portal" / "labels.json").read_text(encoding="utf-8"))
        drawn = {l["text"] for l in self.portal["labels"] if l["kind"] == "branch"}
        for entry in curated["branches"]:
            self.assertIn(entry["head"], self.index)
            self.assertTrue(entry["from"])
        self.assertLessEqual(drawn, {e["text"] for e in curated["branches"]})

    def test_project_counts_are_the_papers(self):
        # Section "Formal verification": 517 declarations in the author's modules, 1550 rebuilt
        # from the archive. Any count that differs from the paper's is stated in the caption.
        counts, caption = self.portal["counts"], self.portal["caption"]
        paper = json.loads((FOLDER / "portal" / "labels.json").read_text(encoding="utf-8"))["paper_counts"]
        self.assertEqual((counts["author"], counts["archive"]), (517, 1550))
        for key in ("author", "archive", "gems"):
            if counts[key] != paper[key]:
                self.assertIn(f"The paper counts {paper[key]}", caption)
                self.assertIn(f"finds {counts[key]}", caption)
        self.assertIn("added root", caption)
        self.assertIn(f"{counts['root_results']} numbered results", caption)
        self.assertNotIn("kernel", caption.lower())

    def test_printed_labels_are_unique_and_plain(self):
        results = [l["text"] for l in self.portal["labels"] if l["kind"] == "result"]
        self.assertEqual(len(results), len(set(results)))
        for l in self.portal["labels"]:
            if l["kind"] in ("result", "branch", "module", "decl"):
                self.assertIsNone(portal_graph.RAW_TEXT.search(l["text"]), l["text"])
            if l["kind"] == "result":
                self.assertFalse(l["sub"].startswith(l["text"].split(" (")[0]), l["sub"])
        for m in self.portal["modules"]:
            if m["title"]:
                self.assertIsNone(portal_graph.RAW_TEXT.search(m["title"]), m["title"])


if __name__ == "__main__":
    unittest.main()
