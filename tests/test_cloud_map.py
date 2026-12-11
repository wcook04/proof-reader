"""The whole-proof cloud (cloud.json): its points, regions and chains must agree with portal.json
and with a recomputation of the uses from graph.json."""

import gzip
import json
import random
import re
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import cloud_map  # noqa: E402
import paper  # noqa: E402
import portal_graph  # noqa: E402

SLUG = "adriazola-arithmetic-criterion"
FOLDER = ROOT / "papers" / SLUG
RAW = re.compile(r"[_\\$`{}^]")


class CloudMap(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.edition = paper.edition(SLUG)
        cls.edition.pop("reading_html", None)
        with tempfile.TemporaryDirectory() as out:
            cls.portal = portal_graph.build(FOLDER, cls.edition, Path(out))
            cloud_map.build(FOLDER, cls.edition, cls.portal, Path(out))
            cls.raw = (Path(out) / "cloud.json").read_bytes()
        cls.cloud = json.loads(cls.raw)
        cls.nodes = cls.cloud["nodes"]
        cls.n = len(cls.nodes["name"])
        cls.rows = cls.portal["nodes"]["rows"]
        cls.uses = [set() for _ in range(cls.n)]
        edges = cls.cloud["edges"]
        for i in range(0, len(edges), 2):
            cls.uses[edges[i]].add(edges[i + 1])
        cls.regions = cls.cloud["regions"]

    def test_points_match_the_portal(self):
        self.assertEqual(self.n, len(self.rows) - 1)  # the portal's added root is not drawn
        self.assertEqual(self.nodes["name"], [row["name"] for row in self.rows[1:]])
        counts = self.portal["counts"]
        cls = self.nodes["cls"]
        self.assertEqual(cls.count(0), counts["author"])
        self.assertEqual(cls.count(1), counts["archive"])
        self.assertEqual(cls.count(2), counts["gems"])
        self.assertEqual((counts["author"], counts["archive"]), (517, 1550))  # page 28 of the paper
        self.assertEqual(len(self.cloud["edges"]) // 2, counts["uses"])
        for key in ("x", "y", "group", "tone", "cites", "toward", "reach", "module", "kind"):
            self.assertEqual(len(self.nodes[key]), self.n, key)

    def test_uses_agree_with_graph_json(self):
        # Recompute every use among the drawn declarations straight from graph.json, by name and kind.
        graph = json.loads((FOLDER / "portal" / "graph.json").read_text(encoding="utf-8"))
        n_proj = len(graph["nodes"])
        names = [r[0] for r in graph["nodes"]] + [r[0] for r in graph["gems"]]
        index = {}
        for k, name in enumerate(self.nodes["name"]):
            index.setdefault((name, self.nodes["cls"][k] == 2), k)
        kept = {old: index[(name, old >= n_proj)] for old, name in enumerate(names) if (name, old >= n_proj) in index}
        expected = set()
        for s, t in graph["edges"]:
            if s in kept and t in kept:
                expected.add((kept[s], kept[t]))
        drawn = {(s, t) for s in range(self.n) for t in self.uses[s]}
        self.assertEqual(drawn, expected)

    def test_numbered_results_and_the_open_premise(self):
        portal_results = {row["name"]: row["result"] for row in self.rows if "result" in row}
        cloud_results = {self.nodes["name"][int(k)]: v["label"] for k, v in self.nodes["result"].items()}
        self.assertEqual(cloud_results, portal_results)
        numbered, _ = portal_graph.numbered_results(self.edition)
        for name in numbered:
            self.assertIn(name, cloud_results, name)
        self.assertEqual(self.nodes["result"][str(self.cloud["main"])]["label"], "Theorem 6.2")
        self.assertEqual(self.nodes["result"][str(self.cloud["open"])]["label"], "Hypothesis 6.1")
        self.assertEqual(self.nodes["name"][self.cloud["open"]], "JustRH.OneShiftArithmetic")
        # Theorem 6.2 takes the open premise as a hypothesis: it uses it directly.
        self.assertIn(self.cloud["open"], self.uses[self.cloud["main"]])

    def test_regions_form_one_tree_and_hold_their_points(self):
        regions = self.regions
        self.assertEqual(regions[0]["kind"], "whole")
        self.assertEqual(regions[0]["parent"], -1)
        members = [[] for _ in regions]
        for k, g in enumerate(self.nodes["group"]):
            r = g
            seen = set()
            while r >= 0:
                self.assertNotIn(r, seen)
                seen.add(r)
                members[r].append(k)
                r = regions[r]["parent"]
            self.assertIn(0, seen)
        for i, r in enumerate(regions):
            self.assertEqual(r["n"], len(members[i]), r["label"])
            counts = [sum(1 for k in members[i] if self.nodes["cls"][k] == c) for c in range(3)]
            self.assertEqual(r["counts"], counts, r["label"])
            x0, y0, x1, y1 = r["box"]
            for k in members[i]:
                self.assertTrue(x0 <= self.nodes["x"][k] <= x1 and y0 <= self.nodes["y"][k] <= y1, r["label"])
            if i:
                self.assertLess(r["parent"], i, "parents come before their parts")
            self.assertTrue(r["label"] and not RAW.search(r["label"]), r["label"])
        self.assertEqual(regions[0]["n"], self.n)
        # Families are the edition's colour families, plus the declarations several results share.
        families = {r["label"] for r in regions if r["parent"] == 0}
        expected = {f["name"] for f in self.edition["topics"]["families"]} | {"Shared by several results"}
        self.assertEqual(families, expected)

    def test_colour_follows_the_one_result_that_reaches_a_point(self):
        # A point coloured by a topic is reached from the numbered results only through one result
        # (its dominator-tree branch); a grey one through several.
        parent = self.portal["nodes"]["parent"]
        top = [0] * len(parent)
        for k in range(1, len(parent)):
            top[k] = k if parent[k] == 0 else top[parent[k]]
        for k in range(self.n):
            branch = top[k + 1]
            is_result = "result" in self.rows[branch]
            self.assertEqual(self.nodes["tone"][k] >= 0, is_result, self.nodes["name"][k])

    def test_chains_to_theorem_6_2(self):
        main = self.cloud["main"]
        reach_main = {main}
        frontier = [main]
        while frontier:
            nxt = []
            for u in frontier:
                for v in self.uses[u]:
                    if v not in reach_main:
                        reach_main.add(v)
                        nxt.append(v)
            frontier = nxt
        results = {int(k) for k in self.nodes["result"]}
        rng = random.Random(7)
        sample = rng.sample(range(self.n), 400) + [self.cloud["open"]]
        for k in sample:
            path, at = [k], k
            while self.nodes["toward"][at] >= 0:
                nxt = self.nodes["toward"][at]
                self.assertIn(at, self.uses[nxt], "each step is a use")
                path.append(nxt)
                at = nxt
                self.assertLess(len(path), 60)
            if k in reach_main:
                self.assertEqual(at, main, self.nodes["name"][k])
                self.assertEqual(self.nodes["reach"][k], main)
            else:
                self.assertIn(at, results)
                self.assertEqual(self.nodes["reach"][k], at)
        self.assertEqual(sum(1 for r in self.nodes["reach"] if r == main), len(reach_main))
        # The paper's chain: Theorem 6.2 uses Lemma 2.7.
        sparse = self.nodes["name"].index("JustRH.sparse_sampling")
        self.assertIn(sparse, reach_main)

    def test_size(self):
        self.assertLess(len(gzip.compress(self.raw)), 2_000_000)


if __name__ == "__main__":
    unittest.main()
