"""The whole-proof cloud (cloud.json): its points, regions and chains must agree with portal.json
and with a recomputation of the uses from graph.json."""

import gzip
import json
import math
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

    # ---- the derived hierarchy

    def members(self) -> list[list[int]]:
        out = [[] for _ in self.regions]
        for k, g in enumerate(self.nodes["group"]):
            r = g
            while r >= 0:
                out[r].append(k)
                r = self.regions[r]["parent"]
        return out

    def test_every_declaration_is_in_exactly_one_leaf(self):
        regions = self.regions
        leaves = {i for i, r in enumerate(regions) if not r["children"]}
        self.assertEqual(len(self.nodes["group"]), self.n)
        for k, g in enumerate(self.nodes["group"]):
            self.assertIn(g, leaves, self.nodes["name"][k])
        held = [0] * len(regions)
        for g in self.nodes["group"]:
            held[g] += 1
        for i in leaves:
            self.assertGreater(held[i], 0, regions[i]["label"])
        # n and counts of every region are the sums over the leaves inside it.
        for i, r in enumerate(regions):
            if r["children"]:
                self.assertEqual(r["n"], sum(regions[c]["n"] for c in r["children"]), r["label"])
                self.assertEqual(r["counts"], [sum(regions[c]["counts"][j] for c in r["children"]) for j in range(3)], r["label"])
            else:
                self.assertEqual(r["n"], held[i], r["label"])

    def test_children_depth_and_parent_agree(self):
        regions = self.regions
        for i, r in enumerate(regions):
            self.assertEqual(r["depth"], 0 if i == 0 else regions[r["parent"]]["depth"] + 1, r["label"])
            for c in r["children"]:
                self.assertEqual(regions[c]["parent"], i)
            self.assertEqual(sorted(r["children"]), sorted(j for j, s in enumerate(regions) if s["parent"] == i))
            if "head" in r:
                self.assertEqual(r["kind"], "result")
                self.assertIn(str(r["head"]), self.nodes["result"])
            if r["kind"] == "part":
                self.assertIn(r["how"], ("class", "module", "namespace", "uses", "order"), r["label"])

    def test_fanout_and_leaf_size_bounds(self):
        for r in self.regions:
            self.assertLessEqual(len(r["children"]), cloud_map.FAN_MAX, r["label"])
            self.assertNotEqual(len(r["children"]), 1, f"{r['label']}: a chain of one child is merged")
            if not r["children"]:
                self.assertLessEqual(r["n"], cloud_map.LEAF_MAX, r["label"])
        self.assertGreaterEqual(max(r["depth"] for r in self.regions), 5, "the derived levels exist")

    def test_names_are_plain_and_distinct(self):
        numbered = re.compile(r"(?i)^(cluster|group|part|community|region)\s*\d+$|\b(cluster|community)\s*\d")
        for i, r in enumerate(self.regions):
            label = r["label"]
            self.assertTrue(label.strip(), f"region {i} has no name")
            self.assertFalse(numbered.search(label), label)
            self.assertFalse(RAW.search(label), label)
            self.assertFalse(label[0].isascii() and label[0].islower(), label)  # ζ may open a title
            siblings = [self.regions[c]["label"] for c in r["children"]]
            self.assertEqual(len(siblings), len(set(siblings)), f"{label}: {siblings}")
            for c in r["children"]:  # derived parts; the named levels keep the edition's names
                if self.regions[c]["kind"] == "part":
                    self.assertNotEqual(self.regions[c]["label"], label, "a part is not named as its parent")

    def test_children_lie_inside_their_parent(self):
        for r in self.regions:
            x0, y0, x1, y1 = r["box"]
            for c in r["children"]:
                cx0, cy0, cx1, cy1 = self.regions[c]["box"]
                self.assertTrue(x0 <= cx0 and y0 <= cy0 and cx1 <= x1 and cy1 <= y1, self.regions[c]["label"])

    def test_sibling_hulls_do_not_overlap(self):
        # Two convex hulls are apart when some axis separates their points; the layout keeps
        # siblings apart along one of its 16 directions, and hull edge normals cover the rest.
        members = self.members()
        x, y = self.nodes["x"], self.nodes["y"]
        axes = [(math.cos(math.pi * i / 16), math.sin(math.pi * i / 16)) for i in range(16)]

        def hull(ks):
            pts = sorted({(x[k], y[k]) for k in ks})
            if len(pts) < 3:
                return pts
            cross = lambda o, a, b: (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
            lo, up = [], []
            for p in pts:
                while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0:
                    lo.pop()
                lo.append(p)
            for p in reversed(pts):
                while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0:
                    up.pop()
                up.append(p)
            return lo[:-1] + up[:-1]

        hulls = [hull(m) for m in members]

        def apart(a, b) -> bool:
            normals = list(axes)
            for h in (a, b):
                for i in range(len(h)):
                    (px, py), (qx, qy) = h[i], h[(i + 1) % len(h)]
                    if (px, py) != (qx, qy):
                        normals.append((py - qy, qx - px))
            for ux, uy in normals:
                sa = [px * ux + py * uy for px, py in a]
                sb = [px * ux + py * uy for px, py in b]
                if max(sa) < min(sb) or max(sb) < min(sa):
                    return True
            return False

        checked = 0
        for r in self.regions:
            kids = r["children"]
            for i in range(len(kids)):
                for j in range(i + 1, len(kids)):
                    a, b = kids[i], kids[j]
                    self.assertTrue(apart(hulls[a], hulls[b]),
                                    f"{self.regions[a]['label']} and {self.regions[b]['label']} in {r['label']}")
                    checked += 1
        self.assertGreater(checked, 500)

    def test_two_builds_are_identical(self):
        with tempfile.TemporaryDirectory() as out:
            portal = portal_graph.build(FOLDER, self.edition, Path(out))
            cloud_map.build(FOLDER, self.edition, portal, Path(out))
            self.assertEqual((Path(out) / "cloud.json").read_bytes(), self.raw)


if __name__ == "__main__":
    unittest.main()
