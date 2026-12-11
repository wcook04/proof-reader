"""Lay out a paper's whole Lean dependency graph as a cloud a reader can go into, level after level.

Reads the same source-read uses as the labelled Figure 11 (`papers/<slug>/portal/graph.json`,
joined and reduced to the declarations reached from the paper's numbered results by
`portal_graph.py`) and writes `cloud.json` for `web/src/cloud/`.

Every declaration is a point. Points are grouped as regions, nested. The top levels come from the
edition and the Lean source:

  family of topics (the edition's colour families)
    topic (the edition's topics)
      numbered result: the result's declaration and every declaration whose uses from the
        numbered results all pass through it (its subtree of the dominator tree)
        group: an author's module, a named branch of the archive (portal/labels.json), an
          archive folder, or a top-level Mathlib folder

Declarations reached through more than one numbered result form one more region, "shared",
grouped by class and then by where they were written.

Below that the tree is derived, the same way for any edition: a region with more than FAN_MAX
regions directly inside is grouped into intermediate regions, and a leaf with more than LEAF_MAX
declarations is split, until every leaf is small enough to read point by point. Each split uses,
in order, the first of these that partitions the region: where the declarations were written (Lean
module path, then namespace); communities of the uses restricted to the region (greedy modularity
with a size cap, deterministic); the order of the dominator tree. A chain of nested regions with
one child each is merged.

The layout is computed here, once, from the leaves up: a leaf is a disc whose area follows its
declarations; a region's parts are packed by translation as convex shapes (16-direction k-DOPs),
with a gap that is wider the nearer the region is to the whole, siblings that use each other more
lying closer. So at every level the parts of a region are separate convex blobs inside their
parent's blob. A short force pass then spreads each leaf's declarations inside its disc with their
uses pulled together. Standard library only, so `paper.py build` can run it. The browser only
draws.

For "why is this needed", each declaration also records the next declaration on a shortest chain
of uses from the main result (`toward`), so the browser can walk the chain without a search.

cloud.json `regions`, one row per region, a region before the regions inside it; row 0 is the whole:
  id        12 hex digits fixed by the kind and the names of the declarations inside; cloud/names.json
            ({"names": {id: {"label", "sub"}}}) renames a region by it, except the edition's own names
  kind      whole | family | topic | result | shared | class   (named by the edition)
            module | branch | folder | mathlib                 (where the declarations were written)
            part                                               (derived; `how` says from what)
  label     short plain name, never empty; `sub` an optional second line
  parent    row of the enclosing region; -1 for the whole
  depth     0 for the whole; parent's depth + 1
  children  rows of the regions directly inside, in drawing order; [] for a leaf
  how       parts only: "class" | "module" | "namespace" (where written), "uses" (communities of
            the uses), "order" (runs of the dominator tree)
  box       [x0, y0, x1, y1] around its declarations; `at` [x, y] where its label sits
  n, counts declarations inside, in total and per class [author, archive, Mathlib]; always the
            sum over the leaves inside
  quiet     too small to carry a label of its own
  head      results only: node index of the result's declaration
  tone      topic colour index, where one applies; `results` on families and topics
`nodes.group[k]` is the leaf holding declaration k: every declaration is in exactly one leaf and
every leaf holds at least one declaration.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
from pathlib import Path

import portal_graph as pg

AUTHOR, ARCHIVE, GEM = pg.AUTHOR, pg.ARCHIVE, pg.GEM
GOLDEN = math.pi * (3 - math.sqrt(5))
# Area a mark takes in the layout, in units of the spacing between neighbouring declarations.
AREA = {AUTHOR: 1.15, ARCHIVE: 0.85, GEM: 0.68}
RESULT_AREA = 4.8
SPACING = {AUTHOR: 1.05, ARCHIVE: 0.9, GEM: 0.8}
QUIET = 5  # a group with fewer declarations draws no label of its own
LEAF_SCALE = 0.5  # a leaf's radius per square root of its declarations' area
FAN_MAX = 9  # most regions directly inside a region
FAN_AIM = 6  # regions per intermediate group when a region is too flat
LEAF_MAX = 36  # most declarations in a leaf
LEAF_AIM = 24  # declarations per part when a leaf is split
DOMINANT = 0.8  # a split whose largest part holds more than this share is refined or refused
LEAF_KINDS = ("module", "branch", "folder", "mathlib", "part")
KIND_WORDS = {"module": "module", "branch": "branch", "folder": "folder", "mathlib": "Mathlib", "part": "part",
              "result": "result", "topic": "topic", "class": "class"}
# Directions of the convex shapes the packing works with: 16 axes, a 32-sided outline.
AXES = [(math.cos(math.pi * i / 16), math.sin(math.pi * i / 16)) for i in range(16)]
RAW = re.compile(r"[_\\$`{}^«»]")


# ---------------------------------------------------------------- graph

def full_uses(folder: Path, edition: dict, portal: dict) -> tuple[list[list[int]], list[int]]:
    """Every use among the drawn declarations, in portal row numbering, and the seed rows.

    portal.json keeps only the uses that are not dominator-tree branches; the cloud needs them
    all, so the reduction of portal_graph.build is repeated here and checked row by row.
    """
    graph = json.loads((folder / "portal" / "graph.json").read_text(encoding="utf-8"))
    nodes, gems = graph["nodes"], graph["gems"]
    n_proj = len(nodes)
    root = n_proj + len(gems)
    succ: list[list[int]] = [[] for _ in range(root + 1)]
    for s, t in graph["edges"]:
        succ[s].append(t)
    names = [row[0] for row in nodes] + [row[0] for row in gems] + ["(numbered results)"]
    by_name: dict[str, int] = {}
    for i, name in enumerate(names[:n_proj]):
        by_name.setdefault(name, i)
    results, _ = pg.numbered_results(edition)
    seeds = sorted(by_name[name] for name, r in results.items() if r["kind"] != "hypothesis")
    succ[root] = seeds
    _, order = pg.dominators(succ, root)
    rows = portal["nodes"]["rows"]
    if [names[old] for old in order] != [row["name"] for row in rows]:
        raise SystemExit("cloud: the reduction of graph.json no longer matches portal.json")
    new = {old: k for k, old in enumerate(order)}
    uses = [sorted({new[t] for t in succ[old]}) if old != root else [] for old in order]
    return uses, [new[s] for s in seeds]


def toward_main(uses: list[list[int]], main: int, seeds: list[int]) -> tuple[list[int], list[int]]:
    """For each row, the user one step nearer the main result on a shortest chain of uses.

    Rows the main result does not reach point toward the nearest other numbered result instead;
    `reach` says which seed each chain starts from.
    """
    n = len(uses)
    toward, reach = [-1] * n, [-1] * n
    frontier = [main]
    reach[main] = main
    starts = [main] + [s for s in seeds if s != main]
    for start in starts:
        if reach[start] == -1:
            reach[start] = start
            frontier = [start]
        elif start != main:
            continue
        while frontier:
            nxt = []
            for u in frontier:
                for v in uses[u]:
                    if reach[v] == -1:
                        reach[v] = reach[start] if start != main else main
                        toward[v] = u
                        nxt.append(v)
            frontier = nxt
    return toward, reach


# ---------------------------------------------------------------- regions

# Names the edition gives (families, topics, numbered results) and the map's own key names (shared, classes) are never renamed by cloud/names.json.
KEEP_NAMES = ("whole", "family", "topic", "result", "shared", "class")

class Region:
    __slots__ = ("key", "kind", "label", "sub", "parent", "children", "members", "tone", "r", "x", "y",
                 "order", "how", "shape", "seed")

    def __init__(self, key, kind, label, sub, parent, tone, order=0):
        self.key, self.kind, self.label, self.sub = key, kind, label, sub
        self.parent, self.children, self.members = parent, [], []
        self.tone, self.r, self.x, self.y, self.order = tone, 0.0, 0.0, 0.0, order
        self.how, self.shape, self.seed = None, None, None


def module_label(module: dict, words: dict) -> str:
    return module.get("title") or words.get("modules", {}).get(module["name"]) or module["name"].rsplit(".", 1)[-1]


def all_members(r: Region) -> list[int]:
    out = list(r.members)
    for c in r.children:
        out += all_members(c)
    return out


def plain_words(ident: str, capital: bool = True) -> str:
    """A Lean identifier in words: `GL3MeanSquares` -> "GL3 mean squares", `sum_transCount` ->
    "sum trans count"."""
    s = RAW.sub(" ", ident)
    s = re.sub(r"(?<=[a-z0-9])(?=[A-Z])", " ", s)
    s = re.sub(r"(?<=[A-Z])(?=[A-Z][a-z])", " ", s)
    out = []
    for i, w in enumerate(s.split()):
        if (i or not capital) and len(w) > 1 and w[0].isupper() and w[1:].islower():
            w = w.lower()
        out.append(w)
    if capital and out and out[0][:1].islower():
        out[0] = out[0][0].upper() + out[0][1:]
    return " ".join(out) or ident


# ---------------------------------------------------------------- deriving the tree below the named levels

class Derive:
    """Splits too-large leaves and groups too-flat regions, recursively, and names what it makes."""

    def __init__(self, rows, cls, uses, users, modules, mathlib_modules, words, branch_text, common_words, regions):
        self.rows, self.cls, self.uses, self.users = rows, cls, uses, users
        self.words, self.branch_text, self.common_words = words, branch_text, common_words
        self.regions = regions
        self.module_by_name = {m["name"]: m for m in modules}
        project = [m["name"].split(".") for m in modules]
        root = project[0] if project else []
        for p in project[1:]:
            i = 0
            while i < min(len(root), len(p)) and root[i] == p[i]:
                i += 1
            root = root[:i]
        self.root = ".".join(root) + "." if root else ""
        n = len(rows)
        self.addr: list[list[tuple]] = [[] for _ in range(n)]
        for k in range(1, n):
            c = cls[k]
            if c == GEM:
                mod = mathlib_modules[rows[k]["mathlib_module"]].split(".")
            else:
                mod = modules[rows[k]["module"]]["name"].split(".")
            ns = rows[k]["name"].split(".")[:-1]
            self.addr[k] = ([("c", c)] + [("m", ".".join(mod[:i + 1])) for i in range(len(mod))]
                            + [("n", ".".join(ns[:i + 1])) for i in range(len(ns))])
        # A file name used across a twentieth of all folders ("Basic", "Defs") says little alone:
        # such a name is read together with its folder's.
        folders_of: dict[str, set[str]] = {}
        for a in self.addr[1:]:
            for kind, path in a:
                if kind == "m" and "." in path:
                    head, last = path.rsplit(".", 1)
                    folders_of.setdefault(last, set()).add(head)
        folders = len({h for heads in folders_of.values() for h in heads})
        self.generic = {last for last, heads in folders_of.items() if len(heads) >= max(10, folders / 20)}

    # ---- names

    def component_name(self, comp: tuple) -> tuple[str, str | None, str]:
        kind, path = comp
        if kind == "c":
            return self.words["classes"][["author", "archive", "gem"][path]], None, "class"
        last = path.rsplit(".", 1)[-1]
        if kind == "n":
            return plain_words(last), "Namespace " + path, "namespace"
        module = self.module_by_name.get(path)
        if module is not None and module.get("class") == "author":
            label = module_label(module, self.words)
        elif last in self.words.get("archive_folders", {}):
            label = self.words["archive_folders"][last]
        elif path.count(".") == 1 and path.startswith("Mathlib."):
            label = self.words.get("mathlib_areas", {}).get(last, "Mathlib " + plain_words(last, False))
        else:
            label = plain_words(last)
            parts = path.split(".")
            if last in self.generic and len(parts) > 2:
                label = f"{self.component_name(('m', '.'.join(parts[:-1])))[0]}: {plain_words(last, False)}"
        sub = path.removeprefix(self.root)
        if len(sub) > 48 and sub.count(".") > 2:
            sub = "…" + ".".join(sub.split(".")[-3:])
        return label, sub, "module"

    def lower_first(self, label: str) -> str:
        first = label.split(" ", 1)[0]
        if len(first) > 1 and first.isalpha() and first[0].isupper() and first[1:].islower() and first.lower() in self.common_words:
            return label[0].lower() + label[1:]
        return label

    def heads(self, members: list[int], limit: int = 3, reach: bool = False) -> list:
        """The declarations a set is built around: those reaching the most of it through its own
        uses, then the most used. With `reach`, pairs (declaration, how many it reaches)."""
        inside = set(members)
        has_user = {b for a in members for b in self.uses[a] if b in inside and b != a}
        named = [k for k in members if self.rows[k].get("title") or k in self.branch_text]
        tops = [k for k in members if k not in has_user] or list(members)
        tops.sort(key=lambda k: (-sum(1 for b in self.uses[k] if b in inside), -len(self.users[k]), k))
        scored = []
        for k in dict.fromkeys(tops[:40] + named):
            seen, frontier = {k}, [k]
            while frontier:
                nxt = []
                for a in frontier:
                    for b in self.uses[a]:
                        if b in inside and b not in seen:
                            seen.add(b)
                            nxt.append(b)
                frontier = nxt
            scored.append((-len(seen), -len(self.users[k]), k))
        scored.sort()
        if reach:
            return [(k, -s) for s, _, k in scored[:limit]]
        return [k for _, _, k in scored[:limit]]

    def paper_names(self, members: list[int]) -> list[tuple[str, str | None]]:
        """The statement of the paper (or named branch of the archive) a set serves: a declaration
        the edition names that reaches at least a third of the set through its uses."""
        out = []
        for k, reached in self.heads(members, len(members), reach=True):
            if (self.rows[k].get("title") or k in self.branch_text) and reached * 3 >= len(members):
                out.append((self.rows[k].get("title") or self.branch_text[k], self.rows[k]["name"]))
        return out[:2]

    def head_names(self, members: list[int]) -> list[tuple[str, str | None]]:
        """"Around" the declarations a set is built around."""
        return [("Around " + plain_words(self.rows[k]["name"].rsplit(".", 1)[-1], False), self.rows[k]["name"])
                for k in self.heads(members, 3)]

    def ancestors(self, r: Region) -> set[str]:
        out = set()
        while r is not None:
            out.add(r.label)
            r = r.parent
        return out

    def assign_names(self, parent: Region, parts: list[Region], options: list[list[tuple]]) -> None:
        """Give every new part the first name not taken by a sibling or an enclosing region."""
        taken = self.ancestors(parent) | {c.label for c in parent.children if c not in parts}
        for part, opts in zip(parts, options):
            inside = {c.label for c in part.children}
            for label, sub in opts:
                label = RAW.sub(" ", label).strip()
                if label and label not in taken and label not in inside:
                    break
            else:
                label, sub = opts[0]
                label = RAW.sub(" ", label).strip() or "Declarations"
                base, i = label, 2
                while label in taken:  # last resort: keep the name and add its sub line
                    label = f"{base} ({sub or i})" if i == 2 else f"{base} ({i})"
                    i += 1
            part.label, part.sub = label, sub
            taken.add(label)

    # ---- partitions

    def path_partition(self, addrs: list[list[tuple]], weights: list[float], limit: int):
        """Groups of items by the first component of where they were written that tells them apart.

        Returns [(component or None, [item indices])] or None when the address does not partition
        them. An item whose address ends at the common prefix joins the group with key None. A
        group holding more than DOMINANT of the weight is split one level further while it can be.
        """
        m = len(addrs)
        if m < 2:
            return None
        level = 0
        while all(len(a) > level for a in addrs) and len({a[level] for a in addrs}) == 1:
            level += 1

        def split(idxs: list[int], at: int) -> dict:
            out: dict = {}
            for i in idxs:
                out.setdefault(addrs[i][at] if len(addrs[i]) > at else None, []).append(i)
            return out

        groups = {key: (level, idxs) for key, idxs in split(list(range(m)), level).items()}
        if len(groups) < 2:
            return None
        total = sum(weights)
        while True:
            key = max(groups, key=lambda g: (sum(weights[i] for i in groups[g][1]), str(g)))
            at, idxs = groups[key]
            if key is None or sum(weights[i] for i in idxs) <= DOMINANT * total:
                break
            deeper = split(idxs, at + 1)
            if len(deeper) < 2 or any(k is None for k in deeper):
                break
            del groups[key]
            for k2, sub in deeper.items():
                groups[k2] = (at + 1, sub)
        if len(groups) < 2 or len(groups) > limit:
            return None
        if max(sum(weights[i] for i in idxs) for _, idxs in groups.values()) > 0.9 * total:
            return None
        ordered = sorted(groups.items(), key=lambda kv: (-sum(weights[i] for i in kv[1][1]), str(kv[0])))
        return [(key, idxs) for key, (_, idxs) in ordered]

    def links(self, items: list[list[int]]) -> dict[tuple[int, int], float]:
        """Use weight between items: a use counts 1; two items used by the same declaration share
        0.5 among everything that declaration uses here."""
        owner = {k: i for i, ms in enumerate(items) for k in ms}
        out: dict[tuple[int, int], float] = {}
        for i, ms in enumerate(items):
            for a in ms:
                for b in self.uses[a]:
                    j = owner.get(b)
                    if j is not None and j != i:
                        key = (min(i, j), max(i, j))
                        out[key] = out.get(key, 0.0) + 1.0
        for u in sorted({u for ms in items for k in ms for u in self.users[k]}):
            js = sorted({owner[b] for b in self.uses[u] if b in owner})
            if 2 <= len(js) <= 40:
                w = 0.5 / (len(js) - 1)
                for x in range(len(js)):
                    for y in range(x + 1, len(js)):
                        key = (js[x], js[y])
                        out[key] = out.get(key, 0.0) + w
        return out

    @staticmethod
    def communities(sizes: list[float], links: dict, parts: int) -> list[list[int]] | None:
        """Greedy modularity merging with a size cap, then the smallest merged into its strongest
        neighbour until at most `parts` remain. Deterministic: ties go to the lowest index."""
        k = len(sizes)
        linked = {i for pair in links for i in pair}
        if not links or len(linked) < 0.5 * k:
            return None
        cap = math.ceil(sum(sizes) / parts * 1.4)
        comm = {i: [i] for i in range(k)}
        size = {i: sizes[i] for i in range(k)}
        adj: dict[int, dict[int, float]] = {i: {} for i in range(k)}
        for (i, j), w in links.items():
            adj[i][j] = adj[i].get(j, 0.0) + w
            adj[j][i] = adj[j].get(i, 0.0) + w
        m = sum(links.values())
        deg = {i: sum(adj[i].values()) for i in range(k)}

        def merge(a: int, b: int) -> None:
            a, b = min(a, b), max(a, b)
            comm[a] += comm.pop(b)
            size[a] += size.pop(b)
            deg[a] += deg.pop(b)
            for c, w in adj.pop(b).items():
                if c == a:
                    continue
                adj[a][c] = adj[a].get(c, 0.0) + w
                adj[c][a] = adj[c].get(a, 0.0) + w
                del adj[c][b]
            adj[a].pop(b, None)

        while True:
            best = None
            for a in sorted(adj):
                for b, w in adj[a].items():
                    if b <= a or size[a] + size[b] > cap:
                        continue
                    dq = w / m - deg[a] * deg[b] / (2 * m * m)
                    if dq > 1e-12 and (best is None or dq > best[0] + 1e-12):
                        best = (dq, a, b)
            if best is None:
                break
            merge(best[1], best[2])
        while len(comm) > parts:
            s = min(comm, key=lambda c: (size[c], c))
            if adj[s]:
                t = max(adj[s], key=lambda c: (size[s] + size[c] <= cap, adj[s][c], -size[c], -c))
            else:
                t = min((c for c in comm if c != s), key=lambda c: (size[c], c))
            merge(s, t)
        if len(comm) < 2:
            return None
        return sorted((sorted(v) for v in comm.values()), key=lambda v: (-sum(sizes[i] for i in v), v[0]))

    @staticmethod
    def runs(sizes: list[float], parts: int) -> list[list[int]]:
        """Consecutive runs of items of about equal weight (items come in dominator-tree order)."""
        total, aim = sum(sizes), sum(sizes) / parts
        out, cur, acc = [], [], 0.0
        for i, s in enumerate(sizes):
            cur.append(i)
            acc += s
            if acc >= aim * (len(out) + 1) - 1e-9 and len(out) < parts - 1 and i < len(sizes) - 1:
                out.append(cur)
                cur = []
        out.append(cur)
        return [r for r in out if r] if total else [list(range(len(sizes)))]

    # ---- the two operations

    def split_leaf(self, r: Region) -> None:
        members = sorted(r.members)
        m = len(members)
        parts = min(FAN_MAX, max(3, math.ceil(m / LEAF_AIM)))
        made: list[tuple] = []  # how, members, name options, is the rest
        rest_of_files = r.key[-1:] == ("rest",)
        groups = None if rest_of_files else self.path_partition([self.addr[k] for k in members], [1.0] * m, m)
        if groups is not None:
            # The larger groups each become a part; the small ones together make one more.
            small = max(3, m / (3 * parts))
            keep = [g for g in groups if len(g[1]) >= small][:FAN_MAX - 1]
            rest = [g for g in groups if g not in keep]
            if len(rest) == 1:
                keep, rest = keep + rest, []
            if len(keep) + (1 if rest else 0) < 2:
                groups = None
        if groups is not None:
            for key, idxs in keep:
                ks = [members[i] for i in idxs]
                if key is None:
                    made.append((None, ks, self.paper_names(ks) + self.head_names(ks), False))
                else:
                    label, sub, how = self.component_name(key)
                    made.append((how, ks, self.paper_names(ks) + [(label, sub)] + self.head_names(ks), False))
            hows = [h for h, _, _, _ in made if h] or ["module"]
            how = max(set(hows), key=lambda h: (hows.count(h), h))
            if rest:
                ks = sorted(members[i] for _, idxs in rest for i in idxs)
                named = [self.component_name(key)[0] for key, _ in rest if key is not None]
                listed = ", ".join(named[:3]) + (f" and {len(named) - 3} more" if len(named) > 3 else "")
                word = "namespaces" if how == "namespace" else "files"
                made.append((how, ks, [(f"Smaller {word}", listed or None), (f"Other {word}", listed or None)]
                             + self.head_names(ks), True))
            made = [(h or how, ks, opts, is_rest) for h, ks, opts, is_rest in made]
        else:
            items = [[k] for k in members]
            comms = self.communities([1.0] * m, self.links(items), parts)
            how = "uses"
            if comms is None:
                comms, how = self.runs([1.0] * m, parts), "order"
            for idxs in comms:
                ks = [members[i] for i in idxs]
                made.append((how, ks, self.paper_names(ks) + self.head_names(ks), False))
        self.make_parts(r, made, from_members=True)

    def group_children(self, r: Region) -> None:
        kids = list(r.children)
        sets = [all_members(c) for c in kids]
        weights = [float(len(s)) for s in sets]
        addrs = []
        for s in sets:
            common = list(self.addr[s[0]])
            for k in s[1:]:
                a = self.addr[k]
                i = 0
                while i < min(len(common), len(a)) and common[i] == a[i]:
                    i += 1
                del common[i:]
            addrs.append(common)
        parts = min(FAN_MAX, max(3, math.ceil(len(kids) / FAN_AIM)))
        made = []
        groups = self.path_partition(addrs, weights, FAN_MAX)
        if groups is not None:
            for key, idxs in groups:
                members = [k for i in idxs for k in sets[i]]
                if key is None:
                    opts = self.group_names([kids[i] for i in idxs], members)
                    made.append(("module", idxs, opts))
                else:
                    label, sub, how = self.component_name(key)
                    made.append((how, idxs, [(label, sub)] + self.group_names([kids[i] for i in idxs], members)))
        else:
            comms = self.communities(weights, self.links(sets), parts)
            how = "uses"
            if comms is None:
                comms, how = self.runs(weights, parts), "order"
            for idxs in comms:
                members = [k for i in idxs for k in sets[i]]
                made.append((how, idxs, self.paper_names(members) + self.group_names([kids[i] for i in idxs], members)))
        self.make_parts(r, [(how, [kids[i] for i in idxs], opts, False) for how, idxs, opts in made], from_members=False)

    def group_names(self, kids: list[Region], members: list[int]) -> list[tuple]:
        """Names for a group of regions: around the region holding its most central declaration."""
        out = []
        heads = self.heads(members, 3)
        for k in heads:
            for c in kids:
                if k in all_members(c) and not c.label.startswith("Around "):
                    out.append(("Around " + self.lower_first(c.label), None))
                    break
        return out + self.head_names(members)

    def make_parts(self, r: Region, made: list[tuple], from_members: bool) -> None:
        new = []
        options = []
        for how, content, opts, is_rest in made:
            if not from_members and len(content) == 1:
                continue  # a group of one stays as it is
            key = r.key + ("p", len(r.children) + len(new)) + (("rest",) if is_rest else ())
            part = Region(key, "part", "", None, r, r.tone)
            part.how = how
            if from_members:
                part.members = list(content)
            else:
                for c in content:
                    r.children.remove(c)
                    c.parent = part
                    part.children.append(c)
            new.append(part)
            options.append(opts)
        if from_members:
            r.members = []
        if not new:
            return
        idx = self.regions.index(r)
        for p in new:
            r.children.append(p)
        self.regions[idx + 1:idx + 1] = new
        self.assign_names(r, new, options)

    def refine(self, r: Region) -> None:
        if not r.children and len(r.members) > LEAF_MAX:
            self.split_leaf(r)
        if len(r.children) > FAN_MAX:
            self.group_children(r)
        for c in list(r.children):
            self.refine(c)


# ---------------------------------------------------------------- layout

def kdop(lo: list[float], hi: list[float], dx: float, dy: float) -> tuple[list[float], list[float]]:
    shift = [dx * ux + dy * uy for ux, uy in AXES]
    return [a + s for a, s in zip(lo, shift)], [b + s for b, s in zip(hi, shift)]


def separation(a, b, pa, pb, gap: float) -> tuple[float, int]:
    """The smallest overlap (plus gap) of two k-DOPs over the axes, and its axis; <= 0 means apart."""
    best, axis = math.inf, 0
    (alo, ahi), (blo, bhi) = a, b
    for d, (ux, uy) in enumerate(AXES):
        sa = pa[0] * ux + pa[1] * uy
        sb = pb[0] * ux + pb[1] * uy
        o = min(ahi[d] + sa, bhi[d] + sb) - max(alo[d] + sa, blo[d] + sb) + gap
        if o < best:
            best, axis = o, d
    return best, axis


def kdop_area(lo: list[float], hi: list[float]) -> float:
    """Area of the 32-sided outline a k-DOP stands for."""
    m = len(AXES)
    support = list(hi) + [-v for v in lo]
    normals = AXES + [(-ux, -uy) for ux, uy in AXES]
    pts = []
    for j in range(2 * m):
        (ax, ay), (bx, by) = normals[j], normals[(j + 1) % (2 * m)]
        ha, hb = support[j], support[(j + 1) % (2 * m)]
        det = ax * by - ay * bx
        pts.append(((ha * by - hb * ay) / det, (ax * hb - bx * ha) / det))
    return abs(sum(pts[i][0] * pts[i - 1][1] - pts[i - 1][0] * pts[i][1] for i in range(len(pts)))) / 2


def disc_pack(radii: list[float], affinity: list[list[float]], gap: float, aspect: float,
              seed: int) -> tuple[list[tuple[float, float]], float]:
    """Discs that touch without overlapping, pulled to the centre and toward the discs they use
    most: the first arrangement, which the convex packing then tightens. Returns the centres and
    the radius of the disc around them all."""
    n = len(radii)
    if n == 1:
        return [(0.0, 0.0)], radii[0]
    order = sorted(range(n), key=lambda i: (-radii[i], i))
    total = math.sqrt(sum(r * r for r in radii))
    x, y = [0.0] * n, [0.0] * n
    for rank, i in enumerate(order):
        a = rank * GOLDEN + seed
        d = total * 0.9 * math.sqrt((rank + 0.5) / n)
        x[i], y[i] = d * math.cos(a) * aspect, d * math.sin(a)
    strongest = max((affinity[i][j] for i in range(n) for j in range(n) if i != j), default=0) or 1.0
    for step in range(420):
        cool = 1.0 - step / 420
        dx, dy = [0.0] * n, [0.0] * n
        for i in range(n):
            dx[i] -= x[i] * 0.012 / aspect
            dy[i] -= y[i] * 0.012 * aspect
            for j in range(i + 1, n):
                ex, ey = x[j] - x[i], y[j] - y[i]
                d = math.hypot(ex, ey) or 1e-6
                want = radii[i] + radii[j] + gap
                if d < want:
                    push = (want - d) / d * 0.5
                    dx[i] -= ex * push
                    dy[i] -= ey * push
                    dx[j] += ex * push
                    dy[j] += ey * push
                elif affinity[i][j]:
                    pull = 0.02 * (affinity[i][j] / strongest) ** 0.5 * (d - want) / d
                    dx[i] += ex * pull
                    dy[i] += ey * pull
                    dx[j] -= ex * pull
                    dy[j] -= ey * pull
        for i in range(n):
            x[i] += dx[i] * (0.4 + 0.6 * cool)
            y[i] += dy[i] * (0.4 + 0.6 * cool)
    for _ in range(60):  # only separate
        moved = False
        for i in range(n):
            for j in range(i + 1, n):
                ex, ey = x[j] - x[i], y[j] - y[i]
                d = math.hypot(ex, ey) or 1e-6
                want = radii[i] + radii[j] + gap
                if d < want - 1e-6:
                    push = (want - d) / d * 0.5
                    x[i] -= ex * push
                    y[i] -= ey * push
                    x[j] += ex * push
                    y[j] += ey * push
                    moved = True
        if not moved:
            break
    area = sum(r * r for r in radii) or 1.0
    cx = sum(x[i] * radii[i] ** 2 for i in range(n)) / area
    cy = sum(y[i] * radii[i] ** 2 for i in range(n)) / area
    pos = [(x[i] - cx, y[i] - cy) for i in range(n)]
    return pos, max(math.hypot(px, py) + radii[i] for i, (px, py) in enumerate(pos))


def pack(shapes: list[tuple[list[float], list[float]]], weights: list[float], affinity: list[list[float]],
         gap: float, aspect: float, seed: int, seeds: list[float] | None = None) -> list[tuple[float, float]]:
    """Convex shapes placed by translation so they keep `gap` apart, pulled to the centre (more
    across than along, so the packing lies landscape) and toward the shapes they use most.

    They start where a disc packing puts them: discs of the `seeds` radii when given, else of the
    shapes' areas. The start is then scaled so the shapes sit about as far apart as the discs."""
    n = len(shapes)
    if n == 1:
        return [(0.0, 0.0)]
    radii = [max(max(-v for v in lo), max(hi)) for lo, hi in shapes]
    equal = [math.sqrt(kdop_area(*sh) / math.pi) for sh in shapes]
    start, _ = disc_pack(seeds or equal, affinity, gap, aspect, seed)
    if seeds:
        k = sum(equal) / sum(seeds)
        start = [(px * k, py * k) for px, py in start]
    x = [px for px, _ in start]
    y = [py for _, py in start]
    strongest = max((affinity[i][j] for i in range(n) for j in range(n) if i != j), default=0) or 1.0
    rounds = 300

    def push(i: int, j: int, over: float, axis: int, dx: list[float], dy: list[float], share: float) -> None:
        ux, uy = AXES[axis]
        s = (x[j] - x[i]) * ux + (y[j] - y[i]) * uy
        sign = 1.0 if s > 1e-9 or (abs(s) <= 1e-9 and i < j) else -1.0
        dx[i] -= sign * ux * over * share
        dy[i] -= sign * uy * over * share
        dx[j] += sign * ux * over * share
        dy[j] += sign * uy * over * share

    for step in range(rounds):
        cool = 1.0 - step / rounds
        dx, dy = [0.0] * n, [0.0] * n
        for i in range(n):
            dx[i] -= x[i] * 0.012 / aspect
            dy[i] -= y[i] * 0.012 * aspect
            for j in range(i + 1, n):
                ex, ey = x[j] - x[i], y[j] - y[i]
                d = math.hypot(ex, ey) or 1e-6
                if d > radii[i] + radii[j] + gap:
                    over, axis = -(d - radii[i] - radii[j] - gap), 0
                else:
                    over, axis = separation(shapes[i], shapes[j], (x[i], y[i]), (x[j], y[j]), gap)
                if over > 0:
                    push(i, j, over, axis, dx, dy, 0.5)
                elif affinity[i][j]:
                    pull = 0.02 * (affinity[i][j] / strongest) ** 0.5 * (-over) / d
                    dx[i] += ex * pull
                    dy[i] += ey * pull
                    dx[j] -= ex * pull
                    dy[j] -= ey * pull
        for i in range(n):
            x[i] += dx[i] * (0.4 + 0.6 * cool)
            y[i] += dy[i] * (0.4 + 0.6 * cool)
    # Final passes: only separate; if that stalls, spread everything out a little at a time, which
    # always ends because the shapes keep their size while their distances grow.
    def overlapping() -> bool:
        return any(separation(shapes[i], shapes[j], (x[i], y[i]), (x[j], y[j]), gap)[0] > 1e-9
                   for i in range(n) for j in range(i + 1, n))

    for _ in range(200):
        moved = False
        dx, dy = [0.0] * n, [0.0] * n
        for i in range(n):
            for j in range(i + 1, n):
                over, axis = separation(shapes[i], shapes[j], (x[i], y[i]), (x[j], y[j]), gap)
                if over > 1e-9:
                    push(i, j, over + 1e-6, axis, dx, dy, 0.5)
                    moved = True
        if not moved:
            break
        for i in range(n):
            x[i] += dx[i]
            y[i] += dy[i]
    while overlapping():
        x = [v * 1.02 for v in x]
        y = [v * 1.02 for v in y]
    wsum = sum(weights) or 1.0
    cx = sum(x[i] * weights[i] for i in range(n)) / wsum
    cy = sum(y[i] * weights[i] for i in range(n)) / wsum
    return [(x[i] - cx, y[i] - cy) for i in range(n)]


def gap_inside(r: Region, depth: int) -> float:
    """Space kept between the parts of a region: wide between families, narrow deep inside."""
    if r.kind == "whole":
        return 3.2
    return max(0.55, 2.6 * 0.66 ** depth)


# ---------------------------------------------------------------- build

def build(folder: Path, edition: dict, portal: dict | None, out: Path) -> dict | None:
    names_file = folder / "cloud" / "regions.json"
    if portal is None or not names_file.is_file():
        return None
    words = json.loads(names_file.read_text(encoding="utf-8"))
    renames_file = folder / "cloud" / "names.json"
    renames = json.loads(renames_file.read_text(encoding="utf-8"))["names"] if renames_file.is_file() else {}
    curated = json.loads((folder / "portal" / "labels.json").read_text(encoding="utf-8"))
    uses, seeds = full_uses(folder, edition, portal)
    nodes = portal["nodes"]
    rows, cls, parent, cites = nodes["rows"], nodes["cls"], nodes["parent"], nodes["cites"]
    modules, mathlib_modules = portal["modules"], portal["mathlib_modules"]
    n = len(rows)
    users: list[list[int]] = [[] for _ in range(n)]
    for s in range(n):
        for t in uses[s]:
            users[t].append(s)
    index = {row["name"]: k for k, row in enumerate(rows)}
    results, _ = pg.numbered_results(edition)
    passages = {p["id"]: p for p in edition["passages"]}
    numbered = {item["id"]: item for item in edition.get("numbered_index", [])}
    topics = edition.get("topics") or {}
    topic_list = topics.get("topics", [])
    family_list = topics.get("families", [])
    topic_by_id = {t["id"]: t for t in topic_list}
    main_label = curated.get("main_result")
    main = next(k for k, row in enumerate(rows) if row.get("result") == main_label)
    open_premise = portal["portal"]

    # Which numbered result each declaration is reached through alone.
    top = [-1] * n
    for k in range(1, n):  # rows come parents first
        top[k] = k if parent[k] == 0 else top[parent[k]]

    def result_topic(k: int) -> str | None:
        r = results.get(rows[k]["name"])
        return passages[r["passage"]].get("topic") if r else None

    # ---- the named levels
    regions: list[Region] = []
    by_key: dict[tuple, Region] = {}

    def region(key, kind, label, sub, parent_region, tone, order=0) -> Region:
        if key not in by_key:
            r = Region(key, kind, label, sub, parent_region, tone, order)
            by_key[key] = r
            regions.append(r)
            if parent_region is not None:
                parent_region.children.append(r)
        return by_key[key]

    whole = region(("whole",), "whole", "Whole proof", None, None, None)
    family_region = {}
    for i, fam in enumerate(family_list):
        family_region[fam["id"]] = region(("family", fam["id"]), "family", fam["name"], None, whole, None, i)
    shared = region(("shared",), "shared", words["shared"], words["shared_sub"], whole, None, len(family_list))
    branch_heads = {index[b["head"]]: b["text"] for b in curated.get("branches", []) if b["head"] in index}

    def group_of(k: int, owner: Region) -> Region:
        c = cls[k]
        tone = owner.tone
        if c == AUTHOR:
            m = rows[k]["module"]
            return region(owner.key + ("m", m), "module", module_label(modules[m], words),
                          modules[m]["name"].removeprefix("JustRHLean."), owner, tone)
        if c == ARCHIVE:
            here = k
            while here > 0 and here not in branch_heads and top[here] == top[k]:
                here = parent[here]
            if here in branch_heads:
                return region(owner.key + ("b", here), "branch", branch_heads[here], words["classes"]["archive"], owner, tone)
            parts = modules[rows[k]["module"]]["name"].split(".")
            folder_name = parts[3] if len(parts) > 4 and parts[2] == "Formalism" else parts[2]
            label = words["archive_folders"].get(folder_name, folder_name)
            return region(owner.key + ("f", folder_name), "folder", label, words["classes"]["archive"], owner, tone)
        area = mathlib_modules[rows[k]["mathlib_module"]].split(".")[1]
        return region(owner.key + ("g", area), "mathlib", words["mathlib_areas"].get(area, "Mathlib " + area), None, owner, tone)

    node_tone = [-1] * n
    for k in range(1, n):
        t = top[k]
        r = results.get(rows[t]["name"]) if "result" in rows[t] else None
        topic_id = result_topic(t) if r else None
        if topic_id and topic_id in topic_by_id:
            topic = topic_by_id[topic_id]
            fam = family_region[topic["family"]]
            topic_region = region(("topic", topic_id), "topic", topic["name"], None, fam, topic["index"], topic["index"])
            item = numbered.get(r["target"], {})
            owner = region(("result", t), "result", rows[t]["result"], rows[t].get("result_title") or item.get("title"),
                           topic_region, topic["index"])
            node_tone[k] = topic["index"]
        else:
            owner = region(("class", cls[k]), "class", words["classes"][["author", "archive", "gem"][cls[k]]], None, shared, None, cls[k])
        group_of(k, owner).members.append(k)

    # Merge chains of single children: the child's members and children move up.
    def collapse(r: Region):
        for c in list(r.children):
            collapse(c)
        if r.parent is not None and len(r.children) == 1 and not r.members:
            only = r.children[0]
            # Keep the outer name (the larger idea) and the inner as its subtitle when it adds one.
            if r.kind in ("topic", "family") and only.kind == "result":
                r.sub = f"{only.label}: {only.sub}" if only.sub else only.label
                r.key, r.kind = only.key, "result"
            r.members, r.children = only.members, only.children
            for c in r.children:
                c.parent = r
            regions.remove(only)
    collapse(whole)

    # ---- the derived levels
    # Words the edition writes in lower case more often than capitalised: such a word starting a
    # name can be lowered after "Around"; a proper name (Dirichlet, Mathlib) is not.
    texts: list[str] = []

    def strings(value) -> None:
        if isinstance(value, str):
            texts.append(value)
        elif isinstance(value, dict):
            for key, v in value.items():
                if key != "reading_html":
                    strings(v)
        elif isinstance(value, list):
            for v in value:
                strings(v)
    strings([edition, words, curated.get("branches", []), [m.get("title") for m in modules]])
    # Paths, links and Lean names (anything with a slash, dot or underscore) are not prose.
    prose = (re.sub(r"\S*[/._]\S*", " ", t) for t in texts)
    seen_lower: dict[str, int] = {}
    seen_upper: dict[str, int] = {}
    for t in prose:
        for w in re.findall(r"[^\W\d_]+", t):
            tally = seen_lower if w.islower() else seen_upper
            tally[w.lower()] = tally.get(w.lower(), 0) + 1
    common_words = {w for w, c in seen_lower.items() if c > seen_upper.get(w, 0)}
    # The named levels keep the arrangement they had before the derived levels existed: each is
    # first placed as the old nested disc packing placed it, from these radii.
    weight = [0.0] * n
    big = {k for k in range(1, n) if "result" in rows[k]}
    for k in range(1, n):
        weight[k] = RESULT_AREA if k in big else AREA[cls[k]]

    def seed_radius(r: Region) -> list[int]:
        if not r.children:
            r.seed = 0.6 * math.sqrt(sum(weight[k] for k in r.members)) + 0.3
            return list(r.members)
        sets = [seed_radius(c) for c in r.children]
        owner_of = {k: i for i, s in enumerate(sets) for k in s}
        m = len(sets)
        aff = [[0.0] * m for _ in range(m)]
        for i, s in enumerate(sets):
            for a in s:
                for b in uses[a]:
                    j = owner_of.get(b)
                    if j is not None and j != i:
                        aff[i][j] += 1
                        aff[j][i] += 1
        gap = {"whole": 3.2, "family": 1.6, "topic": 1.1, "shared": 1.4}.get(r.kind, 0.5)
        _, r.seed = disc_pack([c.seed for c in r.children], aff, gap, 1.5 if r.kind == "whole" else 1.12, len(r.children))
        return [k for s in sets for k in s]
    seed_radius(whole)
    Derive(rows, cls, uses, users, modules, mathlib_modules, words, branch_heads, common_words, regions).refine(whole)
    collapse(whole)
    # Named siblings can share a name (an archive branch and the folder it grew from): the smaller
    # says what kind of group it is.
    for r in regions:
        seen: set[str] = set()
        for c in sorted(r.children, key=lambda c: (-len(all_members(c)), c.kind, c.label)):
            if c.label in seen:
                c.label = f"{c.label} ({KIND_WORDS.get(c.kind, c.kind)})"
            seen.add(c.label)
    node_group: list[Region | None] = [None] * n
    for r in regions:
        if r.members and r.children:
            raise SystemExit(f"cloud: region {r.label!r} holds declarations and regions both")
        for k in r.members:
            node_group[k] = r

    # ---- layout: shapes from the leaves up, then positions from the root down
    packed: dict[int, list[tuple[float, float]]] = {}
    member_sets: dict[int, list[int]] = {}

    def size(r: Region, depth: int) -> float:
        """Lay out r's parts in r's own frame; return r's area weight and set r.shape."""
        if not r.children:
            w = sum(weight[k] for k in r.members)
            r.r = LEAF_SCALE * math.sqrt(w) + 0.35
            r.shape = ([-r.r] * len(AXES), [r.r] * len(AXES))
            member_sets[id(r)] = list(r.members)
            return w
        weights = [size(c, depth + 1) for c in r.children]
        sets = [member_sets[id(c)] for c in r.children]
        member_sets[id(r)] = [k for s in sets for k in s]
        owner_of = {k: i for i, s in enumerate(sets) for k in s}
        m = len(r.children)
        aff = [[0.0] * m for _ in range(m)]
        for i, s in enumerate(sets):
            for a in s:
                for b in uses[a]:
                    j = owner_of.get(b)
                    if j is not None and j != i:
                        aff[i][j] += 1
                        aff[j][i] += 1
        aspect = 1.5 if r.kind == "whole" else 1.12
        seeds = [c.seed for c in r.children]
        pos = pack([c.shape for c in r.children], weights, aff, gap_inside(r, depth), aspect, seed=len(r.children),
                   seeds=seeds if all(seeds) else None)
        packed[id(r)] = pos
        lo = [math.inf] * len(AXES)
        hi = [-math.inf] * len(AXES)
        for c, (px, py) in zip(r.children, pos):
            clo, chi = kdop(*c.shape, px, py)
            lo = [min(a, b) for a, b in zip(lo, clo)]
            hi = [max(a, b) for a, b in zip(hi, chi)]
        r.shape = (lo, hi)
        r.r = max(max(-v for v in lo), max(hi))
        return sum(weights)

    size(whole, 0)
    x, y = [0.0] * n, [0.0] * n
    centre: dict[int, tuple[float, float, float]] = {}  # leaf -> (cx, cy, radius)

    def place(r: Region, cx: float, cy: float) -> None:
        r.x, r.y = cx, cy
        if not r.children:
            centre[id(r)] = (cx, cy, r.r)
            return
        for c, (px, py) in zip(r.children, packed[id(r)]):
            place(c, cx + px, cy + py)
    place(whole, 0.0, 0.0)

    # Declarations start scattered inside their leaf, results and the most used near the middle,
    # with a fixed pseudo-random jitter so the force pass has no lattice to keep.
    group_points: dict[int, list[int]] = {}
    for k in range(1, n):
        group_points.setdefault(id(node_group[k]), []).append(k)
    home: dict[int, tuple[float, float, float]] = {}
    for gid, members in group_points.items():
        cx, cy, radius = centre[gid]
        members.sort(key=lambda k: (k not in big, -len(users[k]) - len(uses[k]), k))
        m = len(members)
        for i, k in enumerate(members):
            jitter = ((k * 7919) % 1000) / 1000
            d = (radius - 0.4) * math.sqrt((i + 0.3 + 0.6 * jitter) / m)
            a = i * GOLDEN + jitter * 2.1
            x[k], y[k] = cx + d * math.cos(a), cy + d * math.sin(a)
            home[k] = (cx, cy, radius)
    # Only uses inside a leaf pull: a leaf is its own blob, so a pull across leaves would only
    # crowd its points against the side facing the other.
    uses_of: dict[int, list[tuple[int, float]]] = {}
    for a in range(1, n):
        pulls = [(b, 0.02) for b in uses[a] if b > 0 and node_group[b] is node_group[a]]
        if pulls:
            uses_of[a] = pulls
    spread(list(range(1, n)), uses_of, home, cls, big, x, y)
    # Every declaration ends inside its leaf's disc, so a leaf's points never reach a neighbour's.
    for k in range(1, n):
        cx, cy, radius = home[k]
        ex, ey = x[k] - cx, y[k] - cy
        d = math.hypot(ex, ey)
        limit = max(0.0, radius - 0.15)
        if d > limit:
            x[k], y[k] = cx + ex * limit / d, cy + ey * limit / d

    # ---- output, without the added root
    xs, ys = x[1:], y[1:]
    x0, x1, y0, y1 = min(xs), max(xs), min(ys), max(ys)
    scale = 1000.0 / max(x1 - x0, y1 - y0)
    ox, oy = (x0 + x1) / 2, (y0 + y1) / 2

    def X(v: float) -> float:
        return round((v - ox) * scale, 2)

    def Y(v: float) -> float:
        return round((v - oy) * scale, 2)

    flat: list[Region] = []
    depth_of: dict[int, int] = {}

    def walk(r: Region, depth: int):
        flat.append(r)
        depth_of[id(r)] = depth
        r.children.sort(key=lambda c: (c.order, -len(member_sets[id(c)]), c.label))
        for c in r.children:
            walk(c, depth + 1)
    walk(whole, 0)
    region_index = {id(r): i for i, r in enumerate(flat)}
    region_rows = []
    for r in flat:
        members = member_sets[id(r)]
        mx = [X(x[k]) for k in members]
        my = [Y(y[k]) for k in members]
        counts = [sum(1 for k in members if cls[k] == c) for c in (AUTHOR, ARCHIVE, GEM)]
        results_here = sorted({rows[k]["result"] for k in members if "result" in rows[k]})
        # A label sits on the densest part of a region: the median of its members.
        # A region's id is fixed by what it holds, so a name written for it in cloud/names.json
        # survives a rebuild and lapses, rather than landing on the wrong cloud, when its members change.
        rid = hashlib.sha1("\n".join([r.kind, *sorted(rows[k]["name"] for k in members)]).encode()).hexdigest()[:12]
        named = renames.get(rid) if r.kind not in KEEP_NAMES else None
        label, sub = (named["label"], named.get("sub")) if named else (r.label, r.sub)
        region_rows.append({
            "id": rid,
            "kind": r.kind, "label": label, **({"sub": sub} if sub else {}),
            "parent": region_index[id(r.parent)] if r.parent is not None else -1,
            "depth": depth_of[id(r)],
            "children": [region_index[id(c)] for c in r.children],
            **({"how": r.how} if r.how else {}),
            **({"tone": r.tone} if r.tone is not None and r.tone >= 0 else {}),
            "box": [min(mx), min(my), max(mx), max(my)],
            "at": [sorted(mx)[len(mx) // 2], sorted(my)[len(my) // 2]],
            "n": len(members), "counts": counts,
            **({"results": results_here} if results_here and r.kind in ("family", "topic") else {}),
            "quiet": len(members) < QUIET and r.kind in LEAF_KINDS,
            **({"head": r.key[1] - 1} if r.kind == "result" else {}),
        })
    toward, reach = toward_main(uses, main, seeds)
    group = [region_index[id(node_group[k])] for k in range(1, n)]
    tone = [node_tone[k] for k in range(1, n)]
    edges = [v for s in range(1, n) for t in uses[s] if t > 0 for v in (s - 1, t - 1)]
    titles = {}
    passages_of = {}
    result_of = {}
    for k in range(1, n):
        row = rows[k]
        if row.get("title"):
            titles[k - 1] = row["title"]
        if row.get("passages"):
            passages_of[k - 1] = row["passages"]
        if "result" in row:
            result_of[k - 1] = {"label": row["result"], "title": row.get("result_title") or ""}
    kinds = sorted({row["kind"] for row in rows[1:]})
    payload = {
        "schema": 2,
        "slug": edition["slug"],
        "provenance": portal["provenance"]["text"],
        "method_short": curated.get("method_short", ""),
        "caption": portal["caption"],
        "counts": {**portal["counts"], "drawn": n - 1, "uses_drawn": len(edges) // 2},
        "urls": portal["urls"],
        "classes": words["classes"],
        "modules": [{"name": m["name"], "path": m["path"], "class": m["class"], "title": m["title"],
                     **({"source_path": m["source_path"]} if m.get("source_path") else {})} for m in modules],
        "mathlib_modules": mathlib_modules,
        "topics": [{"id": t["id"], "name": t["name"], "family": t["family"], "index": t["index"],
                    "light": t["light"], "dark": t["dark"]} for t in topic_list],
        "families": [{"id": f["id"], "name": f["name"]} for f in family_list],
        "main": main - 1,
        "open": open_premise - 1 if open_premise is not None else None,
        "kinds": kinds,
        "nodes": {
            "name": [rows[k]["name"] for k in range(1, n)],
            "kind": [kinds.index(rows[k]["kind"]) for k in range(1, n)],
            "cls": [cls[k] for k in range(1, n)],
            "x": [X(x[k]) for k in range(1, n)],
            "y": [Y(y[k]) for k in range(1, n)],
            "module": [rows[k].get("module", rows[k].get("mathlib_module", -1)) for k in range(1, n)],
            "line": [rows[k].get("line", 0) for k in range(1, n)],
            "end": [rows[k].get("end_line", 0) for k in range(1, n)],
            "upstream": [rows[k].get("upstream_line", 0) for k in range(1, n)],
            "in_edition": [k - 1 for k in range(1, n) if rows[k].get("in_edition")],
            "group": group,
            "tone": tone,
            "cites": [cites[k] for k in range(1, n)],
            "toward": [t - 1 if t > 0 else -1 for t in toward[1:]],
            "reach": [r - 1 if r > 0 else -1 for r in reach[1:]],
            "title": titles,
            "passages": passages_of,
            "result": result_of,
        },
        "edges": edges,
        "regions": region_rows,
    }
    out.mkdir(parents=True, exist_ok=True)
    (out / "cloud.json").write_text(json.dumps(payload, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    return payload


def spread(points: list[int], uses_of: dict[int, list[tuple[int, float]]], home: dict[int, tuple[float, float, float]],
           cls: list[int], big: set[int], x, y, rounds=140):
    """One force pass over every declaration: neighbours keep their spacing, each stays near the
    middle of its leaf, and uses within a leaf pull their two ends together."""
    cell = 2.2
    for step in range(rounds):
        cool = 1.0 - step / rounds
        grid: dict[tuple[int, int], list[int]] = {}
        for k in points:
            grid.setdefault((int(x[k] // cell), int(y[k] // cell)), []).append(k)
        fx = dict.fromkeys(points, 0.0)
        fy = dict.fromkeys(points, 0.0)
        for (gx, gy), members in grid.items():
            near = [m for ox in (-1, 0, 1) for oy in (-1, 0, 1) for m in grid.get((gx + ox, gy + oy), ())]
            for a in members:
                ra = (2.2 if a in big else SPACING[cls[a]] * (0.85 + 0.4 * ((a * 7919) % 101) / 101)) * 0.5
                for b in near:
                    if b <= a:
                        continue
                    want = ra + (2.2 if b in big else SPACING[cls[b]] * (0.85 + 0.4 * ((b * 7919) % 101) / 101)) * 0.5
                    ex, ey = x[a] - x[b], y[a] - y[b]
                    d = math.hypot(ex, ey)
                    if d < want:
                        if d < 1e-6:
                            ex, ey, d = math.cos(a), math.sin(a), 1.0
                        push = (want - d) / d * 0.5
                        fx[a] += ex * push
                        fy[a] += ey * push
                        fx[b] -= ex * push
                        fy[b] -= ey * push
        for a, targets in uses_of.items():
            for b, strength in targets:
                ex, ey = x[b] - x[a], y[b] - y[a]
                d = math.hypot(ex, ey)
                if d > 1.4:
                    pull = strength * (d - 1.4) / d
                    fx[a] += ex * pull
                    fy[a] += ey * pull
                    fx[b] -= ex * pull
                    fy[b] -= ey * pull
        for k in points:
            cx, cy, radius = home[k]
            ex, ey = cx - x[k], cy - y[k]
            d = math.hypot(ex, ey)
            # A soft wall: free inside most of the leaf, pulled back harder the further out.
            if d > radius * 0.85:
                pull = 0.08 * (d - radius * 0.85) / d
                fx[k] += ex * pull
                fy[k] += ey * pull
        step_size = 0.35 + 0.65 * cool
        for k in points:
            x[k] += max(-2.0, min(2.0, fx[k] * step_size))
            y[k] += max(-2.0, min(2.0, fy[k] * step_size))
