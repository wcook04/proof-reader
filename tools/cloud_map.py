"""Lay out a paper's whole Lean dependency graph as a cloud a reader can go into.

Reads the same source-read uses as the labelled Figure 11 (`papers/<slug>/portal/graph.json`,
joined and reduced to the declarations reached from the paper's numbered results by
`portal_graph.py`) and writes `cloud.json` for `web/src/cloud/`.

Every declaration is a point. Points are grouped as regions, nested:

  family of topics (the edition's colour families)
    topic (the edition's topics)
      numbered result: the result's declaration and every declaration whose uses from the
        numbered results all pass through it (its subtree of the dominator tree)
        group: an author's module, a named branch of the archive (portal/labels.json), an
          archive folder, or a top-level Mathlib folder

Declarations reached through more than one numbered result form one more region, "shared",
grouped by where they were written. A chain of nested regions with one child each is merged.
The layout is computed here, once: each region is packed among its siblings as a disc whose area
follows its declarations, siblings that use each other more lie closer, and a short force pass
spreads every declaration inside its group with its uses pulled together. Standard library only,
so `paper.py build` can run it. The browser only draws.

For "why is this needed", each declaration also records the next declaration on a shortest chain
of uses from the main result (`toward`), so the browser can walk the chain without a search.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import portal_graph as pg

AUTHOR, ARCHIVE, GEM = pg.AUTHOR, pg.ARCHIVE, pg.GEM
GOLDEN = math.pi * (3 - math.sqrt(5))
# Area a mark takes in the layout, in units of the spacing between neighbouring declarations.
AREA = {AUTHOR: 1.15, ARCHIVE: 0.85, GEM: 0.68}
RESULT_AREA = 4.8
SPACING = {AUTHOR: 1.05, ARCHIVE: 0.9, GEM: 0.8}
QUIET = 5  # a group with fewer declarations draws no label of its own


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

class Region:
    __slots__ = ("key", "kind", "label", "sub", "parent", "children", "members", "tone", "r", "x", "y", "order")

    def __init__(self, key, kind, label, sub, parent, tone, order=0):
        self.key, self.kind, self.label, self.sub = key, kind, label, sub
        self.parent, self.children, self.members = parent, [], []
        self.tone, self.r, self.x, self.y, self.order = tone, 0.0, 0.0, 0.0, order


def module_label(module: dict, words: dict) -> str:
    return module.get("title") or words.get("modules", {}).get(module["name"]) or module["name"].rsplit(".", 1)[-1]


def pack(radii: list[float], affinity: list[list[float]], gap: float, aspect: float, seed: int) -> tuple[list[tuple[float, float]], float]:
    """Discs that touch without overlapping, pulled to the centre and toward the discs they use most."""
    n = len(radii)
    if n == 1:
        return [(0.0, 0.0)], radii[0]
    order = sorted(range(n), key=lambda i: -radii[i])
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
            # Gravity, stronger across than along, so the packing lies landscape.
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
    # Final pass: only separate.
    for _ in range(60):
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
    cx = sum(x[i] * radii[i] ** 2 for i in range(n)) / sum(r * r for r in radii)
    cy = sum(y[i] * radii[i] ** 2 for i in range(n)) / sum(r * r for r in radii)
    pos = [(x[i] - cx, y[i] - cy) for i in range(n)]
    return pos, max(math.hypot(px, py) + radii[i] for i, (px, py) in enumerate(pos))


def spread(points: list[int], uses_of: dict[int, list[tuple[int, float]]], home: dict[int, tuple[float, float, float]],
           cls: list[int], big: set[int], x, y, rounds=140):
    """One force pass over every declaration: neighbours keep their spacing, each stays near the
    middle of its group, and uses pull their two ends together (more within a group than across)."""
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
            # A soft wall: free inside most of the group, pulled back harder the further out.
            if d > radius * 0.8:
                pull = 0.08 * (d - radius * 0.8) / d
                fx[k] += ex * pull
                fy[k] += ey * pull
        step_size = 0.35 + 0.65 * cool
        for k in points:
            x[k] += max(-2.0, min(2.0, fx[k] * step_size))
            y[k] += max(-2.0, min(2.0, fy[k] * step_size))


def compact(centre: dict[int, tuple[float, float, float]], by_id: dict[int, "Region"], whole: "Region", rounds=240) -> None:
    """Close the empty space the nested packing leaves, keeping its arrangement.

    Every group is a disc. Discs keep a gap that is wider the higher their common region (wide
    between families, narrow inside a module's numbered result), each is drawn toward the middle
    of its parent and of its family, and all toward the middle of the map, more across than along,
    so the cloud lies landscape.
    """
    keys = list(centre)
    m = len(keys)
    x = [centre[k][0] for k in keys]
    y = [centre[k][1] for k in keys]
    r = [centre[k][2] for k in keys]
    chains = []
    for k in keys:
        chain, at = [], by_id[k]
        while at is not None:
            chain.append(at)
            at = at.parent
        chains.append(chain[::-1])  # whole first
    parent_of = [id(c[-2]) if len(c) > 1 else id(c[0]) for c in chains]
    family_of = [id(c[1]) if len(c) > 1 else id(c[0]) for c in chains]
    # Area-weighted members of each parent and family.
    def gap(i: int, j: int) -> float:
        a, b = chains[i], chains[j]
        depth = 0
        while depth < min(len(a), len(b)) and a[depth] is b[depth]:
            depth += 1
        return {1: 2.8, 2: 1.2, 3: 0.7}.get(depth, 0.4)
    gaps = [[gap(i, j) for j in range(m)] for i in range(m)]
    area = [ri * ri for ri in r]
    aspect = 1.55
    for step in range(rounds):
        cool = 1.0 - step / rounds
        sums: dict[int, list[float]] = {}
        for i in range(m):
            for key in (parent_of[i], family_of[i]):
                acc = sums.setdefault(key, [0.0, 0.0, 0.0])
                acc[0] += x[i] * area[i]
                acc[1] += y[i] * area[i]
                acc[2] += area[i]
        dx, dy = [0.0] * m, [0.0] * m
        for i in range(m):
            for key, strength in ((parent_of[i], 0.03), (family_of[i], 0.015)):
                acc = sums[key]
                ex, ey = acc[0] / acc[2] - x[i], acc[1] / acc[2] - y[i]
                dx[i] += ex * strength
                dy[i] += ey * strength
            dx[i] -= x[i] * 0.006 / aspect
            dy[i] -= y[i] * 0.006 * aspect
            for j in range(i + 1, m):
                ex, ey = x[j] - x[i], y[j] - y[i]
                d = math.hypot(ex, ey) or 1e-6
                want = r[i] + r[j] + gaps[i][j]
                if d < want:
                    push = (want - d) / d * 0.5
                    dx[i] -= ex * push
                    dy[i] -= ey * push
                    dx[j] += ex * push
                    dy[j] += ey * push
        for i in range(m):
            x[i] += dx[i] * (0.3 + 0.7 * cool)
            y[i] += dy[i] * (0.3 + 0.7 * cool)
    for _ in range(80):  # separate only
        moved = False
        for i in range(m):
            for j in range(i + 1, m):
                ex, ey = x[j] - x[i], y[j] - y[i]
                d = math.hypot(ex, ey) or 1e-6
                want = r[i] + r[j] + gaps[i][j]
                if d < want - 1e-6:
                    push = (want - d) / d * 0.5
                    x[i] -= ex * push
                    y[i] -= ey * push
                    x[j] += ex * push
                    y[j] += ey * push
                    moved = True
        if not moved:
            break
    for i, k in enumerate(keys):
        centre[k] = (x[i], y[i], r[i])


def build(folder: Path, edition: dict, portal: dict | None, out: Path) -> dict | None:
    names_file = folder / "cloud" / "regions.json"
    if portal is None or not names_file.is_file():
        return None
    words = json.loads(names_file.read_text(encoding="utf-8"))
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

    # ---- the region tree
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
    node_group: list[Region | None] = [None] * n
    for k in range(1, n):
        t = top[k]
        r = results.get(rows[t]["name"]) if "result" in rows[t] else None
        topic_id = result_topic(t) if r else None
        if topic_id and topic_id in topic_by_id:
            topic = topic_by_id[topic_id]
            fam = family_region[topic["family"]]
            topic_region = region(("topic", topic_id), "topic", topic["name"], None, fam, topic["index"], topic["index"])
            item = numbered.get(r["target"], {})
            owner = region(("result", t), "result", rows[t]["result"], item.get("title") or rows[t].get("result_title"),
                           topic_region, topic["index"])
            node_tone[k] = topic["index"]
        else:
            owner = region(("class", cls[k]), "class", words["classes"][["author", "archive", "gem"][cls[k]]], None, shared, None, cls[k])
        node_group[k] = group_of(k, owner)
        node_group[k].members.append(k)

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
            for k in r.members:
                node_group[k] = r
            regions.remove(only)
    collapse(whole)
    # Rebuild membership upwards.
    def all_members(r: Region) -> list[int]:
        out = list(r.members)
        for c in r.children:
            out += all_members(c)
        return out

    # ---- layout: sizes from the leaves up, then positions from the root down
    weight = [0.0] * n
    big = {k for k in range(1, n) if "result" in rows[k]}
    for k in range(1, n):
        weight[k] = RESULT_AREA if k in big else AREA[cls[k]]
    # Region has __slots__; the packing positions wait in a side table.
    packed: dict[int, list[tuple[float, float]]] = {}

    def size(r: Region) -> None:
        for c in r.children:
            size(c)
        if not r.children:
            r.r = 0.6 * math.sqrt(sum(weight[k] for k in r.members)) + 0.3
            return
        items = r.children + ([None] if r.members else [])
        own = 0.6 * math.sqrt(sum(weight[k] for k in r.members)) + 0.3 if r.members else 0
        radii = [c.r if c is not None else own for c in items]
        sets = [set(all_members(c)) if c is not None else set(r.members) for c in items]
        owner_of = {}
        for i, s in enumerate(sets):
            for k in s:
                owner_of[k] = i
        m = len(items)
        aff = [[0.0] * m for _ in range(m)]
        for i, s in enumerate(sets):
            for a in s:
                for b in uses[a]:
                    j = owner_of.get(b)
                    if j is not None and j != i:
                        aff[i][j] += 1
                        aff[j][i] += 1
        gap = {"whole": 3.2, "family": 1.6, "topic": 1.1, "shared": 1.4}.get(r.kind, 0.5)
        aspect = 1.5 if r.kind == "whole" else 1.12
        pos, radius = pack(radii, aff, gap, aspect, seed=len(r.children))
        r.r = radius
        packed[id(r)] = pos

    size(whole)
    x, y = [0.0] * n, [0.0] * n
    centre: dict[int, tuple[float, float, float]] = {}  # leaf group -> (cx, cy, radius)

    def place(r: Region, cx: float, cy: float) -> None:
        r.x, r.y = cx, cy
        if not r.children:
            centre[id(r)] = (cx, cy, r.r)
            return
        items = r.children + ([None] if r.members else [])
        for item, (px, py) in zip(items, packed[id(r)]):
            if item is None:
                centre[id(r)] = (cx + px, cy + py, 0.6 * math.sqrt(sum(weight[k] for k in r.members)) + 0.3)
            else:
                place(item, cx + px, cy + py)
    place(whole, 0.0, 0.0)
    compact(centre, {id(r): r for r in regions}, whole)

    # Declarations start scattered inside their group, results and the most used near the middle,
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
    top_region: dict[int, Region] = {}
    for k in range(1, n):
        r = node_group[k]
        while r.parent is not None and r.parent is not whole:
            r = r.parent
        top_region[k] = r
    uses_of: dict[int, list[tuple[int, float]]] = {}
    for a in range(1, n):
        pulls = []
        for b in uses[a]:
            if b <= 0:
                continue
            if node_group[b] is node_group[a]:
                pulls.append((b, 0.02))
            elif top_region[b] is top_region[a]:
                pulls.append((b, 0.0025))
        if pulls:
            uses_of[a] = pulls
    spread(list(range(1, n)), uses_of, home, cls, big, x, y)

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

    def walk(r: Region):
        flat.append(r)
        for c in sorted(r.children, key=lambda c: (c.order, -len(all_members(c)), c.label)):
            walk(c)
    walk(whole)
    region_index = {id(r): i for i, r in enumerate(flat)}
    region_rows = []
    for r in flat:
        members = [k for k in all_members(r) if k > 0] if r is not whole else list(range(1, n))
        mx = [x[k] for k in members]
        my = [y[k] for k in members]
        counts = [sum(1 for k in members if cls[k] == c) for c in (AUTHOR, ARCHIVE, GEM)]
        results_here = sorted({rows[k]["result"] for k in members if "result" in rows[k]})
        # A label sits on the densest part of a region: the median of its members.
        lx = sorted(mx)[len(mx) // 2]
        ly = sorted(my)[len(my) // 2]
        region_rows.append({
            "kind": r.kind, "label": r.label, **({"sub": r.sub} if r.sub else {}),
            "parent": region_index[id(r.parent)] if r.parent is not None else -1,
            **({"tone": r.tone} if r.tone is not None and r.tone >= 0 else {}),
            "box": [X(min(mx)), Y(min(my)), X(max(mx)), Y(max(my))],
            "at": [X(lx), Y(ly)],
            "n": len(members), "counts": counts,
            **({"results": results_here} if results_here and r.kind in ("family", "topic") else {}),
            "quiet": len(members) < QUIET and r.kind in ("module", "branch", "folder", "mathlib"),
            **({"head": r.key[1] - 1} if r.key[0] == "result" else {}),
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
        "schema": 1,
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
