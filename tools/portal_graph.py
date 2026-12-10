"""Lay out a paper's whole Lean dependency graph as its dominator tree.

`papers/<slug>/portal/graph.json` holds source-read uses between every project
declaration and the Mathlib theorems and lemmas they name (written by that
paper's `portal/extract.py`). This step joins it to the built edition, computes
the dominator tree from the paper's numbered results, lays it out, places the
labels and writes `portal.json` for `web/src/portal/`. Standard library only, so
`paper.py build` can run it.

Each declaration grows from its immediate dominator: the nearest declaration
through which every chain of uses from the numbered results passes. Every other
use is drawn along the tree between its ends (hierarchical edge bundling); the
browser computes those paths from the parent array.
"""

from __future__ import annotations

import json
import math
import re
from pathlib import Path

AUTHOR, ARCHIVE, GEM, ROOT = 0, 1, 2, 3
CLASSES = {"author": AUTHOR, "archive": ARCHIVE}
RESULT_KINDS = {"theorem", "lemma", "proposition", "corollary"}


# ---------------------------------------------------------------- graph

def numbered_results(edition: dict) -> tuple[dict[str, dict], str | None]:
    """Declarations tied directly to a numbered result, with the printed label; and the open premise."""
    passages = {p["id"]: p for p in edition["passages"]}
    found, portal = {}, None
    for item in edition.get("numbered_index", []):
        link = item.get("lean_link") or {}
        if link.get("relation") != "direct" or item["kind"] not in RESULT_KINDS | {"hypothesis"}:
            continue
        for name in passages[link["passage"]].get("lean", []):
            found.setdefault(name, {"label": item["label"], "title": item.get("title"), "target": item["id"], "kind": item["kind"],
                                    "status": item.get("status"), "passage": link["passage"]})
            if item.get("status") == "open" and portal is None:
                portal = name
    return found, portal


def dominators(succ: list[list[int]], root: int) -> tuple[list[int], list[int]]:
    """Immediate dominators by Cooper, Harvey and Kennedy's iteration; -1 where unreachable."""
    order, seen = [], [False] * len(succ)
    seen[root] = True
    stack = [(root, iter(succ[root]))]
    while stack:
        node, it = stack[-1]
        for nxt in it:
            if not seen[nxt]:
                seen[nxt] = True
                stack.append((nxt, iter(succ[nxt])))
                break
        else:
            stack.pop()
            order.append(node)
    order.reverse()  # reverse postorder
    rank = [-1] * len(succ)
    for i, node in enumerate(order):
        rank[node] = i
    preds = [[] for _ in succ]
    for node in order:
        for nxt in succ[node]:
            preds[nxt].append(node)
    idom = [-1] * len(succ)
    idom[root] = root

    def meet(a, b):
        while a != b:
            while rank[a] > rank[b]:
                a = idom[a]
            while rank[b] > rank[a]:
                b = idom[b]
        return a

    changed = True
    while changed:
        changed = False
        for node in order[1:]:
            new = -1
            for p in preds[node]:
                if idom[p] != -1:
                    new = p if new == -1 else meet(p, new)
            if new != idom[node]:
                idom[node] = new
                changed = True
    return idom, order


# ---------------------------------------------------------------- layout

def subtree_sizes(children: list[list[int]], order: list[int]) -> list[int]:
    size = [1] * len(children)
    for node in reversed(order):
        for c in children[node]:
            size[node] += size[c]
    return size


def balloon(children, size, cls, root, users, unit=10.0):
    """A radial tree in the manner of Figure 11: heavy branches long and straight, small ones fanned.

    Mathlib gems that are leaves take no angle of their own. Each sits near the centre of the
    declarations citing it, pulled a little toward its dominator, with a fixed per-gem offset.
    """
    n = len(children)
    x, y = [0.0] * n, [0.0] * n
    leaf_gem = [cls[c] == GEM and not children[c] for c in range(n)]
    stack = [(root, -0.35 * math.pi + math.pi, 2 * math.pi, 0)]
    placed = [root]
    while stack:
        node, heading, wedge, level = stack.pop()
        kids = sorted((c for c in children[node] if not leaf_gem[c]), key=lambda c: (-size[c], c))
        if not kids:
            continue
        arranged = []
        if level == 0 and len(kids) > 4:
            # The heaviest branches go round the circle; the light ones fill the gaps between them.
            bins = [[] for _ in range(4)]
            for i, c in enumerate(kids[4:]):
                bins[i % 4].append(c)
            for anchor, rest in zip(kids[:4], bins):
                arranged += [anchor, *rest]
        else:
            for i, c in enumerate(kids):
                if i % 2 == 0:
                    arranged.append(c)
                else:
                    arranged.insert(0, c)
        weights = [size[c] ** (0.5 if level == 0 else 0.7) + 0.5 for c in arranged]
        total = sum(weights)
        begin = heading - wedge / 2
        for c, w in zip(arranged, weights):
            share = wedge * w / total
            angle = begin + share / 2
            begin += share
            spread = 1.6 if len(kids) > 1 else 0.6  # a lone continuation stays short
            length = unit * (1.0 + spread * size[c] ** 0.5) / (1 + 0.08 * level)
            if level == 0:
                length = max(length, unit * 22)
            x[c] = x[node] + length * math.cos(angle)
            y[c] = y[node] + length * math.sin(angle)
            placed.append(c)
            stack.append((c, angle, min(max(share * 2.0, 1.2), 2.6), level + 1))
    relax(children, leaf_gem, x, y, root, unit)
    orient(children, size, leaf_gem, x, y, root)
    for c in range(n):
        if not leaf_gem[c]:
            continue
        cite = [u for u in users[c] if not leaf_gem[u]] or [root]
        mx = sum(x[u] for u in cite) / len(cite)
        my = sum(y[u] for u in cite) / len(cite)
        p = next(iter(cite)) if len(cite) == 1 else None
        # One citer: just past it. Several: between them, toward their dominator.
        a = (c * 2.399963) % (2 * math.pi)  # golden-angle spread, deterministic
        r = unit * (0.8 + 0.6 * ((c * 7919) % 97) / 97)
        if p is not None:
            x[c], y[c] = x[p] + r * math.cos(a), y[p] + r * math.sin(a)
        else:
            parent_x, parent_y = x[parent_of(children, c)], y[parent_of(children, c)]
            x[c] = 0.8 * mx + 0.2 * parent_x + r * math.cos(a)
            y[c] = 0.8 * my + 0.2 * parent_y + r * math.sin(a)
    return x, y


def relax(children, leaf_gem, x, y, root, unit, rounds=80):
    """Push apart declarations closer than a few units, keeping each branch's length and heading."""
    nodes = [c for c in range(len(children)) if not leaf_gem[c]]
    parent = {}
    for p, kids in enumerate(children):
        for k in kids:
            parent[k] = p
    rest = {c: math.hypot(x[c] - x[parent[c]], y[c] - y[parent[c]]) for c in nodes if c != root}
    radius = unit * 2.2
    for step in range(rounds):
        cool = 1 - step / rounds
        grid = {}
        for c in nodes:
            grid.setdefault((int(x[c] // radius), int(y[c] // radius)), []).append(c)
        dx = {c: 0.0 for c in nodes}
        dy = {c: 0.0 for c in nodes}
        for (gx, gy), members in grid.items():
            near = [m for ox in (-1, 0, 1) for oy in (-1, 0, 1) for m in grid.get((gx + ox, gy + oy), ())]
            for a in members:
                for b in near:
                    if b <= a:
                        continue
                    ex, ey = x[a] - x[b], y[a] - y[b]
                    d = math.hypot(ex, ey) or 0.01
                    if d < radius:
                        push = (radius - d) / d * 0.5
                        dx[a] += ex * push
                        dy[a] += ey * push
                        dx[b] -= ex * push
                        dy[b] -= ey * push
        for c in nodes:
            if c == root:
                continue
            p = parent[c]
            ex, ey = x[c] - x[p], y[c] - y[p]
            d = math.hypot(ex, ey) or 0.01
            pull = (rest[c] - d) / d * 0.3
            dx[c] += ex * pull
            dy[c] += ey * pull
        for c in nodes:
            if c != root:
                x[c] += dx[c] * cool
                y[c] += dy[c] * cool


def orient(children, size, leaf_gem, x, y, root):
    """Turn the drawing landscape, with the heaviest branch up and to the right, as in Figure 11."""
    nodes = [c for c in range(len(children)) if not leaf_gem[c]]
    mx = sum(x[c] for c in nodes) / len(nodes)
    my = sum(y[c] for c in nodes) / len(nodes)
    sxx = sum((x[c] - mx) ** 2 for c in nodes)
    syy = sum((y[c] - my) ** 2 for c in nodes)
    sxy = sum((x[c] - mx) * (y[c] - my) for c in nodes)
    theta = 0.5 * math.atan2(2 * sxy, sxx - syy)
    cos, sin = math.cos(-theta), math.sin(-theta)
    for c in range(len(x)):
        x[c], y[c] = x[c] * cos - y[c] * sin, x[c] * sin + y[c] * cos
    heavy = max((c for c in children[root] if not leaf_gem[c]), key=lambda c: size[c])
    members, stack = [], [heavy]
    while stack:
        c = stack.pop()
        members.append(c)
        stack.extend(children[c])
    hx = sum(x[c] for c in members) / len(members) - x[root]
    hy = sum(y[c] for c in members) / len(members) - y[root]
    fx, fy = (1 if hx >= 0 else -1), (1 if hy <= 0 else -1)  # screen y grows downward
    for c in range(len(x)):
        x[c], y[c] = x[c] * fx, y[c] * fy


def place_portal(k, parent, children, x, y):
    """Move the open premise (a leaf of its own small subtree) out to the drawing's rim."""
    members, stack = set(), [k]
    while stack:
        c = stack.pop()
        members.add(c)
        stack.extend(children[c])
    others = [i for i in range(len(x)) if i not in members]
    x0, x1 = min(x[i] for i in others), max(x[i] for i in others)
    y0, y1 = min(y[i] for i in others), max(y[i] for i in others)
    # The rim to the right of the root, at the height of the root, as in Figure 11.
    tx = x1 + 0.04 * (x1 - x0)
    ty = y[0] + 0.05 * (y1 - y0)
    dx, dy = tx - x[k], ty - y[k]
    for c in members:
        x[c] += dx
        y[c] += dy


def parent_of(children, c, _cache={}):
    key = id(children)
    if key not in _cache:
        _cache.clear()
        table = {}
        for p, kids in enumerate(children):
            for k in kids:
                table[k] = p
        _cache[key] = table
    return _cache[key][c]


# ---------------------------------------------------------------- labels

# TeX, Lean identifiers, Markdown code and references to drafts the reader has not seen.
RAW_TEXT = re.compile(r"[_\\$`{}^]|\bmanuscript\b|\bas printed\b")


def module_title(text: str) -> str | None:
    """The first heading of a module docstring in words: no 'JustRH, Section 2:' prefix, no TeX labels."""
    m = re.search(r"/-!\s*\n?\s*#\s*(.+)", text)
    if not m:
        return None
    title = m.group(1).strip().replace("`", "")
    title = re.sub(r"\s*\((?:eq|prop|lem|thm|cor):[^)]*\)", "", title)
    title = re.sub(r"^(?:JustRH|Paper 1),?\s*(?:Section \d+|§\d+)?:\s*", "", title)
    title = re.sub(r"^Paper 1,\s*", "", title)
    if re.search(r"\b(?:eq|prop|lem|thm|cor):", title) or RAW_TEXT.search(title):
        return None  # left unnamed unless labels.json gives a plain title
    return title


# ---------------------------------------------------------------- build

def build(folder: Path, edition: dict, out: Path) -> dict | None:
    portal_dir = folder / "portal"
    source = portal_dir / "graph.json"
    if not source.is_file():
        return None
    graph = json.loads(source.read_text(encoding="utf-8"))
    labels_file = portal_dir / "labels.json"
    curated = json.loads(labels_file.read_text(encoding="utf-8")) if labels_file.is_file() else {}

    modules = graph["modules"]
    module_index = {m["name"]: i for i, m in enumerate(modules)}
    nodes, gems = graph["nodes"], graph["gems"]
    n_proj = len(nodes)
    total = n_proj + len(gems) + 1
    root = total - 1
    succ: list[list[int]] = [[] for _ in range(total)]
    for s, t in graph["edges"]:
        succ[s].append(t)
    names = [row[0] for row in nodes] + [row[0] for row in gems] + ["(numbered results)"]
    by_name = {}
    for i, name in enumerate(names[:n_proj]):
        by_name.setdefault(name, i)

    results, portal_name = numbered_results(edition)
    missing = [name for name in results if name not in by_name]
    if missing:
        raise SystemExit(f"portal: numbered results missing from graph.json: {missing}")
    seeds = sorted(by_name[name] for name, r in results.items() if r["kind"] != "hypothesis")
    succ[root] = seeds
    idom, order = dominators(succ, root)
    keep = [i for i in order]  # reachable, in reverse postorder (root first)
    new = {old: k for k, old in enumerate(keep)}

    cls_of = []
    for old in keep:
        if old == root:
            cls_of.append(ROOT)
        elif old >= n_proj:
            cls_of.append(GEM)
        else:
            cls_of.append(CLASSES[modules[module_index[nodes[old][2]]]["class"]])
    parent = [new[idom[old]] if old != root else -1 for old in keep]
    children = [[] for _ in keep]
    for k, p in enumerate(parent):
        if p >= 0:
            children[p].append(k)
    rorder = list(range(len(keep)))  # keep is already a reverse postorder: parents precede children
    size = subtree_sizes(children, rorder)
    depth = [0] * len(keep)
    for k in rorder[1:]:
        depth[k] = depth[parent[k]] + 1

    # Uses among kept declarations; tree uses are drawn as branches, the rest bundled.
    uses, tree_uses, cites = [], 0, [0] * len(keep)
    for s_old in keep:
        if s_old == root:
            continue
        for t_old in succ[s_old]:
            s, t = new[s_old], new[t_old]
            cites[t] += 1
            if parent[t] == s:
                tree_uses += 1
            else:
                uses.append((s, t))
    uses.sort()

    users = [[] for _ in keep]
    for k in range(len(uses)):
        pass
    for s_old in keep:
        if s_old == root:
            continue
        for t_old in succ[s_old]:
            users[new[t_old]].append(new[s_old])
    x, y = balloon(children, size, cls_of, 0, users)
    # Figure 11 draws the open premise as a ring at the edge of the drawing; put it there,
    # on the side where its tree parent lies, clear of the branches.
    if portal_name is not None and portal_name in by_name and by_name[portal_name] in new:
        k = new[by_name[portal_name]]
        place_portal(k, parent, children, x, y)
    # Normalize to a 1000-unit box, centred.
    xs, ys = x, y
    span = max(max(xs) - min(xs), max(ys) - min(ys)) or 1.0
    cx, cy = (max(xs) + min(xs)) / 2, (max(ys) + min(ys)) / 2
    x = [round((v - cx) * 1000 / span, 1) for v in xs]
    y = [round((v - cy) * 1000 / span, 1) for v in ys]

    # Join to the edition.
    decls = {d["id"]: d for d in edition.get("declarations", [])}
    module_titles = []
    lean_dir = folder / edition_lean_project(folder)
    for m in modules:
        path = lean_dir / m["path"]
        title = module_title(path.read_text(encoding="utf-8")) if path.is_file() else None
        title = curated.get("modules", {}).get(m["name"], title)
        if title and "a" <= title[0] <= "z":
            title = title[:1].upper() + title[1:]
        module_titles.append(title)
    mathlib_modules = sorted({gems[old - n_proj][2] for old in keep if n_proj <= old < root})
    mathlib_index = {name: i for i, name in enumerate(mathlib_modules)}

    rows = []
    for k, old in enumerate(keep):
        if old == root:
            rows.append({"name": names[old]})
            continue
        if old >= n_proj:
            name, kind, module, line = gems[old - n_proj]
            rows.append({"name": name, "kind": kind, "mathlib_module": mathlib_index[module], "line": line})
            continue
        name, kind, module, line, end_line, upstream_line = nodes[old]
        row = {"name": name, "kind": kind, "module": module_index[module], "line": line, "end_line": end_line}
        if upstream_line:
            row["upstream_line"] = upstream_line
        d = decls.get(name)
        if d is not None:
            row["title"] = d["plain"]
            row["in_edition"] = True
            if d.get("passages"):
                row["passages"] = d["passages"]
        r = results.get(name)
        if r is not None:
            # One printed result split over several declarations gets a suffix from labels.json.
            row["result"] = curated.get("results", {}).get(name, r["label"])
            plain = [t for t in (row.get("title"), r["title"]) if t and not t.startswith(r["label"])]
            row["result_title"] = (plain[0] if plain else "") + (" (open premise)" if r["status"] == "open" else "")
            row["passages"] = [r["passage"]] + [p for p in row.get("passages", []) if p != r["passage"]]
        rows.append(row)

    printed = [row["result"] for row in rows if "result" in row]
    twice = sorted({label for label in printed if printed.count(label) > 1})
    if twice:
        raise SystemExit(f"portal: {', '.join(twice)} name more than one declaration; "
                         "give each its own label under \"results\" in labels.json")
    labels = place_labels(rows, cls_of, parent, size, cites, modules, module_titles, curated,
                          rows_index(rows, portal_name))
    for label in labels:
        if label["kind"] in ("result", "branch", "module", "decl") and RAW_TEXT.search(label["text"]):
            raise SystemExit(f"portal: label {label['text']!r} carries source markup; "
                             "give it a plain title in labels.json")

    counts = {
        "author": cls_of.count(AUTHOR), "archive": cls_of.count(ARCHIVE), "gems": cls_of.count(GEM),
        "uses": len(uses) + tree_uses, "tree_uses": tree_uses, "bundled_uses": len(uses),
        "numbered_results": len(results), "max_depth": max(depth),
        "graph_declarations": n_proj, "graph_gems": len(gems), "graph_uses": len(graph["edges"]),
    }
    provenance = graph["provenance"]
    seed_labels = sorted({results[names[i]]["label"] for i in seeds})
    counts["root_declarations"], counts["root_results"] = len(seeds), len(seed_labels)
    caption = compose_caption(counts, curated)
    payload = {
        "schema": 1,
        "slug": edition["slug"],
        "provenance": {**provenance, "edition_lean_kind": edition["lean"]["provenance"]["kind"]},
        "counts": counts,
        "caption": caption,
        "root": 0,
        "portal": rows_index(rows, portal_name),
        "urls": {
            "author": edition["lean"]["source_lines"],
            "archive": f"{provenance['upstream']['repository']}/blob/{provenance['upstream']['revision']}/{{path}}#L{{line}}",
            "mathlib": f"{provenance['mathlib']['repository']}/blob/{provenance['mathlib']['revision']}/{{path}}#L{{line}}",
        },
        "classes": curated.get("classes", {"author": "Author's module", "archive": "Archive module"}),
        "modules": [{"name": m["name"], "path": m["path"], "class": m["class"], "title": t,
                     **({"source_path": m["source_path"]} if m.get("source_path") else {})}
                    for m, t in zip(modules, module_titles)],
        "mathlib_modules": mathlib_modules,
        "nodes": {
            "cls": cls_of, "parent": parent, "depth": depth, "size": size, "cites": cites,
            "x": x, "y": y, "rows": rows,
        },
        "uses": [v for pair in uses for v in pair],
        "labels": labels,
    }
    out.mkdir(parents=True, exist_ok=True)
    (out / "portal.json").write_text(json.dumps(payload, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    return payload


def rows_index(rows, name):
    return next((k for k, r in enumerate(rows) if r["name"] == name), None)


def edition_lean_project(folder: Path) -> str:
    import tomllib
    config = tomllib.loads((folder / "paper.toml").read_text(encoding="utf-8"))
    return config.get("lean", {}).get("project", "lean")


def module_tail(module: dict) -> str:
    """An archive module by its last two components; the author's modules in full."""
    return ".".join(module["name"].split(".")[-2:]) if module["class"] == "archive" else module["name"]


def compose_caption(counts: dict, curated: dict) -> str:
    """Say what the root is, what was counted and how, and where the counts differ from the paper's."""
    main = curated.get("main_result")
    among = f" ({main} among them)" if main else ""
    archive = curated.get("classes", {}).get("archive_short", "in archive modules")
    text = (f"Dominator tree of every declaration reached from the {counts['root_declarations']} declarations "
            f"proving the paper's {counts['root_results']} numbered results{among}, joined under one added root: "
            f"{counts['author']} in the author's modules, {counts['archive']} {archive}, "
            f"{counts['gems']} Mathlib theorems and lemmas. ")
    text += curated.get("method_short", "Uses are read from the names in the Lean source, not checked by Lean.")
    paper = curated.get("paper_counts", {})
    words = {"author": "declarations in the author's modules", "archive": f"declarations {archive}",
             "gems": "Mathlib theorems and lemmas"}
    for key, noun in words.items():
        if key in paper and paper[key] != counts[key]:
            text += (f" The paper counts {paper[key]} {noun}; this reading finds {counts[key]}"
                     f"{', ' + paper['why'][key] if key in paper.get('why', {}) else ''}.")
    return text


def place_labels(rows, cls_of, parent, size, cites, modules, module_titles, curated, portal=None):
    """Choose what is named and from which zoom; the client resolves overlaps at the current zoom.

    level 0: the paper's numbered results, the open premise and the curated branch names;
    level 1: the author's modules heading a subtree of a dozen or more declarations;
    level 2: every declaration with a plain title in the edition, and the archive's large modules;
    level 3: every other declaration and every Mathlib gem, by Lean name.
    """
    labels, used = [], set()
    index = {r["name"]: k for k, r in enumerate(rows)}

    def add(node, text, sub, level, priority, kind):
        labels.append({"node": node, "text": text, "sub": sub, "level": level,
                       "priority": round(priority, 2), "kind": kind})
        used.add(node)

    for k, row in enumerate(rows):
        if "result" in row:
            sub = row.get("title") or row["name"]
            if row.get("result_title") and sub.startswith(row["result"]):
                sub = row["result_title"]  # the plain title only repeats the printed name
            # The ring's label is placed first, so it shows even in a small pane.
            add(k, row["result"], row.get("result_title") or sub, 0, (2e6 if k == portal else 1e6) + size[k], "result")
    for entry in curated.get("branches", []):
        k = index.get(entry["head"])
        if k is None:
            raise SystemExit(f"portal: labels.json names {entry['head']}, which is not in the drawn tree")
        if k not in used:
            add(k, entry["text"], module_tail(modules[rows[k]["module"]]), 0, 5e5 + size[k], "branch")
    best = {}
    for k, row in enumerate(rows):
        m = row.get("module")
        if m is None or k in used or (parent[k] >= 0 and rows[parent[k]].get("module") == m):
            continue
        if size[k] >= 12 and (m not in best or size[k] > size[best[m]]):
            best[m] = k
    for m, k in best.items():
        # Only modules with a header in words get a name label; the archive's files have none.
        if module_titles[m]:
            add(k, module_titles[m], module_tail(modules[m]), 1, 1e4 + size[k], "module")
    for k, row in enumerate(rows):
        if k in used or k == 0:
            continue
        if row.get("title"):
            add(k, row["title"], row["name"], 2, 1e3 + size[k], "decl")
        elif cls_of[k] != GEM:
            add(k, row["name"].rsplit(".", 1)[-1], None, 3, size[k], "name")
        else:
            add(k, row["name"], None, 3, cites[k], "gem")
    labels.sort(key=lambda l: (l["level"], -l["priority"]))
    return labels
