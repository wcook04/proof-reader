"""Read the whole JustRH-Lean dependency graph from pinned source text, by the author's own method.

This is the source-intake step for the labelled Figure 11 (`portal.json`). It runs Jimmie
Adriazola's declaration indexer and name resolver (`index_decls.py` and `build_graph.py` from
RH-Alpoge-Reconstruction, audit/closure_reports/Final_Internal_Cleanup/scripts) over the
author's modules, the modules rebuilt from the Alpöge–Claude archive and Mathlib, and keeps the
exact edges, as the paper's count does. It does not run Lean. A name reached through notation,
a tactic or elaboration is absent. Mathlib's definitions are left out, as in Figure 11.

Inputs, all outside Git under `../.cache/` (see backend.md, "Labelled Lean graph"):

  justrh/                      JustRH-Lean's scripts/ at the pinned revision; running
                               scripts/prepare_upstream.py there rebuilds and hash-checks
                               JustRHLean/Upstream from the archive's own pinned revision
  mathlib-<rev8>/              Mathlib's source tree at the lake-manifest revision
  adriazola-scripts-<rev8>/    index_decls.py and build_graph.py at the pinned revision

Writes `graph.json` beside this file. Needs Python 3.11+ and numpy (build_graph.py uses it).
"""

import argparse
import hashlib
import json
from pathlib import Path
import pickle
import re
import shutil
import subprocess
import sys

import numpy as np


HERE = Path(__file__).resolve().parent
PAPER = HERE.parent
CACHE = PAPER / ".cache"
LEAN = "a2961ca27047a5af607afc42a85296b28f3496ce"
SCRIPTS_REPO = "https://github.com/jimjamzola/RH-Alpoge-Reconstruction"
SCRIPTS_REV = "e6117e63b2b08c14dfad9c31aa9a39a539aeaa68"
SCRIPTS_PATH = "audit/closure_reports/Final_Internal_Cleanup/scripts"
SCRIPTS_SHA256 = {
    "index_decls.py": "27af0476a9dd386ae1fe03020ff7d1cbf5a30fb4b0373f32f5ac8d1c3ae34904",
    "build_graph.py": "0c644fc424b8c02ed54d426f8eac9dcbae61b07aa971e5446bdb977161a8547e",
}
UPSTREAM_REPO = "https://github.com/leanprover-community/riemann-hypothesis"
UPSTREAM_REV = "40e56bab026552e089d7afcfeff08d2defb9c005"
MATHLIB_REPO = "https://github.com/leanprover-community/mathlib4"
GEM_KINDS = {"theorem", "lemma"}
PRIVATE = re.compile(r"^(?:@\[[^\]]*\]\s*)*private\s")


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def mathlib_revision() -> str:
    manifest = json.loads((PAPER / "lean" / "lake-manifest.json").read_text())
    return next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")


def upstream_line_map(manifest: dict, relative: str):
    """Map a line of a rebuilt module to its line in the archive's own file."""
    edits = manifest.get(relative, {}).get("edits", [])

    def original(line: int, last_import: int) -> int | None:
        # prepare_upstream.py inserts two lines after the last import, then applies the edits.
        zero = line - 1
        shift = 0
        for start, count, replacement in sorted(edits):
            if zero < start:
                break
            if zero < start + len(replacement):
                return None  # inside an edited span
            shift += len(replacement) - count
        zero -= shift
        if zero > last_import + 2:
            zero -= 2
        elif zero > last_import:
            return None
        return zero + 1
    return original


def stage(tree: Path, mathlib_tree: Path, upstream_root: Path) -> None:
    """One source root holding JustRHLean/ (author + rebuilt archive) and Mathlib/, as the indexer expects."""
    if tree.exists():
        shutil.rmtree(tree)
    (tree / "JustRHLean").mkdir(parents=True)
    for path in sorted((PAPER / "lean" / "JustRHLean").glob("*.lean")):
        shutil.copyfile(path, tree / "JustRHLean" / path.name)
    shutil.copytree(upstream_root, tree / "JustRHLean" / "Upstream")
    shutil.copytree(mathlib_tree / "Mathlib", tree / "Mathlib")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--cache", type=Path, default=CACHE)
    args = parser.parse_args()
    mathlib_rev = mathlib_revision()
    mathlib_tree = args.cache / f"mathlib-{mathlib_rev[:8]}"
    justrh = args.cache / "justrh"
    scripts = args.cache / f"adriazola-scripts-{SCRIPTS_REV[:8]}"
    for name, digest in SCRIPTS_SHA256.items():
        if sha256((scripts / name).read_bytes()) != digest:
            raise SystemExit(f"{scripts / name} differs from the pinned script")

    upstream_manifest_bytes = (justrh / "scripts" / "upstream.json").read_bytes()
    upstream_manifest = json.loads(upstream_manifest_bytes)
    upstream_root = justrh / "JustRHLean" / "Upstream"
    for relative, record in upstream_manifest.items():
        if sha256((upstream_root / relative).read_bytes()) != record["result"]:
            raise SystemExit(f"{relative} differs from upstream.json; rerun scripts/prepare_upstream.py")

    work = args.cache / "portal-work"
    tree, idx = work / "tree", work / "idx"
    stage(tree, mathlib_tree, upstream_root)
    idx.mkdir(parents=True, exist_ok=True)
    private = []
    for path in sorted(tree.rglob("*.lean")):
        rel = path.relative_to(tree).as_posix()
        for number, line in enumerate(path.read_text(encoding="utf-8", errors="replace").split("\n"), 1):
            if PRIVATE.match(line):
                private.append(f"{rel}:{number}")
    (idx / "private.txt").write_text("\n".join(private) + "\n")
    # build_graph.py reads its privacy list from a fixed path; point it at ours.
    resolver = (scripts / "build_graph.py").read_text().replace("/home/claude/idx/private.txt", str(idx / "private.txt"))
    (work / "build_graph.py").write_text(resolver)
    subprocess.run([sys.executable, "-I", str(scripts / "index_decls.py"), str(tree), str(idx / "decls"), "0", "1"], check=True)
    report = subprocess.run([sys.executable, "-I", str(work / "build_graph.py"), str(idx / "decls.0.tsv"), str(idx / "g")],
                            check=True, capture_output=True, text=True).stdout.strip()
    meta = pickle.load(open(idx / "g_meta.pkl", "rb"))
    names, kinds, locs = meta["names"], meta["kinds"], meta["locs"]
    src, dst = np.load(idx / "g_ex_src.npy"), np.load(idx / "g_ex_dst.npy")

    def klass(i):
        path = locs[i][0]
        if path.startswith("JustRHLean/Upstream/"):
            return "archive"
        if path.startswith("JustRHLean/"):
            return "author"
        return "mathlib"

    project = [i for i in range(len(names)) if klass(i) != "mathlib"]
    ids = {old: k for k, old in enumerate(project)}
    gem_ids, gems, edges = {}, [], set()
    mathlib_defs = set()
    for s, t in zip(src.tolist(), dst.tolist()):
        if s not in ids:
            continue
        if t in ids:
            edges.add((ids[s], ids[t]))
        elif kinds[t] in GEM_KINDS:
            if t not in gem_ids:
                gem_ids[t] = len(gems)
                gems.append(t)
            edges.add((ids[s], -1 - gem_ids[t]))
        else:
            mathlib_defs.add(t)
    offset = len(project)
    edge_rows = sorted([s, t if t >= 0 else offset + (-1 - t)] for s, t in edges)

    def module_of(path):
        return ".".join(Path(path).with_suffix("").parts)

    module_paths = sorted({locs[i][0] for i in project})
    module_index = {p: n for n, p in enumerate(module_paths)}
    modules = []
    for path in module_paths:
        data = (tree / path).read_bytes()
        cls = "archive" if path.startswith("JustRHLean/Upstream/") else "author"
        row = {"name": module_of(path), "path": path, "class": cls, "sha256": sha256(data)}
        if cls == "archive":
            relative = path.removeprefix("JustRHLean/Upstream/")
            row["source_path"] = None if relative.startswith("Extract/") else f"src/{relative}"
        modules.append(row)
    line_maps = {}
    for path in module_paths:
        if not path.startswith("JustRHLean/Upstream/") or "/Extract/" in path:
            continue
        relative = path.removeprefix("JustRHLean/Upstream/")
        text = (tree / path).read_text(encoding="utf-8").split("\n")
        last_import = max((i for i, line in enumerate(text) if re.match(r"\s*import\s", line)), default=-1)
        line_maps[path] = (upstream_line_map(upstream_manifest, relative), last_import)
    nodes = []
    for i in project:
        path, line, end = locs[i]
        entry = line_maps.get(path)
        nodes.append([names[i], kinds[i], module_of(path), line, end, entry[0](line, entry[1]) if entry else None])
    gem_rows = [[names[t], kinds[t], module_of(locs[t][0]), locs[t][1]] for t in gems]

    mathlib_digest = hashlib.sha256()
    for path in sorted((mathlib_tree / "Mathlib").rglob("*.lean")):
        mathlib_digest.update(path.relative_to(mathlib_tree).as_posix().encode() + b"\0" + path.read_bytes())
    out = {
        "schema": 2,
        "provenance": {
            "kind": "source-read",
            "text": ("Uses read from the names written in the pinned Lean source by the author's own "
                     "indexer and resolver, without elaborating or running Lean. Names reached through "
                     "notation, tactics such as simp, or elaboration are absent, and a shadowed name can "
                     "appear as a use. Mathlib's definitions are left out."),
            "method": {"repository": SCRIPTS_REPO, "revision": SCRIPTS_REV, "path": SCRIPTS_PATH,
                       "scripts_sha256": SCRIPTS_SHA256, "edges": "exact (dot-notation guesses left out)",
                       "resolver_report": report},
            "lean_revision": LEAN,
            "upstream": {"repository": UPSTREAM_REPO, "revision": UPSTREAM_REV,
                         "manifest_sha256": sha256(upstream_manifest_bytes),
                         "modules": len(upstream_manifest),
                         "builder": f"https://github.com/jimjamzola/JustRH-Lean/blob/{LEAN}/scripts/prepare_upstream.py"},
            "mathlib": {"repository": MATHLIB_REPO, "revision": mathlib_rev,
                        "tree_sha256": mathlib_digest.hexdigest()},
            "counts": {"mathlib_definitions_left_out": len(mathlib_defs), "private_lines": len(private)},
        },
        "modules": modules,
        "fields": {"nodes": ["name", "kind", "module", "line", "end_line", "upstream_line"],
                   "gems": ["name", "kind", "module", "line"],
                   "edges": "[user, used] indices; gems follow nodes"},
        "nodes": nodes,
        "gems": gem_rows,
        "edges": edge_rows,
    }
    (HERE / "graph.json").write_text(json.dumps(out, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8")
    shutil.rmtree(tree)
    print(f"{len(nodes)} project declarations, {len(gem_rows)} Mathlib theorems and lemmas, "
          f"{len(edge_rows)} uses ({report})")


if __name__ == "__main__":
    main()
