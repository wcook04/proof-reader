"""Prepare this local Proof Reader edition from the two pinned Git sources.

Use Lean Exposition's source index for declaration ranges and named uses.
This script does not run Lean or the authors' build commands.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


PAPER = "e6117e63b2b08c14dfad9c31aa9a39a539aeaa68"
LEAN = "a2961ca27047a5af607afc42a85296b28f3496ce"
AUDIT_REVISION = "26e78e0b038dcfb125c465336bfe5c510957d160"
AUDIT_LOG = "reproducibility/M3_VERIFICATION_2026-12-10.log"
PDF = "Paper_1_Arithmetic_Criterion/Paper_1_Arithmetic_Criterion.pdf"
PDF_SHA256 = "ed7410ea3d885179827c953556fc90be087ad69d9ff828a578301e18c32123d5"
HERE = Path(__file__).resolve().parent
# The source index mistakes the leading absolute-value bars for match branches.
# These checked Qnorm positions are (one-based line, zero-based Python column).
REVIEWED_REFERENCES = {
    "JustRH.one_shift": {(1232, 30): "JustRH.Qnorm"},
    "JustRH.G_le_of_meshPoint": {
        position: "JustRH.Qnorm" for position in
        ((146, 30), (183, 39), (190, 16), (190, 46), (191, 34), (192, 45), (195, 37), (198, 16))
    },
}


def git(checkout, *args):
    return subprocess.check_output(["git", "-C", checkout, *args])


def source_inputs(paper_checkout, lean_checkout):
    pdf = git(paper_checkout, "show", f"{PAPER}:{PDF}")
    if hashlib.sha256(pdf).hexdigest() != PDF_SHA256:
        raise ValueError("The pinned PDF does not match the author's publication copy")
    (HERE / "paper.pdf").write_bytes(pdf)
    project = HERE / "lean"
    project.mkdir(exist_ok=True)
    paths = git(lean_checkout, "ls-tree", "-r", "--name-only", LEAN, "JustRHLean")
    paths = [name for name in paths.decode().splitlines() if name.endswith(".lean")]
    required = {"CheckPaper1.lean", "JustRHLean.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"}
    for name in sorted(set(paths) | required):
        target = project / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(git(lean_checkout, "show", f"{LEAN}:{name}"))
    return project


def author_audit(lean_checkout, project):
    raw_log = git(lean_checkout, "show", f"{AUDIT_REVISION}:{AUDIT_LOG}")
    log = raw_log.decode("utf-8")
    exits = re.findall(r"^Audit exit code: (\d+)$", log, flags=re.MULTILINE)
    if LEAN not in log.splitlines() or exits != ["0"]:
        raise ValueError("The author audit does not report a successful check at the pinned Lean revision")
    checker = (project / "CheckPaper1.lean").read_bytes()
    declarations = re.findall(r"^#print axioms (JustRH\.\w+)$", checker.decode(), flags=re.MULTILINE)
    if not declarations or len(declarations) != len(set(declarations)):
        raise ValueError("Expected distinct declaration names in the pinned audit checker")
    repo = "https://github.com/jimjamzola/JustRH-Lean/blob"
    return {
        "kind": "author-reported",
        "checked_revision": LEAN,
        "exit_code": int(exits[0]),
        "command": "lake env lean CheckPaper1.lean",
        "procedure": "Incremental laptop build recovery",
        "log_url": f"{repo}/{AUDIT_REVISION}/{AUDIT_LOG}",
        "log_sha256": hashlib.sha256(raw_log).hexdigest(),
        "checker_url": f"{repo}/{LEAN}/CheckPaper1.lean",
        "checker_sha256": hashlib.sha256(checker).hexdigest(),
        "declarations": declarations,
    }


def written_references(decl, resolver, indexer, dependencies, lines):
    """Retain direct written tokens using the pinned indexer's name and binder rules."""
    tokens, first, last = decl["_tokens"]
    indexer._local_binders(tokens, first, last, decl["_bound"])
    reviewed = dict(REVIEWED_REFERENCES.get(decl["name"], {}))
    found = []
    header_end = decl["header_offsets"][1]
    for i in range(first, last):
        kind, spelling, offset, line, column, _ = tokens[i]
        if kind != indexer.IDENT or spelling in indexer.RESERVED:
            continue
        if i + 1 < last and tokens[i + 1][1] == ":=" and "." not in spelling:
            continue
        name = reviewed.pop((line, column), None)
        basis = "reviewed-source" if name is not None else "source-index"
        if name is None:
            resolved = resolver.resolve(spelling, decl)
            if len(resolved) != 1 or resolved[0] is decl:
                continue
            name = resolved[0]["name"]
        if spelling.removeprefix("_root_.") not in (name, name.rsplit(".", 1)[-1]):
            if basis == "reviewed-source":
                raise ValueError(f"{decl['name']}: expected {name} at {line}:{column}")
            continue
        if name not in dependencies:
            continue
        # JavaScript slices and the RH reader both use UTF-16 code units.
        start = len(lines[line - 1][:column].encode("utf-16-le")) // 2
        size = len(spelling.encode("utf-16-le")) // 2
        part = "proof" if decl["kind"] in {"theorem", "lemma"} and offset >= header_end else "statement"
        found.append({
            "name": name, "line": line, "start": start, "end": start + size,
            "text": spelling, "part": part, "basis": basis,
        })
    if reviewed:
        raise ValueError(f"{decl['name']}: missing reviewed references at {sorted(reviewed)}")
    return found


def report(project, indexer, names):
    index = indexer.build_index(project)
    declarations = []
    sources = {}
    modules = index["modules"]
    # The public index drops token and scope state after resolving the graph.
    # Keep a parsed copy for occurrence positions in the same pinned files.
    parsed = [
        indexer.parse_module(module["source"], module["name"], include_header_offsets=True)
        for module in modules
    ]
    resolver = indexer._Resolver(parsed)
    for module, syntax in zip(modules, parsed, strict=True):
        selected = [decl for decl in module["declarations"] if decl["name"] in names]
        if not selected:
            continue
        sources[module["name"]] = module["sha256"]
        text = module["source"]
        lines = text.splitlines()
        syntax_by_name = {
            row["name"]: row
            for row in syntax["declarations"]
            if row["name"] in names and "header_offsets" in row
        }
        for decl in selected:
            name = decl["name"]
            parsed_decl = syntax_by_name[name]
            start, end = parsed_decl["header_offsets"]
            header = text[start:end]
            dependencies = names.intersection(decl["uses"])
            dependencies.update(REVIEWED_REFERENCES.get(name, {}).values())
            references = written_references(parsed_decl, resolver, indexer, dependencies, lines)
            tokens = {token[1] for token in indexer.tokenize(header)}
            statement = {
                dep for dep in dependencies
                if dep in tokens or dep.rsplit(".", 1)[-1] in tokens
            }
            if decl["kind"] not in {"theorem", "lemma"}:
                # A definition's body is part of what it says.
                statement = dependencies
            declarations.append({
                "name": name,
                "module": module["name"],
                "kind": decl["kind"],
                "line": decl["line"],
                "end_line": decl["end_line"],
                "type": header,
                "doc": decl["doc"],
                "axioms": [],  # Source text does not establish the axiom closure.
                "is_class": decl["kind"] == "class",
                "type_dependencies": sorted(statement),
                "value_dependencies": sorted(dependencies - statement),
                "structural_dependencies": [],
                "references": references,
            })
    found = {decl["name"] for decl in declarations}
    if found != names or len(found) != len(declarations):
        raise ValueError(f"Expected each named declaration exactly once. Missing: {sorted(names - found)}")
    return {
        "lean_version": index["toolchain"],
        "modules": sorted(sources),
        "declarations": declarations,
        "provenance": {
            "kind": "source-read",
            "text": "Named uses within the reader's selected declarations. Read from the pinned source, without elaborating or running Lean.",
            "revision": LEAN,
            "modules_sha256": sources,
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper_checkout", help="Local RH-Alpoge-Reconstruction Git checkout")
    parser.add_argument("lean_checkout", help="Local JustRH-Lean Git checkout")
    parser.add_argument("indexer_src", type=Path,
                        help="Lean Exposition's src directory. Run with its installed Python environment.")
    args = parser.parse_args()
    sys.path.insert(0, str(args.indexer_src.resolve()))
    from lean_exposition import lean_index

    links = json.loads((HERE / "links.json").read_text(encoding="utf-8"))
    project = source_inputs(args.paper_checkout, args.lean_checkout)
    data = report(project, lean_index, set(links["plain"]))
    audit = author_audit(args.lean_checkout, project)
    missing = set(audit["declarations"]) - links["fidelity"].keys()
    if missing:
        raise ValueError(f"Missing paper-to-Lean comparisons for the audited declarations: {sorted(missing)}")
    data["provenance"]["author_audit"] = audit
    out = HERE / "generated" / "lean.json"
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"{len(data['declarations'])} source-read declarations in {len(data['modules'])} modules")


if __name__ == "__main__":
    main()
