// One paper's Lean as the graph the copied map engine draws. An edge runs from a
// declaration to something it refers to, as Lean reports it: a use in the statement
// or a use only in the proof or body, drawn differently as blueprints draw them.
// Types sit on a shelf below the map instead: nearly everything uses them, and drawn
// as cards they bury the shape of the proof.

import type { Declaration, Edition } from "../app/edition";
import type { ArgEdge, ArgGraph, ArgNode, LinkKind, Origin } from "./graph";

const origin = (family: string, label: string, slot: 0 | 1 | 2 | 3): Origin => ({ family, label, slot, place: null, locator: null, url: null });
const LEAN = origin("lean", "Lean", 3);
const PAPER = origin("paper", "The paper", 1);

const KIND_WORDS: Record<string, string> = {
  theorem: "Theorem",
  lemma: "Lemma",
  def: "Definition",
  abbrev: "Definition",
  instance: "Instance",
  axiom: "Axiom",
  opaque: "Definition",
};

export const isType = (d: Declaration) => ["inductive", "structure", "class"].includes(d.keyword);

/** The form a declaration takes on the map and in the lists. */
export function shapeOf(d: Declaration): "definition" | "theorem" | "axiom" {
  if (d.keyword === "axiom") return "axiom";
  return d.keyword === "theorem" || d.keyword === "lemma" ? "theorem" : "definition";
}

/** A section as a reader names it: "§3.3". */
export const sectionLabel = (label: string) => (/^(?:\d+|[A-Z])(?:\.\d+)*$/.test(label) ? `§${label}` : label);

/** One declaration as a map card. Types use it too where a view draws them (the neighbourhood). */
export function declarationNode(edition: Edition, d: Declaration, region: string): ArgNode {
  return {
    papers: {},
    region,
    passedExtraction: true,
    id: d.id,
    ref: d.id,
    kind: d.keyword === "axiom" ? "assumption" : "declaration",
    kindLabel: KIND_WORDS[d.keyword] ?? (isType(d) ? "Type" : d.keyword),
    label: d.plain,
    rawName: d.id,
    declaration: d.id,
    shape: shapeOf(d),
    leanFill: d.keyword === "axiom" ? undefined : edition.analytics.sorry.includes(d.id) ? "part" : "whole",
    status: d.keyword === "axiom" ? "axiom" : "kernel_checked",
    origin: LEAN,
  };
}

export function editionGraph(edition: Edition): ArgGraph {
  const goal = edition.claims[0]?.id ?? "";
  const drawn = edition.declarations.filter((d) => !isType(d));
  const nodes = new Map<string, ArgNode>();
  const blank = { papers: {}, region: goal, passedExtraction: true };
  for (const claim of edition.claims) {
    nodes.set(claim.id, { ...blank, id: claim.id, ref: claim.id, kind: "goal", kindLabel: "The paper's claim", label: claim.title, status: "external", origin: PAPER });
  }
  for (const d of drawn) nodes.set(d.id, declarationNode(edition, d, goal));
  const edges: ArgEdge[] = [];
  const add = (from: string, to: string, kind: LinkKind) =>
    edges.push({ key: `${from}→${to}→${kind}`, from, to, kind, linkIds: [`${from}→${to}`], scoped: false, semanticClass: kind });
  // A claim on a type (structure, inductive, class) has no drawn node to point at.
  for (const claim of edition.claims) for (const name of claim.lean) if (nodes.has(name)) add(claim.id, name, "formalizes");
  for (const d of drawn) {
    for (const to of d.uses_proof) if (nodes.has(to)) add(d.id, to, "supports");
    for (const to of d.uses_statement) if (nodes.has(to)) add(d.id, to, "lean_type_dependency");
  }

  const out = new Map<string, ArgEdge[]>();
  const into = new Map<string, ArgEdge[]>();
  for (const id of nodes.keys()) {
    out.set(id, []);
    into.set(id, []);
  }
  for (const edge of edges) {
    out.get(edge.from)!.push(edge);
    into.get(edge.to)!.push(edge);
  }
  const members = [...nodes.keys()];
  return {
    origins: [
      { family: "paper", label: "The paper", slot: 1, count: edition.claims.length },
      { family: "lean", label: "Lean", slot: 3, count: drawn.length },
    ],
    cites: [],
    nodes,
    order: members,
    edges,
    out,
    in: into,
    regions: [{ id: goal, title: edition.claims[0]?.title ?? "", goal, members }],
    regionOf: new Map(members.map((id) => [id, goal])),
    goals: edition.claims.map((c) => c.id),
    cyclic: new Set(),
    boundaries: new Map(),
  };
}

/**
 * The paper's numbered results as one map, for an edition whose declarations carry the printed
 * name of the result they state ("Lemma 2.7"): a card for each numbered result under the main
 * claim, as Lean Exposition's whole proof map draws a paper's results. A line joins two results
 * when the upper one's Lean uses the lower one, directly or through Lean helpers that state no
 * numbered result; it is a statement use when the lower result is named in the upper one's
 * statement, else a proof use. Null when the edition records no printed names.
 */
export function paperResultsGraph(edition: Edition): ArgGraph | null {
  const goal = edition.claims[0]?.id ?? "";
  const byId = new Map(edition.declarations.map((d) => [d.id, d]));
  // The paper's results, as the whole proof map of Lean Exposition draws them: theorems, lemmas and
  // the hypotheses the paper numbers. A numbered equation that is a Lean definition is an object the
  // results are about, used by nearly all of them; it stays in the drawing around each step instead.
  const printed = edition.declarations.filter((d) => d.printed && !isType(d) && (shapeOf(d) === "theorem" || !d.printed.startsWith("Equation")));
  if (!goal || printed.length < 2) return null;
  const isPrinted = new Set(printed.map((d) => d.id));
  const nodes = new Map<string, ArgNode>();
  const claim = edition.claims[0];
  nodes.set(claim.id, { papers: {}, region: goal, passedExtraction: true, id: claim.id, ref: claim.id, kind: "goal", kindLabel: "The paper's claim", label: claim.title, status: "external", origin: PAPER });
  for (const d of printed) nodes.set(d.id, { ...declarationNode(edition, d, goal), label: d.short ?? d.plain });
  const edges: ArgEdge[] = [];
  const add = (from: string, to: string, kind: LinkKind) =>
    edges.push({ key: `${from}→${to}→${kind}`, from, to, kind, linkIds: [`${from}→${to}`], scoped: false, semanticClass: kind });
  for (const name of claim.lean) if (nodes.has(name)) add(claim.id, name, "formalizes");
  for (const d of printed) {
    const reached = new Set<string>();
    const seen = new Set<string>();
    const stack = [...d.uses];
    while (stack.length) {
      const name = stack.pop()!;
      if (seen.has(name) || name === d.id) continue;
      seen.add(name);
      if (isPrinted.has(name)) {
        reached.add(name);
        continue;
      }
      const helper = byId.get(name);
      if (helper) stack.push(...helper.uses);
    }
    for (const to of [...reached].sort()) add(d.id, to, d.uses_statement.includes(to) ? "lean_type_dependency" : "supports");
  }
  const out = new Map<string, ArgEdge[]>();
  const into = new Map<string, ArgEdge[]>();
  for (const id of nodes.keys()) {
    out.set(id, []);
    into.set(id, []);
  }
  for (const edge of edges) {
    out.get(edge.from)!.push(edge);
    into.get(edge.to)!.push(edge);
  }
  const members = [...nodes.keys()];
  return {
    origins: [
      { family: "paper", label: "The paper", slot: 1, count: 1 },
      { family: "lean", label: "Lean", slot: 3, count: printed.length },
    ],
    cites: [],
    nodes,
    order: members,
    edges,
    out,
    in: into,
    regions: [{ id: goal, title: claim.title, goal, members }],
    regionOf: new Map(members.map((id) => [id, goal])),
    goals: [goal],
    cyclic: new Set(),
    boundaries: new Map(),
  };
}
