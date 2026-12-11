// The manuscript's argument as one drawing: each card a passage of the paper, each line a
// relation the paper states between two passages. A solid line is a proof step (`supports`),
// a dashed line a premise (`assumes`), a dotted line a citation (`cites`). The open premise
// is marked on its card. A card opens its passage in the PDF; a line opens the passage whose
// words support it. The drawing follows the reading: the passage at the reading line is
// outlined.
//
// The drawing is the whole proof map of the Graph view (map/ArgumentTree.tsx, Lean Exposition's
// engine with its fitted overview): every card shows its printed name over its short title and a
// bar of its topic's colour. Only a spanning tree is drawn, each passage under one passage that
// uses it (a proof step where there is one), as thin solid lines. The other relations show when a
// card is pointed at or chosen: its related cards light, the rest recede, and a few thin curves
// join it to them.

import { memo, useCallback, useEffect, useMemo, useRef, useState } from "react";
import type { Edition, NumberedPdfItem, PaperArgument } from "../app/edition";
import { toneVar, topicsOf } from "../app/topics";
import { shellOf } from "../app/shell";
import { ArgumentTree, type Insets, type MapViewHandle } from "../map/ArgumentTree";
import type { ArgEdge, ArgGraph, ArgNode, LinkKind, Origin } from "../model/graph";
import "./argument-map.css";

type Relation = PaperArgument["edges"][number];
type Kind = Relation["kind"];

/** The top of the drawing: the paper, over the passages nothing else in the argument uses. */
const ROOT = "∅argument";
const INSETS: Insets = { top: 14, right: 12, bottom: 52, left: 12 };
/** The trial tile the fitted drawing starts from (Lean Exposition's PANE_TILE_W and _H). */
const TILE_W = 164;
const TILE_H = 76;
/** The smallest title, in screen pixels, the drawing opens at (Will's rule: never zoomed out below readable card text). */
const READ_FLOOR_PX = 12;
const VERB: Record<Kind, string> = { supports: "uses", assumes: "assumes", cites: "cites" };
/**
 * The engine draws three kinds of line: a proof step as its own `supports`, and a premise and a
 * citation in the line kinds argument-map.css styles as dashes and dots. The engine's `assumes`
 * is a premise tag rather than a line, so a premise travels as `lean_type_dependency` here.
 */
const LINE: Record<Kind, LinkKind> = { supports: "supports", assumes: "lean_type_dependency", cites: "formalizes" };
const PAPER: Origin = { family: "paper", label: "The paper", slot: 1, place: null, locator: null, url: null };

/** The printed name of the numbered item a passage states, when it states one. */
function itemOf(index: NumberedPdfItem[] | undefined, passage: string): NumberedPdfItem | undefined {
  return index?.find((n) => n.lean_link?.passage === passage && n.lean_link.relation === "direct" && n.kind !== "section" && n.kind !== "subsection" && n.kind !== "subsubsection");
}

interface Card {
  kicker: string;
  /** The card's short title, and the passage's whole title for its hover title. */
  title: string;
  full: string;
  open: boolean;
}

function argumentGraph(edition: Edition, arg: PaperArgument): { graph: ArgGraph; cards: Map<string, Card>; rels: Map<string, Relation>; tree: Set<string> } {
  const passages = new Map(edition.passages.map((p) => [p.id, p]));
  const cards = new Map<string, Card>();
  const nodes = new Map<string, ArgNode>();
  const blank = { papers: {}, region: ROOT, passedExtraction: true, status: "external" as const, origin: PAPER };
  nodes.set(ROOT, { ...blank, id: ROOT, ref: ROOT, kind: "goal", kindLabel: "The paper", label: edition.paper.title });
  for (const n of arg.nodes) {
    const item = itemOf(edition.numbered_index, n.id);
    const p = passages.get(n.id);
    const open = n.status === "open";
    // A title that begins with the printed name ("Hypothesis 6.1 · …") keeps the rest.
    const label = item?.label ?? (p ? `§${p.section}, page ${p.page}` : "");
    const full = item && n.title.startsWith(item.label) ? n.title.slice(item.label.length).replace(/^\s*·\s*/, "") : n.title;
    const title = n.short ?? full;
    cards.set(n.id, { kicker: label, title, full, open });
    nodes.set(n.id, { ...blank, id: n.id, ref: n.id, kind: "claim", label: title });
  }
  // Every relation, by key; the tree draws one per passage.
  const rels = new Map<string, Relation>();
  for (const e of arg.edges) {
    if (!nodes.has(e.from) || !nodes.has(e.to) || e.from === e.to) continue;
    const key = `${e.from}→${e.to}→${e.kind}`;
    if (!rels.has(key)) rels.set(key, e);
  }
  // One parent per passage: reached first through proof steps from the passages nothing uses,
  // then through premises and citations; whatever is left hangs from the paper itself.
  const used = new Set([...rels.values()].map((e) => e.to));
  const unused = arg.nodes.map((n) => n.id).filter((id) => !used.has(id));
  // The claims first among the passages nothing uses, so the main result opens the tree.
  const tops = [...arg.roots.filter((id) => unused.includes(id)), ...unused];
  const parent = new Map<string, Relation | null>();
  for (const id of tops) if (!parent.has(id)) parent.set(id, null);
  for (const kinds of [["supports"], ["supports", "assumes", "cites"]] as Kind[][]) {
    const queue = [...parent.keys()];
    while (queue.length) {
      const at = queue.shift()!;
      for (const e of rels.values()) {
        if (e.from !== at || parent.has(e.to) || !kinds.includes(e.kind)) continue;
        parent.set(e.to, e);
        queue.push(e.to);
      }
    }
  }
  const edges: ArgEdge[] = [];
  const tree = new Set<string>();
  for (const n of arg.nodes) {
    const e = parent.get(n.id);
    if (e) {
      const key = `${e.from}→${e.to}→${e.kind}`;
      tree.add(key);
      edges.push({ key, from: e.from, to: e.to, kind: LINE[e.kind], linkIds: [key], scoped: false, semanticClass: LINE[e.kind] });
    } else edges.push({ key: `${ROOT}→${n.id}→supports`, from: ROOT, to: n.id, kind: "supports", linkIds: [], scoped: false, semanticClass: "supports" });
  }
  const out = new Map<string, ArgEdge[]>([...nodes.keys()].map((id) => [id, []]));
  const into = new Map<string, ArgEdge[]>([...nodes.keys()].map((id) => [id, []]));
  for (const e of edges) {
    out.get(e.from)!.push(e);
    into.get(e.to)!.push(e);
  }
  const members = [...nodes.keys()];
  const graph: ArgGraph = {
    origins: [{ family: "paper", label: "The paper", slot: 1, count: arg.nodes.length }],
    cites: [],
    nodes,
    order: members,
    edges,
    out,
    in: into,
    regions: [{ id: ROOT, title: edition.paper.title, goal: ROOT, members }],
    regionOf: new Map(members.map((id) => [id, ROOT])),
    goals: [ROOT],
    cyclic: new Set(),
    boundaries: new Map(),
  };
  return { graph, cards, rels, tree };
}

interface Props {
  edition: Edition;
  argument: PaperArgument;
  /** The passage carrying the highlighter, which the drawing follows. */
  focus: string | null;
  /** A card: its passage in the PDF. */
  onPassage(id: string): void;
  /** A line: the passage whose words support it. */
  onRelation(rel: Relation): void;
}

export const ArgumentMap = memo(function ArgumentMap({ edition, argument, focus, onPassage, onRelation }: Props) {
  const tree = useRef<MapViewHandle>(null);
  const [chosen, setChosen] = useState<string | null>(null);
  const { graph, cards, rels, tree: treeKeys } = useMemo(() => argumentGraph(edition, argument), [edition, argument]);
  const canvas = useRef<HTMLDivElement>(null);
  // How many cards a row holds at a readable size in this pane, and each card's row: under its
  // parent, in the first row below it with room, so a wide family steps down instead of crowding.
  const [perRow, setPerRow] = useState(0);
  const [held, setHeld] = useState(false);
  useEffect(() => {
    const box = canvas.current;
    if (!box) return;
    const read = () => setPerRow(Math.max(3, Math.min(10, Math.floor((box.clientWidth - 24) / 120))));
    read();
    const sizes = new ResizeObserver(read);
    sizes.observe(box);
    return () => sizes.disconnect();
  }, []);
  const ranks = useMemo(() => {
    if (!perRow) return undefined;
    const kids = new Map<string, string[]>();
    for (const e of graph.edges) kids.set(e.from, [...(kids.get(e.from) ?? []), e.to]);
    const out = new Map<string, number>([[ROOT, 0]]);
    const count = new Map<number, number>();
    const queue = [ROOT];
    while (queue.length) {
      const at = queue.shift()!;
      for (const child of kids.get(at) ?? []) {
        if (out.has(child)) continue;
        let r = out.get(at)! + 1;
        while ((count.get(r) ?? 0) >= perRow) r++;
        out.set(child, r);
        count.set(r, (count.get(r) ?? 0) + 1);
        queue.push(child);
      }
    }
    return out;
  }, [graph, perRow]);
  const [hover, setHover] = useState<string | null>(null);
  const [picked, setPicked] = useState<string | null>(null);
  const [curves, setCurves] = useState<{ key: string; d: string; kind: Kind }[]>([]);
  // The card pointed at, else the card chosen: its relations light, and the ones off the tree are drawn.
  const active = hover && cards.has(hover) ? hover : picked;
  const touching = useMemo(() => (active ? [...rels.entries()].filter(([, e]) => e.from === active || e.to === active) : []), [active, rels]);
  const preview = useMemo(() => (active ? new Set([active, ...touching.flatMap(([, e]) => [e.from, e.to])]) : null), [active, touching]);
  useEffect(() => {
    const box = canvas.current;
    const world = box?.querySelector<HTMLElement>(".tree__world");
    const off = touching.filter(([key]) => !treeKeys.has(key)).slice(0, 8);
    if (!box || !world || !off.length) {
      setCurves((c) => (c.length ? [] : c));
      return;
    }
    const draw = () => {
      const at = box.getBoundingClientRect();
      const rect = (id: string) => box.querySelector(`.card[data-record="${CSS.escape(id)}"]`)?.getBoundingClientRect();
      const out: { key: string; d: string; kind: Kind }[] = [];
      for (const [key, e] of off) {
        const a = rect(e.from);
        const b = rect(e.to);
        if (!a || !b) continue;
        // From the using card's side nearest the ingredient to the ingredient's, bowed out to the side.
        const right = b.left + b.width / 2 >= a.left + a.width / 2;
        const x1 = (right ? a.right : a.left) - at.left;
        const y1 = a.top + a.height / 2 - at.top;
        const x2 = (right ? b.right : b.left) - at.left;
        const y2 = b.top + b.height / 2 - at.top;
        const bow = (right ? 1 : -1) * Math.max(28, Math.abs(y2 - y1) * 0.35);
        out.push({ key, kind: e.kind, d: `M${x1},${y1} C${x1 + bow},${y1} ${x2 + bow},${y2} ${x2},${y2}` });
      }
      setCurves(out);
    };
    draw();
    const camera = new MutationObserver(draw);
    camera.observe(world, { attributes: true, attributeFilter: ["style"] });
    return () => camera.disconnect();
  }, [touching, treeKeys]);
  const topics = useMemo(() => topicsOf(edition), [edition]);
  const toneOf = useCallback((id: string) => toneVar(topics?.ofPassage(id)), [topics]);
  const topicOf = useCallback((id: string) => topics?.ofPassage(id)?.name, [topics]);
  const kickerOf = useCallback((id: string) => cards.get(id)?.kicker || undefined, [cards]);
  const detailOf = useCallback((id: string) => {
    const c = cards.get(id);
    return c && (c.open ? `${c.full}. The paper leaves it open.` : c.full);
  }, [cards]);
  const markOf = useCallback((id: string) => (cards.get(id)?.open ? "open" : undefined), [cards]);
  const lit = useMemo(() => (focus && cards.has(focus) ? new Set([focus]) : null), [focus, cards]);
  // A passage chosen or followed: frame it and the passages it is related to, at the reading floor or above.
  useEffect(() => {
    if (!focus || !cards.has(focus)) return;
    const near = [...rels.values()].filter((e) => e.from === focus || e.to === focus).flatMap((e) => [e.from, e.to]);
    tree.current?.fitNodes(new Set([focus, ...near]));
  }, [focus, cards, rels]);

  const titleOf = useCallback((id: string) => {
    const c = cards.get(id);
    return c ? (c.kicker && !c.kicker.includes(",") ? c.kicker.replace(" · open", "") : c.title) : id;
  }, [cards]);
  const sentence = (rel: Relation) => `${titleOf(rel.from)} ${VERB[rel.kind]} ${titleOf(rel.to)}.`;
  const onSelect = useCallback((id: string | null) => {
    setPicked(id && cards.has(id) ? id : null);
    if (id && cards.has(id)) onPassage(id);
  }, [cards, onPassage]);
  const onEdgeSelect = useCallback((key: string | null) => {
    setChosen(key);
    const rel = key ? rels.get(key) : undefined;
    if (rel) onRelation(rel);
  }, [rels, onRelation]);
  const noTrace = useCallback(() => undefined, []);
  const chosenRel = chosen ? rels.get(chosen) ?? null : null;
  const openNode = argument.nodes.find((n) => n.status === "open");

  return (
    <section className="argmap" aria-label="The argument of the paper">
      <div className="argmap__canvas graph__canvas" data-results="" ref={canvas}>
        <ArgumentTree
          ref={tree}
          graph={graph}
          goal={ROOT}
          insets={INSETS}
          persist={false}
          mode="overview"
          fill
          plainTiles
          oneCardEach
          ranks={ranks}
          readFloorPx={READ_FLOOR_PX}
          onFloor={setHeld}
          toneOf={toneOf}
          topicOf={topicOf}
          kickerOf={kickerOf}
          detailOf={detailOf}
          markOf={markOf}
          bands={shellOf(edition.slug).calm}
          chain={shellOf(edition.slug).calm}
          rootLabel="The paper"
          tileWidth={TILE_W}
          tileHeight={TILE_H}
          litIds={lit}
          previewIds={preview}
          onHover={setHover}
          selectedEdge={chosen ?? undefined}
          onEdgeSelect={onEdgeSelect}
          onSelect={onSelect}
          onTrace={noTrace}
        />
        {curves.length > 0 && (
          <svg className="argmap__curves" aria-hidden="true">
            {curves.map((c) => <path key={c.key} d={c.d} className={`argmap__curve argmap__curve--${c.kind}`} />)}
          </svg>
        )}
        <div className="graph__map-tools argmap__tools" role="group" aria-label="Argument map controls">
          <button type="button" onClick={() => tree.current?.zoomBy(0.8)} aria-label="Zoom out">−</button>
          <button type="button" onClick={() => tree.current?.zoomBy(1.25)} aria-label="Zoom in">+</button>
          <button type="button" onClick={() => tree.current?.fitAll()} title="Fit the whole argument in view">Fit</button>
        </div>
      </div>
      <div className="argmap__foot">
        {chosenRel ? (
          <p>
            <b>{sentence(chosenRel)}</b> {chosenRel.why}{" "}
            <button type="button" onClick={() => onPassage(chosenRel.to)}>Go to {titleOf(chosenRel.to)}</button>
          </p>
        ) : (
          <p className="argmap__key">
            <span><i className="argmap__swatch argmap__swatch--supports" aria-hidden="true" />proof step</span>
            <span><i className="argmap__swatch argmap__swatch--assumes" aria-hidden="true" />premise</span>
            <span><i className="argmap__swatch argmap__swatch--cites" aria-hidden="true" />citation</span>
            {openNode && <span><i className="argmap__swatch argmap__swatch--open" aria-hidden="true" />open: {titleOf(openNode.id)}</span>}
            {held && <span className="argmap__hint">Drag to see the rest of the argument; Fit shows it all.</span>}
            <span className="argmap__source">Relations stated in the paper's text. Each passage hangs under one that uses it; point at a card for all of its relations.</span>
          </p>
        )}
      </div>
    </section>
  );
});
