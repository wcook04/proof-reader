// The manuscript's argument as one drawing: each card a passage of the paper, each line a
// relation the paper states between two passages. A solid line is a proof step (`supports`),
// a dashed line a premise (`assumes`), a dotted line a citation (`cites`). The open premise
// is marked on its card. A card opens its passage in the PDF; a line opens the passage whose
// words support it. The drawing follows the reading: the passage at the reading line is
// outlined, and the lines that passage supports are lit.
//
// Layout and connectors are the reader's own map engine (map/engine), used as the Physlib
// dependency map uses it (api/DependencyMap.tsx): the layered layout places a passage above
// the ingredients it uses, wraps a wide row to the pane, and the router draws every proof step
// into one bus under the card that uses it. Premises and citations run on their own.
// The camera is a pan and zoom canvas with the wheel gestures of the other graph canvases
// (proof/graphWheel.ts).

import { memo, useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState, type CSSProperties } from "react";
import type { Edition, NumberedPdfItem, PaperArgument } from "../app/edition";
import { layoutTree } from "../map/engine/layout";
import { polygonPath, roundedPath, route } from "../map/engine/router";
import { METRICS_COMPACT, type EngineEdge, type Rect } from "../map/engine/types";
import { sectionLabel } from "../model/fromEdition";
import { graphWheel } from "../proof/graphWheel";
import "./argument-map.css";

type Relation = PaperArgument["edges"][number];
type Kind = Relation["kind"];

const ROOT = "∅argument";
const CARD_W = 192;
const PAD_X = 11;
const METRICS = { ...METRICS_COMPACT, sepCard: 18, gapMin: 40, trackSp: 8, padTop: 18, padBottom: 12 };
/** The smallest scale at which a card's title reads at 11px or more. */
const READ_K = 0.8;
const MAX_K = 1.15;
const VERB: Record<Kind, string> = { supports: "uses", assumes: "assumes", cites: "cites" };

interface Card {
  id: string;
  kicker: string;
  title: string;
  open: boolean;
  h: number;
}

interface Drawn {
  cards: { card: Card; rect: Rect }[];
  lines: { key: string; rel: Relation; d: string; hit: string; head: string | null }[];
  stems: { parent: string; d: string; head: string; children: string[] }[];
  x0: number;
  y0: number;
  w: number;
  h: number;
}

let measureCtx: CanvasRenderingContext2D | null = null;
/** Lines a title takes in a card, measured in the card's own font. */
function lineCount(text: string, font: string, width: number): number {
  measureCtx ??= document.createElement("canvas").getContext("2d");
  const ctx = measureCtx;
  if (!ctx) return Math.ceil((text.length * 7.4) / width);
  ctx.font = font;
  let lines = 1;
  let line = "";
  for (const word of text.split(/\s+/)) {
    const next = line ? `${line} ${word}` : word;
    if (line && ctx.measureText(next).width > width) {
      lines += 1;
      line = word;
    } else line = next;
  }
  return lines;
}

/** The printed name of the numbered item a passage states, when it states one. */
function itemOf(index: NumberedPdfItem[] | undefined, passage: string): NumberedPdfItem | undefined {
  return index?.find((n) => n.lean_link?.passage === passage && n.lean_link.relation === "direct" && n.kind !== "section" && n.kind !== "subsection" && n.kind !== "subsubsection");
}

function cardsOf(edition: Edition, arg: PaperArgument): Card[] {
  const passages = new Map(edition.passages.map((p) => [p.id, p]));
  const titleFont = `600 14px ${getComputedStyle(document.documentElement).getPropertyValue("--font-sans") || "sans-serif"}`;
  return arg.nodes.map((n) => {
    const item = itemOf(edition.numbered_index, n.id);
    const p = passages.get(n.id);
    const open = n.status === "open";
    // A title that begins with the printed name ("Hypothesis 6.1 · …") keeps the rest.
    const label = item?.label ?? (p ? `${sectionLabel(p.section)}, page ${p.page}` : "");
    const title = item && n.title.startsWith(item.label) ? n.title.slice(item.label.length).replace(/^\s*·\s*/, "") : n.title;
    const kicker = open ? `${label} · open premise` : label;
    const lines = lineCount(title, titleFont, CARD_W - 2 * PAD_X - 2);
    return { id: n.id, kicker, title, open, h: Math.ceil(10 + 15 + 4 + lines * 18 + 10) };
  });
}

/** Ranks from the top: a passage nothing uses is on the first row, and every other passage one row below the lowest that uses it. */
function draw(arg: PaperArgument, cards: Card[], wrapWidth: number): Drawn {
  const ids = cards.map((c) => c.id);
  const known = new Set(ids);
  const rels = arg.edges.filter((e) => known.has(e.from) && known.has(e.to) && e.from !== e.to);
  // Break any cycle where a depth-first walk from the passages nothing uses meets it last.
  const out = new Map<string, Relation[]>(ids.map((id) => [id, []]));
  for (const e of rels) out.get(e.from)!.push(e);
  const used = new Set(rels.map((e) => e.to));
  const state = new Map<string, 1 | 2>();
  const kept: Relation[] = [];
  const visit = (id: string) => {
    state.set(id, 1);
    for (const e of out.get(id)!) {
      if (state.get(e.to) === 1) continue;
      kept.push(e);
      if (!state.has(e.to)) visit(e.to);
    }
    state.set(id, 2);
  };
  for (const id of [...arg.roots, ...ids.filter((id) => !used.has(id)), ...ids]) if (known.has(id) && !state.has(id)) visit(id);
  const keyOf = (e: Relation) => `${e.from}→${e.to}→${e.kind}`;
  const edges: EngineEdge[] = kept.map((e) => ({ key: keyOf(e), from: e.from, to: e.to, kind: e.kind === "supports" ? "supports" : "assumes" }));
  // Longest path down from the top row.
  const down = new Map<string, string[]>(ids.map((id) => [id, []]));
  for (const e of edges) down.get(e.from)!.push(e.to);
  const hasParent = new Set(edges.map((e) => e.to));
  const rank = new Map<string, number>([[ROOT, 0]]);
  const order: string[] = [];
  const seen = new Set<string>();
  const topo = (id: string) => {
    if (seen.has(id)) return;
    seen.add(id);
    for (const c of down.get(id)!) topo(c);
    order.push(id);
  };
  for (const id of ids) topo(id);
  order.reverse();
  for (const id of order) if (!hasParent.has(id)) rank.set(id, 1);
  for (const id of order) for (const c of down.get(id)!) rank.set(c, Math.max(rank.get(c) ?? 1, (rank.get(id) ?? 1) + 1));
  const byId = new Map(cards.map((c) => [c.id, c]));
  const size = (id: string) => (id === ROOT ? { w: 1, h: 1 } : { w: CARD_W, h: byId.get(id)!.h });
  const tops = ids.filter((id) => !hasParent.has(id)).map((id): EngineEdge => ({ key: `${ROOT}→${id}`, from: ROOT, to: id, kind: "supports" }));
  const { layout, plan } = layoutTree({ root: ROOT, nodes: [ROOT, ...ids], edges: [...tops, ...edges], size, metrics: METRICS, ranks: rank, wrapWidth });
  const routed = route(plan, { boxes: layout.boxes, dummyX: (key) => layout.dummies.get(key)!.x });
  const relOf = new Map(kept.map((e) => [keyOf(e), e]));
  const lines: Drawn["lines"] = [];
  for (const pe of plan.edges.values()) {
    if (pe.from === ROOT) continue;
    const re = routed.edges.get(pe.key);
    const rel = relOf.get(pe.key);
    if (!re || !rel) continue;
    const own = routed.heads.get(pe.key);
    lines.push({ key: pe.key, rel, d: roundedPath(re.points, METRICS.radius), hit: roundedPath(re.own.length > 1 ? re.own : re.points, 0), head: own ? polygonPath(own) : null });
  }
  const stems: Drawn["stems"] = [];
  for (const [parent, rb] of routed.buses) {
    if (parent === ROOT) continue;
    const children = [...plan.edges.values()].filter((pe) => pe.bus && pe.from === parent).map((pe) => pe.to);
    stems.push({ parent, d: roundedPath(rb.stem, METRICS.radius), head: polygonPath(rb.head), children });
  }
  const placed = ids.map((id) => ({ card: byId.get(id)!, rect: layout.boxes.get(id)! as Rect }));
  // The drawing's extent takes in every connector, not only the cards: a long line may run outside them.
  const pts = [...[...routed.edges.entries()].filter(([key]) => !key.startsWith(ROOT)).flatMap(([, re]) => re.points),
    ...[...routed.buses.entries()].filter(([parent]) => parent !== ROOT).flatMap(([, rb]) => rb.stem)];
  const xs = [...placed.flatMap((c) => [c.rect.x, c.rect.x + c.rect.w]), ...pts.map((q) => q.x)];
  const ys = [...placed.flatMap((c) => [c.rect.y, c.rect.y + c.rect.h]), ...pts.map((q) => q.y)];
  const pad = 6;
  const x0 = Math.min(...xs) - pad;
  const y0 = Math.min(...ys) - pad;
  return { cards: placed, lines, stems, x0, y0, w: Math.max(...xs) - x0 + pad, h: Math.max(...ys) - y0 + pad };
}

interface View {
  x: number;
  y: number;
  k: number;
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
  const box = useRef<HTMLDivElement>(null);
  const [pane, setPane] = useState({ w: 0, h: 0 });
  const [fonts, setFonts] = useState(0);
  const [view, setView] = useState<View | null>(null);
  const [hover, setHover] = useState<string | null>(null);
  const [chosen, setChosen] = useState<string | null>(null);
  const [tip, setTip] = useState<{ key: string; x: number; y: number } | null>(null);
  const moved = useRef(false);

  useLayoutEffect(() => {
    const el = box.current;
    if (!el) return;
    const read = () => setPane((was) => (was.w === el.clientWidth && was.h === el.clientHeight ? was : { w: el.clientWidth, h: el.clientHeight }));
    read();
    const observer = new ResizeObserver(read);
    observer.observe(el);
    return () => observer.disconnect();
  }, []);
  useEffect(() => {
    let live = true;
    void document.fonts?.ready.then(() => live && setFonts((n) => n + 1));
    return () => {
      live = false;
    };
  }, []);

  // A row wraps at the width the pane shows at the reading scale; rounded so a small resize keeps the drawing.
  const wrap = Math.max(CARD_W * 2 + METRICS.sepCard, Math.round(Math.max(0, pane.w - 24) / READ_K / 120) * 120);
  const cards = useMemo(() => (pane.w ? cardsOf(edition, argument) : []), [argument, edition, pane.w > 0, fonts]); // eslint-disable-line react-hooks/exhaustive-deps
  const drawn = useMemo(() => (cards.length ? draw(argument, cards, wrap) : null), [argument, cards, wrap]);

  const fitted = useCallback((): View | null => {
    if (!drawn || !pane.w || !pane.h) return null;
    const room = { w: pane.w - 24, h: pane.h - 56 };
    const whole = Math.min(MAX_K, room.w / drawn.w, room.h / drawn.h);
    const k = Math.max(Math.min(READ_K, room.w / drawn.w), whole);
    return { k, x: (pane.w - drawn.w * k) / 2, y: whole >= k - 1e-6 ? Math.max(12, (pane.h - 44 - drawn.h * k) / 2) : 12 };
  }, [drawn, pane]);

  // A new drawing or a new pane: fit it again, unless the reader has moved it.
  useLayoutEffect(() => {
    moved.current = false;
    setView(fitted());
  }, [fitted]);

  const cardRect = useCallback((id: string) => drawn?.cards.find((c) => c.card.id === id)?.rect ?? null, [drawn]);

  // Following: bring the passage being read into view when it is a card the camera does not show.
  useEffect(() => {
    if (!focus || !view || !drawn) return;
    const r = cardRect(focus);
    if (!r) return;
    const left = view.x + (r.x - drawn.x0) * view.k;
    const top = view.y + (r.y - drawn.y0) * view.k;
    const inside = left >= 0 && top >= 0 && left + r.w * view.k <= pane.w && top + r.h * view.k <= pane.h - 40;
    if (inside) return;
    setView({ ...view, x: pane.w / 2 - (r.x - drawn.x0 + r.w / 2) * view.k, y: (pane.h - 40) / 2 - (r.y - drawn.y0 + r.h / 2) * view.k });
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [focus, drawn]);

  // Wheel and drag move the camera, as on the other graph canvases.
  useEffect(() => {
    const el = box.current;
    if (!el) return;
    const onWheel = (event: WheelEvent) => {
      event.preventDefault();
      moved.current = true;
      const step = graphWheel(event, el);
      const at = el.getBoundingClientRect();
      setView((v) => {
        if (!v) return v;
        if ("panX" in step) return { ...v, x: v.x + step.panX };
        const k = Math.max(0.25, Math.min(2.5, v.k * step.zoom));
        const px = event.clientX - at.left;
        const py = event.clientY - at.top;
        return { k, x: px - ((px - v.x) * k) / v.k, y: py - ((py - v.y) * k) / v.k };
      });
    };
    el.addEventListener("wheel", onWheel, { passive: false });
    return () => el.removeEventListener("wheel", onWheel);
  }, []);
  const drag = useRef<{ x: number; y: number; vx: number; vy: number; far: boolean } | null>(null);
  const onPointerDown = (event: React.PointerEvent<HTMLDivElement>) => {
    if (event.button !== 0 || !view || (event.target as Element).closest("button, a")) return;
    drag.current = { x: event.clientX, y: event.clientY, vx: view.x, vy: view.y, far: false };
  };
  const onPointerMove = (event: React.PointerEvent<HTMLDivElement>) => {
    const d = drag.current;
    if (!d) return;
    const dx = event.clientX - d.x;
    const dy = event.clientY - d.y;
    if (!d.far && Math.hypot(dx, dy) < 4) return;
    if (!d.far) event.currentTarget.setPointerCapture(event.pointerId);
    d.far = true;
    moved.current = true;
    setTip(null);
    setView((v) => (v ? { ...v, x: d.vx + dx, y: d.vy + dy } : v));
  };
  const onPointerUp = () => {
    const d = drag.current;
    drag.current = null;
    if (d?.far) {
      // A drag is not a click on what it started over.
      const stop = (e: Event) => {
        e.stopPropagation();
        e.preventDefault();
      };
      window.addEventListener("click", stop, { capture: true, once: true });
      window.setTimeout(() => window.removeEventListener("click", stop, { capture: true }), 0);
    }
  };
  const zoomBy = (f: number) => setView((v) => {
    if (!v) return v;
    moved.current = true;
    const k = Math.max(0.25, Math.min(2.5, v.k * f));
    const cx = pane.w / 2;
    const cy = (pane.h - 40) / 2;
    return { k, x: cx - ((cx - v.x) * k) / v.k, y: cy - ((cy - v.y) * k) / v.k };
  });

  const titleOf = useCallback((id: string) => {
    const c = drawn?.cards.find((x) => x.card.id === id)?.card;
    return c ? (c.kicker && !c.kicker.includes(",") ? c.kicker.replace(" · open premise", "") : c.title) : id;
  }, [drawn]);
  const sentence = (rel: Relation) => `${titleOf(rel.from)} ${VERB[rel.kind]} ${titleOf(rel.to)}.`;

  const lit = useMemo(() => {
    const keys = new Set<string>();
    if (!drawn) return keys;
    const at = hover ?? focus;
    for (const l of drawn.lines) {
      if (l.key === chosen || l.key === tip?.key) keys.add(l.key);
      if (at && (l.rel.because === at || l.rel.from === at || l.rel.to === at)) keys.add(l.key);
    }
    return keys;
  }, [chosen, drawn, focus, hover, tip]);
  const chosenRel = chosen ? drawn?.lines.find((l) => l.key === chosen)?.rel ?? null : null;
  const tipRel = tip ? drawn?.lines.find((l) => l.key === tip.key)?.rel ?? null : null;
  const openNode = argument.nodes.find((n) => n.status === "open");

  return (
    <section className="argmap" aria-label="The argument of the paper">
      <div className="argmap__canvas" ref={box} onPointerDown={onPointerDown} onPointerMove={onPointerMove} onPointerUp={onPointerUp} onPointerCancel={onPointerUp}
        onPointerLeave={() => setTip(null)}>
        {drawn && view && (
          <div className="argmap__world" style={{ width: drawn.w, height: drawn.h, transform: `translate(${view.x}px, ${view.y}px) scale(${view.k})`, "--argmap-k": view.k } as CSSProperties}>
            <svg className="argmap__lines" width={drawn.w} height={drawn.h} viewBox={`${drawn.x0} ${drawn.y0} ${drawn.w} ${drawn.h}`} role="group" aria-label="Relations stated in the paper">
              {drawn.stems.map((s) => (
                <g key={`stem-${s.parent}`} className={`argmap__line argmap__line--supports${s.children.some((c) => lit.has(`${s.parent}→${c}→supports`)) ? " is-lit" : ""}`} aria-hidden="true">
                  <path d={s.d} />
                  <path className="argmap__head" d={s.head} />
                </g>
              ))}
              {drawn.lines.map((l) => (
                <g key={l.key} className={`argmap__line argmap__line--${l.rel.kind}${lit.has(l.key) ? " is-lit" : ""}${chosen === l.key ? " is-chosen" : ""}`}>
                  <path d={l.d} />
                  {l.head && <path className="argmap__head" d={l.head} />}
                  <path className="argmap__hit" d={l.hit} tabIndex={0} role="button" aria-label={`${sentence(l.rel)} Open the passage that says so.`}
                    onPointerEnter={(e) => {
                      const at = box.current!.getBoundingClientRect();
                      setTip({ key: l.key, x: e.clientX - at.left, y: e.clientY - at.top });
                    }}
                    onPointerLeave={() => setTip((t) => (t?.key === l.key ? null : t))}
                    onFocus={() => setChosen(l.key)}
                    onClick={() => {
                      setChosen(l.key);
                      setTip(null);
                      onRelation(l.rel);
                    }}
                    onKeyDown={(e) => {
                      if (e.key !== "Enter" && e.key !== " ") return;
                      e.preventDefault();
                      setChosen(l.key);
                      onRelation(l.rel);
                    }} />
                </g>
              ))}
            </svg>
            {drawn.cards.map(({ card, rect }) => (
              <button key={card.id} type="button"
                className={`argmap__card${card.open ? " is-open" : ""}${card.id === focus ? " is-current" : ""}${hover === card.id ? " is-hover" : ""}`}
                style={{ left: rect.x - drawn.x0, top: rect.y - drawn.y0, width: rect.w, height: rect.h }}
                onPointerEnter={() => setHover(card.id)} onPointerLeave={() => setHover(null)}
                onClick={() => onPassage(card.id)}>
                {card.kicker && <span className="argmap__kicker">{card.kicker}</span>}
                <span className="argmap__title">{card.title}</span>
              </button>
            ))}
          </div>
        )}
        {tip && tipRel && (
          <p className="argmap__tip" role="tooltip" style={{ left: Math.min(tip.x + 14, Math.max(8, pane.w - 330)), top: Math.max(8, tip.y - 12) }}>
            <b>{sentence(tipRel)}</b> {tipRel.why}
          </p>
        )}
        <div className="graph__map-tools argmap__tools" role="group" aria-label="Argument map controls">
          <button type="button" onClick={() => zoomBy(0.8)} aria-label="Zoom out">−</button>
          <button type="button" onClick={() => zoomBy(1.25)} aria-label="Zoom in">+</button>
          <button type="button" onClick={() => {
            moved.current = false;
            setView(fitted());
          }} title="Fit the whole argument in view">Fit</button>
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
          </p>
        )}
      </div>
    </section>
  );
});
