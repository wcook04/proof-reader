// The Graph view's drawing. By default it is the focus graph of docs/graph-pane.md: the
// statement in hand in the middle, what uses it above, what it uses below, every
// neighbour drawn with its line. The whole proof, as Lean Exposition's map draws it, is
// one button away in the same place. Under 600 pixels of width the drawing folds to one line.

import { memo, useCallback, useEffect, useImperativeHandle, useMemo, useRef, useState, type ReactNode, type Ref } from "react";
import type { Edition } from "../app/edition";
import { shellOf } from "../app/shell";
import { ArgumentTree, type Insets, type MapViewHandle } from "../map/ArgumentTree";
import type { MapScene } from "../map/canvas/scene";
import { reach } from "../map/treeModel";
import type { ArgGraph } from "../model/graph";
import { paperResultsGraph } from "../model/fromEdition";
import { toneVar, topicsOf } from "../app/topics";
import { FocusGraph, type FGCard } from "./FocusGraph";
import { focusData } from "./focusCards";
import "./graph-pane.css";

/** The most of the pane the dock above the map of results takes, and the least (ProofPage's MIN_LEAN_HEIGHT). */
const DOCK_SHARE = 0.27;
const DOCK_MIN = 144;
const INSETS: Insets = { top: 42, right: 12, bottom: 44, left: 12 };
/** Narrow tiles, so that at the 11px floor the proof fits half a laptop's window. */
const TILE_W = 134;
const TILE_H = 64;
/** The trial tile a fitted map of the paper's results starts from (Lean Exposition's PANE_TILE_W and _H). */
const RESULT_TILE_W = 164;
const RESULT_TILE_H = 76;
/** On a screen narrower than this the drawing folds to one line. */
const FOLD_BELOW = 600;

const tileHeight = (title: string, width: number, raw = "") => {
  // Proof Reader: the map keeps its type a constant size on screen, so at the reading floor
  // (k = 0.85) a 13px title is about 15px of the drawing and a 10.5px name about 12px. The
  // tile is sized for the whole title and the whole Lean name at that floor: neither is cut.
  const room = width - 2 * 9.5;
  const perLine = Math.max(6, Math.floor(room / 8.2));
  let lines = 1;
  let used = 0;
  for (const w of title.split(/\s+/)) {
    if (used && used + 1 + w.length > perLine) {
      lines += 1;
      used = w.length;
    } else used += (used ? 1 : 0) + w.length;
    while (used > perLine) {
      lines += 1;
      used -= perLine;
    }
  }
  const rawLines = raw ? Math.max(1, Math.ceil((raw.length * 7.6) / room)) : 0;
  return Math.ceil(22 + lines * 19 + (rawLines ? 6 + rawLines * 15 : 0) + 4);
};

export interface MapPaneHandle {
  /** The whole map's camera, when the whole map is open. */
  scene(): MapScene | null;
  paused(): boolean;
  restore(scene: MapScene | null, paused: boolean): void;
}

interface Props {
  ref?: Ref<MapPaneHandle>;
  edition: Edition;
  /** The whole proof, for the whole map. */
  graph: ArgGraph;
  /** The declarations in the middle: the statement in hand or under the reading line. */
  subjects: readonly string[];
  autoOverview?: boolean;
  /** Lit from the paper: the sentence or name under the pointer. */
  pointed: ReadonlySet<string> | null;
  /** The card previewed in the dock, if it is not the subject. */
  held: string | null;
  /** The index of the passage being read, to mark what was read and what is stated later. */
  position: number;
  /** One line over the drawing, when the drawing is not the paragraph's own. */
  label?: ReactNode;
  onSubject(id: string): void;
  onHover(id: string | null): void;
  availableHeight: number;
  onFitHeight(height: number, grow?: number): void;
}

export const MapPane = memo(function MapPane({ ref, edition, graph, subjects, autoOverview, pointed, held, position, label, onSubject, onHover, availableHeight, onFitHeight }: Props) {
  const data = useMemo(() => focusData(edition), [edition]);
  // An edition with topics and printed result names draws its whole map as Lean Exposition does:
  // the paper's numbered results, coloured by topic, each with its printed name over a plain title.
  const results = useMemo(() => (edition.topics ? paperResultsGraph(edition) : null), [edition]);
  const topics = useMemo(() => topicsOf(edition), [edition]);
  const declById = useMemo(() => new Map(edition.declarations.map((d) => [d.id, d])), [edition]);
  const toneOf = useCallback((id: string) => toneVar(topics?.ofDecl(id)), [topics]);
  const topicOf = useCallback((id: string) => topics?.ofDecl(id)?.name, [topics]);
  const kickerOf = useCallback((id: string) => {
    const d = declById.get(id);
    const printed = d?.printed;
    // A title that already begins with its printed name needs no second one.
    return printed && !(d.short ?? d.plain).toLowerCase().startsWith(printed.toLowerCase()) ? printed : undefined;
  }, [declById]);
  // Proof Reader, the calm shell: topic bands, and the main chain drawn down to the open premise.
  const calm = shellOf(edition.slug).calm;
  const openPrinted = useMemo(() => new Set((edition.numbered_index ?? []).filter((i) => i.status === "open").map((i) => i.label)), [edition]);
  const markOf = useCallback((id: string) => {
    const printed = declById.get(id)?.printed;
    return printed && openPrinted.has(printed) ? "open" : undefined;
  }, [declById, openPrinted]);
  /** The plain title, for a card's hover title beside its short one. */
  const detailOf = useCallback((id: string) => declById.get(id)?.plain, [declById]);
  const [wholeRequested, setWhole] = useState(false);
  const tree = useRef<MapViewHandle>(null);
  const [narrow, setNarrow] = useState(false);
  const [unfolded, setUnfolded] = useState(false);
  useEffect(() => {
    const media = window.matchMedia(`(max-width: ${FOLD_BELOW - 1}px)`);
    const change = () => setNarrow(media.matches);
    change();
    media.addEventListener("change", change);
    return () => media.removeEventListener("change", change);
  }, []);

  const subjectSet = useMemo(() => new Set(subjects), [subjects]);
  const card = useCallback((id: string): FGCard | undefined => {
    const c = data.card(id);
    if (!c) return undefined;
    const at = data.firstPassage.get(id);
    const seen = at === undefined || position < 0 || subjectSet.has(id) ? undefined : at < position ? "before" : at > position ? "later" : "here";
    return seen ? { ...c, seen } : c;
  }, [data, position, subjectSet]);
  const shown = useMemo(() => subjects.filter((id) => data.card(id)), [subjects, data]);
  const edges = useMemo(() => data.edges(shown), [data, shown]);
  const claim = edition.claims[0];
  const goal = claim?.id ?? "";
  const hasOverview = useMemo(() => !!goal && reach(graph, goal).size > 1, [graph, goal]);
  const fallback = shown.length > 0 && edges.length === 0 && hasOverview;
  const automaticOverview = autoOverview || fallback;
  const whole = automaticOverview || wholeRequested;
  const route = useMemo(() => data.route(shown), [data, shown]);
  // A label over the drawing already says this is a view of its own (Lean the paper does not
  // state, or the statement before an untied paragraph); a second line saying there is no
  // chain would cost the drawing its room.
  const routeNote = !data.main ? undefined : label && !route ? undefined : route && route.length === 0 ? "This is the main result." : route ? undefined : "No recorded chain of uses leads from this to the main result.";
  const lit = useMemo(() => (pointed ? [...pointed] : []), [pointed]);

  // Counts for the folded line.
  const counts = useMemo(() => {
    const ids = new Set(shown);
    const uses = new Set(edges.filter((e) => ids.has(e.from) && !ids.has(e.to)).map((e) => e.to));
    const users = new Set(edges.filter((e) => ids.has(e.to) && !ids.has(e.from)).map((e) => e.from));
    return { uses: uses.size, users: users.size };
  }, [edges, shown]);

  // The whole map's camera is what a history entry keeps.
  useImperativeHandle(ref, (): MapPaneHandle => ({
    scene: () => (whole ? tree.current?.getScene() ?? null : null),
    paused: () => false,
    restore: (scene) => {
      if (!scene) return;
      setWhole(true);
      window.setTimeout(() => tree.current?.restoreScene(scene), 80);
    },
  }), [whole]);

  const litIds = useMemo(() => (shown.length ? new Set(shown) : null), [shown]);
  const heightOf = useCallback((id: string) => Math.max(TILE_H, tileHeight(graph.nodes.get(id)?.label ?? "", TILE_W, graph.nodes.get(id)?.rawName ?? "")), [graph]);
  // A card on the whole map opens as the subject, back in the drawing around it.
  const chooseOnMap = useCallback((id: string | null) => {
    if (!id) return;
    const target = edition.claims.find((c) => c.id === id)?.lean[0] ?? id;
    if (!data.card(target)) return;
    setWhole(false);
    onSubject(target);
  }, [data, edition, onSubject]);
  const noTrace = useCallback(() => undefined, []);

  const folded = narrow && !unfolded;
  const switchHeight = narrow ? 34 : 0;
  const reportFitHeight = useCallback((height: number, grow?: number) => onFitHeight(height + switchHeight, grow === undefined ? undefined : grow + switchHeight), [onFitHeight, switchHeight]);
  // A fitted map fills whatever room it has, so it asks for all the room the dock above it can
  // spare (as Lean Exposition's whole proof map fills its pane), not for the height of a drawing
  // fitted to the width. The dock keeps its least height and scrolls.
  const fillsRoom = whole && !!results && !folded;
  // The dock above keeps whole lines: its height ends at the last line of its text that fits under
  // DOCK_SHARE of the pane (at least the dock's least height), so no sentence is cut by the divider.
  const section = useRef<HTMLElement>(null);
  useEffect(() => {
    const panes = section.current?.closest<HTMLElement>(".proof__panes");
    const lean = panes?.querySelector<HTMLElement>(".proof__lean");
    if (!fillsRoom || !panes || !lean) return;
    let frame = 0;
    let last = -1;
    const measure = () => {
      frame = 0;
      const body = lean.querySelector<HTMLElement>(".leaf__body");
      const divider = panes.querySelector<HTMLElement>(".proof__handle");
      if (!body) return;
      const chrome = lean.clientHeight - body.clientHeight + (divider?.offsetHeight ?? 0);
      const top = body.getBoundingClientRect().top - body.scrollTop;
      const cap = Math.max(DOCK_MIN, panes.clientHeight * DOCK_SHARE) - chrome;
      // Every line box of the dock's text, as distances from the top of its content.
      const range = document.createRange();
      range.selectNodeContents(body);
      const bottoms = [...range.getClientRects()].map((r) => r.bottom - top).filter((b) => b > 0).sort((a, b) => a - b);
      const fits = bottoms.filter((b) => b <= cap);
      const whole = Math.ceil((fits.length ? fits[fits.length - 1] : Math.min(cap, bottoms[0] ?? cap)) + 6);
      const graph = panes.clientHeight - chrome - whole;
      if (graph !== last) {
        last = graph;
        reportFitHeight(Math.max(1, graph));
      }
    };
    const soon = () => {
      if (!frame) frame = requestAnimationFrame(measure);
    };
    const sizes = new ResizeObserver(soon);
    sizes.observe(panes);
    const content = new MutationObserver(soon);
    content.observe(lean, { childList: true, subtree: true, characterData: true });
    measure();
    return () => {
      cancelAnimationFrame(frame);
      sizes.disconnect();
      content.disconnect();
    };
  }, [fillsRoom, reportFitHeight]);
  const first = shown[0] ? data.card(shown[0]) : undefined;
  const subjectWords = first ? (shown.length > 1 ? `${first.title} and ${shown.length - 1} more stated here` : first.title) : "Nothing is drawn here";

  return (
    <section ref={section} className="graph" data-folded={folded || undefined} data-narrow={narrow || undefined} data-whole={whole || undefined} aria-label="Graph of the Lean proof">
      {folded ? (
        <p className="graph__strip">
          <span className="graph__strip-subject">{subjectWords}</span>
          <span className="graph__strip-counts">This uses {counts.uses} · {counts.users} {counts.users === 1 ? "uses" : "use"} this</span>
          <button type="button" onClick={() => setUnfolded(true)}>Show the graph</button>
        </p>
      ) : whole ? (
        <div className="graph__canvas" data-results={results ? "" : undefined}>
          {results ? (
            <ArgumentTree
              ref={tree}
              graph={results}
              goal={goal}
              insets={INSETS}
              persist={false}
              mode="overview"
              fill
              plainTiles
              toneOf={toneOf}
              topicOf={topicOf}
              kickerOf={kickerOf}
              detailOf={detailOf}
              markOf={calm ? markOf : undefined}
              bands={calm}
              chain={calm}
              tileWidth={RESULT_TILE_W}
              tileHeight={RESULT_TILE_H}
              oneCardEach
              litIds={fallback ? null : litIds}
              previewIds={pointed}
              onSelect={chooseOnMap}
              onTrace={noTrace}
              onHover={onHover}
            />
          ) : (
          <ArgumentTree
            ref={tree}
            graph={graph}
            goal={goal}
            insets={INSETS}
            persist={false}
            mode="overview"
            tileWidth={TILE_W}
            tileHeight={TILE_H}
            tileHeightOf={heightOf}
            oneCardEach
            litIds={fallback ? null : litIds}
            previewIds={pointed}
            rootExcerpt={<span>{claim?.title}</span>}
            onSelect={chooseOnMap}
            onTrace={noTrace}
            onHover={onHover}
            onFitHeight={reportFitHeight}
          />
          )}
          {results && (
            <p className="graph__legend">
              <span><i className="graph__swatch" aria-hidden="true" />used in a proof</span>
              <span><i className="graph__swatch graph__swatch--statement" aria-hidden="true" />used in a statement</span>
              <span>Uses read from the Lean source, directly or through unnumbered lemmas.</span>
            </p>
          )}
          <div className="graph__map-tools" role="group" aria-label="Whole proof map controls">
            <button type="button" onClick={() => tree.current?.zoomBy(0.8)} aria-label="Zoom out">−</button>
            <button type="button" onClick={() => tree.current?.zoomBy(1.25)} aria-label="Zoom in">+</button>
            <button type="button" onClick={() => tree.current?.fitAll()} title="Fit the whole proof map in view">Fit</button>
          </div>
        </div>
      ) : (
        <FocusGraph
          subjects={shown}
          card={card}
          edges={edges}
          route={route}
          routeNote={routeNote}
          label={label}
          lit={lit}
          held={held}
          onSubject={onSubject}
          onHover={onHover}
          availableHeight={availableHeight - switchHeight}
          onFitHeight={reportFitHeight}
        />
      )}
      {!folded && (
        <div className="graph__switch">
          {!automaticOverview && <button type="button" onClick={() => setWhole((w) => !w)}>{whole ? "Around this step" : "Whole proof map"}</button>}
          {narrow && <button type="button" onClick={() => { setWhole(false); setUnfolded(false); }}>Fold the graph</button>}
        </div>
      )}
    </section>
  );
});
