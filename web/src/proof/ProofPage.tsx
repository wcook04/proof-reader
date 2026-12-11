// The right-hand page has two views behind one toggle, Graph and Lean, as docs/graph-pane.md
// describes. Each fills the page. The Graph view shows the annotation and Lean above the drawing.
// The divider saves the split. The Lean view gives the same subject the full pane.
// A caption says what the page is following. Adapted from Lean Exposition's docked record sheet.

import { ModeToggle, type PaneMode } from "./ModeToggle";
import type { PaneView } from "../app/history";
import { memo, useCallback, useLayoutEffect, useRef, useState, type ReactNode } from "react";

// The key changes when the layout does, so a layout saved under the old one does not apply.
const KEY = "proof-reader-pane-5";
/** The drawing takes up to this much of the pane before the reader moves the divider. */
const OPENING = 0.7;
const GRAPH_MIN = 0.15;
const MIN_LEAN_HEIGHT = 144;
/** The most of the pane a drawing grows into from spare room, beyond the height it needs. */
const GROW_MAX = 0.6;
const GRAPH_MAX = 0.85;
const pull = (value: number) => Math.max(GRAPH_MIN, Math.min(GRAPH_MAX, value));

export interface Layout {
  /** Whether the right page is open where it can be closed. */
  graph: boolean;
  /** The Lean view; otherwise the Graph view. */
  lean: boolean;
  /** In the Graph view, the drawing's share of the page below the dock. */
  dock: number;
  dockManual?: boolean;
}

export function readLayout(): Layout {
  const fallback = { graph: true, lean: false, dock: OPENING };
  try {
    const stored = JSON.parse(localStorage.getItem(KEY) ?? "null") as Partial<Layout> | null;
    if (!stored) return fallback;
    // Closing the right page lasts only for this visit.
    const dock = pull(stored.dock ?? OPENING);
    return { graph: true, lean: stored.lean ?? false, dock, dockManual: stored.dockManual ?? dock !== OPENING };
  } catch {
    return fallback;
  }
}

export function saveLayout(layout: Layout) {
  try {
    const { lean, dock, dockManual } = layout;
    localStorage.setItem(KEY, JSON.stringify({ lean, dock, dockManual }));
  } catch {
    /* storage unavailable: the choice lasts until the page closes */
  }
}

interface Props {
  caption: ReactNode;
  /** One line under the Lean view: what is under the pointer. */
  reading: ReactNode;
  graph(availableHeight: number, onFitHeight: (height: number, grow?: number) => void): ReactNode;
  lean: ReactNode;
  leanOpen: boolean;
  /** No graph: the page is the Lean alone, with no toggle and no handle. */
  plain?: boolean;
  onMode(mode: PaneMode): void;
  layout: Layout;
  onLayout(next: Layout): void;
  /** The page can be closed: on demand under 1280px, and in the Graph view above it. */
  onClose?(): void;
  /** A whole-paper view on show in place of Graph and Lean, and the views this edition has. */
  view?: PaneView;
  views?: { mode: PaneView; label: string }[];
  whole?: ReactNode;
  /** The calm shell: one row of tabs and a close mark, then this band (Auto | Manual and the subject). */
  band?: ReactNode;
}

export const ProofPage = memo(function ProofPage({ caption, reading, graph, lean, leanOpen, plain, onMode, layout, onLayout, onClose, view, views, whole, band }: Props) {
  const panes = useRef<HTMLDivElement>(null);
  const [dragging, setDragging] = useState(false);
  const [paneHeight, setPaneHeight] = useState(0);
  const [leanHeight, setLeanHeight] = useState<number>();
  const [fit, setFit] = useState({ needs: 0, grow: 0 });
  const fitHeight = fit.needs;
  const setFitHeight = useCallback((needs: number, grow = needs) => setFit((was) => (was.needs === needs && was.grow === grow ? was : { needs, grow })), []);
  const dock = !plain && !leanOpen && !view;
  const availableHeight = layout.dock * paneHeight;
  // As in Lean Exposition's paired pane: the dock is no taller than its content and the drawing has
  // the rest. A longer dock scrolls above a drawing that has the height it needs, down to the dock's
  // least height, and grows from spare room (fit.grow, FocusGraph's FILL_MAX) up to GROW_MAX of the pane.
  const graphLimit = paneHeight - Math.min(MIN_LEAN_HEIGHT, leanHeight ?? MIN_LEAN_HEIGHT);
  const share = !layout.dockManual && fitHeight > 0 && paneHeight > 0 && leanHeight !== undefined
    ? Math.min(graphLimit, Math.max(fitHeight, paneHeight - leanHeight, Math.min(fit.grow, GROW_MAX * paneHeight))) / paneHeight
    : layout.dock;
  useLayoutEffect(() => {
    const element = panes.current;
    if (!element || !dock) return;
    const lean = element.querySelector(".proof__lean");
    if (!lean) return;
    const measure = () => {
      setPaneHeight(element.clientHeight);
      const body = lean.querySelector<HTMLElement>(".leaf__body");
      const divider = element.querySelector<HTMLElement>(".proof__handle");
      if (!body) return;
      const top = body.getBoundingClientRect().top;
      const bottom = Math.max(top, ...Array.from(body.children, (child) => child.getBoundingClientRect().bottom));
      const chrome = lean.clientHeight - body.clientHeight + (divider?.offsetHeight ?? 0);
      setLeanHeight(Math.ceil(bottom - top + body.scrollTop + chrome));
    };
    const observer = new ResizeObserver(measure);
    const connect = () => {
      observer.disconnect();
      observer.observe(element);
      const body = lean.querySelector(".leaf__body");
      if (body) for (const child of body.children) observer.observe(child);
      measure();
    };
    connect();
    const content = new MutationObserver(connect);
    content.observe(lean, { childList: true, subtree: true });
    return () => {
      content.disconnect();
      observer.disconnect();
    };
  }, [dock]);
  useLayoutEffect(() => panes.current?.style.setProperty("--share", String(share)), [share]);

  // The drag writes one custom property; the panes hear the new room when it ends.
  const onPointerDown = (event: React.PointerEvent<HTMLDivElement>) => {
    if (event.button !== 0 || !panes.current) return;
    event.preventDefault();
    const handle = event.currentTarget;
    handle.setPointerCapture(event.pointerId);
    const height = panes.current.clientHeight;
    const startY = event.clientY;
    let value = share;
    let moved = false;
    setDragging(true);
    const move = (e: PointerEvent) => {
      moved = true;
      value = pull(share + (startY - e.clientY) / height);
      panes.current?.style.setProperty("--share", String(value));
    };
    const end = () => {
      handle.removeEventListener("pointermove", move);
      handle.removeEventListener("pointerup", end);
      handle.removeEventListener("pointercancel", end);
      setDragging(false);
      if (moved) onLayout({ ...layout, dock: value, dockManual: true });
    };
    handle.addEventListener("pointermove", move);
    handle.addEventListener("pointerup", end);
    handle.addEventListener("pointercancel", end);
  };

  const onHandleKey = (event: React.KeyboardEvent) => {
    if (event.key !== "ArrowUp" && event.key !== "ArrowDown") return;
    event.preventDefault();
    event.stopPropagation();
    onLayout({ ...layout, dock: pull(share + (event.key === "ArrowUp" ? 0.05 : -0.05)), dockManual: true });
  };

  return (
    <div className="proof" data-calm={band ? "" : undefined} data-lean={(leanOpen && !view) || undefined} data-dock={dock || undefined} data-view={view} aria-label="The proof" role="region">
      {band ? (<>
        <div className="proof__tabs">
          {!plain && <ModeToggle mode={view ?? (leanOpen ? "lean" : "graph")} onMode={onMode} extra={views} />}
          {onClose && <button type="button" className="proof__x" onClick={onClose} aria-label="Close the pane" title="Close the pane"><svg viewBox="0 0 12 12" width="12" height="12" aria-hidden="true"><path d="M2.5 2.5l7 7M9.5 2.5l-7 7" stroke="currentColor" strokeWidth="1.5" strokeLinecap="round" /></svg></button>}
        </div>
        {band}
      </>) : (
      <div className="proof__caption">
        <div className="proof__says">{caption}</div>
        {!plain && <ModeToggle mode={view ?? (leanOpen ? "lean" : "graph")} onMode={onMode} extra={views} />}
        {onClose && <button type="button" className="proof__close" onClick={onClose}>Close</button>}
      </div>)}
      <div className={`proof__panes${dragging ? " is-dragging" : ""}`} ref={panes}>
        <div className="proof__lean" hidden={!!view}>{lean}</div>
        {dock && <div
          className="proof__handle"
          role="separator"
          aria-orientation="horizontal"
          aria-label="Resize the Lean and dependency graph"
          aria-valuemin={Math.round(Math.min(GRAPH_MIN, share) * 100)}
          aria-valuemax={Math.round(GRAPH_MAX * 100)}
          aria-valuenow={Math.round(share * 100)}
          tabIndex={0}
          onPointerDown={onPointerDown}
          onKeyDown={onHandleKey}
        >
          <span aria-hidden="true" />
        </div>}
        {!plain && <div className="proof__graph" hidden={!dock}>{graph(availableHeight, setFitHeight)}</div>}
        {view && <div className="proof__whole">{whole}</div>}
      </div>
      {reading && leanOpen && !view && <div className="proof__reading">{reading}</div>}
    </div>
  );
});
