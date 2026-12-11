// Figure 11 of Adriazola's "An Arithmetic Criterion for the Riemann Hypothesis", labelled:
// the dependency graph of the Lean proof drawn as its dominator tree. Violet branches are the
// author's modules, gold the modules rebuilt from the Alpöge–Claude archive, blue gems the
// Mathlib theorems and lemmas sized by how many declarations cite them, and the ring the open
// Hypothesis 6.1. tools/portal_graph.py lays it out; this file only draws, names and answers
// the pointer. Camera input follows the whole-proof map (web/src/map): d3-zoom, a click is a
// press that moves less than five pixels, and the view is fitted with map/engine/camera.

import { useEffect, useLayoutEffect, useRef, useState, type JSX } from "react";
import { select } from "d3-selection";
import { graphWheel, wheelGate } from "../proof/graphWheel";
import { zoom as d3zoom, zoomIdentity, type ZoomBehavior, type ZoomTransform } from "d3-zoom";
import { paperFile } from "../app/edition";
import { fitBounds } from "../map/engine/camera";
import { AUTHOR, ARCHIVE, GEM, ROOT, buildScene, hit, kindWord, sourceUrl, traceSpline, type PortalData, type PortalLabel, type Scene } from "./data";
import { placeLabels, type Placed } from "./labels";
import "./portal.css";

export interface PortalGraphProps {
  slug: string;
  theme: "light" | "dark";
  focus?: string;
  onOpenDeclaration: (name: string) => void;
  onOpenPassage: (passageId: string) => void;
}

interface Palette {
  ground: string;
  ink: string;
  muted: string;
  use: string[]; // bundled uses by class of the declaration used
  useAlpha: number[];
  branch: string[];
  gemFill: string;
  gemLine: string;
  portal: string;
  portalGlow: string;
  hot: string;
  blend: GlobalCompositeOperation;
}

// Colours sampled from Figure 11 (lean_graph.png) and from the dark rendering on the author's site.
const PALETTES: Record<"light" | "dark", Palette> = {
  light: {
    ground: "#fdfcfa",
    ink: "#1b1622",
    muted: "#5d5666",
    use: ["#8c5fcf", "#cf8a3a", "#8dc0de", "#888"],
    useAlpha: [0.12, 0.1, 0.075, 0.05],
    branch: ["#7b4bc4", "#c27a26", "#4f98c6", "#3a1830"],
    gemFill: "#bfe1f2",
    gemLine: "#3f8ab9",
    portal: "#6e1d55",
    portalGlow: "rgba(130, 40, 100, 0.25)",
    hot: "#b3530b",
    blend: "source-over",
  },
  dark: {
    ground: "#06050b",
    ink: "#f2ecf8",
    muted: "#b8b0c6",
    use: ["#b67cf0", "#e7bd5c", "#2f97a6", "#999"],
    useAlpha: [0.12, 0.1, 0.085, 0.06],
    branch: ["#c08cff", "#f0c86a", "#58c6d8", "#ffffff"],
    gemFill: "#cdeffa",
    gemLine: "#6cc8dc",
    portal: "#ff5ad8",
    portalGlow: "rgba(255, 80, 220, 0.35)",
    hot: "#fab250",
    blend: "lighter",
  },
};

const MAX_REL_ZOOM = 40;

export function PortalGraph(props: PortalGraphProps): JSX.Element {
  const { slug, theme, focus } = props;
  const [data, setData] = useState<PortalData | null>(null);
  const [error, setError] = useState<string | null>(null);
  const wrapRef = useRef<HTMLDivElement>(null);
  const canvasRef = useRef<HTMLCanvasElement>(null);
  const labelsRef = useRef<HTMLDivElement>(null);
  const sceneRef = useRef<Scene | null>(null);
  const viewRef = useRef<ZoomTransform>(zoomIdentity);
  const fitKRef = useRef(1);
  const sizeRef = useRef({ width: 0, height: 0 });
  const zoomRef = useRef<ZoomBehavior<HTMLDivElement, unknown> | null>(null);
  const movedRef = useRef(false);
  const frameRef = useRef(0);
  const hoverRef = useRef<number | null>(null);
  const pinRef = useRef<number | null>(null);
  const focusRef = useRef<number | null>(null);
  const placedRef = useRef<Placed[]>([]);
  const labelEls = useRef(new Map<number, HTMLButtonElement>());
  const measureCache = useRef(new Map<number, { w: number; h: number }>());
  const callbacks = useRef(props);
  callbacks.current = props;
  const themeRef = useRef(theme);
  themeRef.current = theme;
  const [card, setCard] = useState<{ node: number; x: number; y: number; pinned: boolean } | null>(null);

  useEffect(() => {
    let live = true;
    setData(null);
    setError(null);
    fetch(paperFile(slug, "portal.json"))
      .then((r) => {
        if (!r.ok) throw new Error(`portal.json: ${r.status}`);
        return r.json() as Promise<PortalData>;
      })
      .then((d) => live && setData(d))
      .catch((e: Error) => live && setError(e.message));
    return () => {
      live = false;
    };
  }, [slug]);

  const draw = () => {
    frameRef.current = 0;
    const scene = sceneRef.current;
    const canvas = canvasRef.current;
    if (!scene || !canvas) return;
    const ctx = canvas.getContext("2d")!;
    const dpr = window.devicePixelRatio || 1;
    const { width, height } = sizeRef.current;
    const t = viewRef.current;
    const pal = PALETTES[themeRef.current];
    const { x, y, cls, size } = scene.data.nodes;
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.globalCompositeOperation = "source-over";
    ctx.fillStyle = pal.ground;
    ctx.fillRect(0, 0, width, height);
    ctx.setTransform(dpr * t.k, 0, 0, dpr * t.k, dpr * t.x, dpr * t.y);
    ctx.lineCap = "round";
    ctx.lineJoin = "round";
    // Larger panes have room for the next level of names at the same relative zoom.
    const relZoom = (t.k / fitKRef.current) * Math.max(1, Math.min(width / 1500, height / 850));
    // Bundled uses: a haze of thin strokes coloured by what is used.
    ctx.globalCompositeOperation = pal.blend;
    const hazeWidth = Math.max(0.6, Math.min(1.6, 0.9 + 0.12 * Math.log2(relZoom + 1)));
    for (const c of [GEM, ARCHIVE, AUTHOR]) {
      ctx.strokeStyle = pal.use[c];
      ctx.globalAlpha = pal.useAlpha[c];
      ctx.lineWidth = hazeWidth / t.k;
      ctx.stroke(scene.bundles[c]);
    }
    // Tree branches, widest first.
    ctx.globalAlpha = 1;
    for (const c of [GEM, ARCHIVE, AUTHOR, ROOT]) {
      ctx.strokeStyle = pal.branch[c];
      scene.branches[c].forEach((path, bucket) => {
        const world = scene.branchWidth[bucket];
        ctx.lineWidth = Math.min(9, Math.max(c === GEM ? 0.5 : 0.7, world * Math.sqrt(t.k) * 1.4)) / t.k;
        ctx.globalAlpha = c === GEM ? 0.35 : 0.85;
        ctx.stroke(path);
      });
    }
    ctx.globalCompositeOperation = "source-over";
    // The hovered or pinned declaration's uses, lit.
    const lit = pinRef.current ?? hoverRef.current ?? focusRef.current;
    if (lit !== null) {
      ctx.globalAlpha = 0.9;
      ctx.strokeStyle = pal.hot;
      ctx.lineWidth = 1.6 / t.k;
      const path = new Path2D();
      for (const u of scene.touching[lit]) traceSpline(path, scene.usePoints[u]);
      let p = lit;
      while (scene.data.nodes.parent[p] >= 0) {
        const q = scene.data.nodes.parent[p];
        path.moveTo(x[p], y[p]);
        path.lineTo(x[q], y[q]);
        p = q;
      }
      ctx.stroke(path);
    }
    // Gems: diamonds sized by citations.
    ctx.globalAlpha = 1;
    const gemScale = Math.min(1.6, Math.max(0.55, Math.pow(t.k, 0.5)));
    ctx.fillStyle = pal.gemFill;
    ctx.strokeStyle = pal.gemLine;
    ctx.lineWidth = 0.8 / t.k;
    const gems = new Path2D();
    for (let i = 0; i < scene.n; i++) {
      if (cls[i] !== GEM) continue;
      const r = (scene.gemRadius[i] * gemScale) / t.k;
      gems.moveTo(x[i], y[i] - r);
      gems.lineTo(x[i] + r * 0.8, y[i]);
      gems.lineTo(x[i], y[i] + r);
      gems.lineTo(x[i] - r * 0.8, y[i]);
      gems.closePath();
    }
    ctx.fill(gems);
    ctx.stroke(gems);
    // Marks for labelled results and the root.
    const results = new Path2D();
    for (const l of scene.data.labels) {
      if (l.kind !== "result" || l.node === scene.data.portal) continue;
      const r = 3.6 / t.k;
      results.moveTo(x[l.node] + r, y[l.node]);
      results.arc(x[l.node], y[l.node], r, 0, Math.PI * 2);
    }
    ctx.fillStyle = pal.ground;
    ctx.strokeStyle = pal.ink;
    ctx.lineWidth = 1.5 / t.k;
    ctx.fill(results);
    ctx.stroke(results);
    const root = scene.data.root;
    ctx.fillStyle = pal.ink;
    ctx.beginPath();
    ctx.arc(x[root], y[root], 4.5 / t.k, 0, Math.PI * 2);
    ctx.fill();
    if (scene.data.portal !== null) drawPortal(ctx, x[scene.data.portal], y[scene.data.portal], t.k, pal);
    if (lit !== null) {
      ctx.strokeStyle = pal.hot;
      ctx.lineWidth = 2 / t.k;
      ctx.beginPath();
      ctx.arc(x[lit], y[lit], (Math.max(6, scene.gemRadius[lit] * gemScale + 3)) / t.k, 0, Math.PI * 2);
      ctx.stroke();
    }
    // Labels. The pinned or focused declaration's own label is placed first, at any zoom;
    // hovering only lights, so the other labels do not move under the pointer.
    const namedNode = pinRef.current ?? focusRef.current;
    const named = namedNode !== null ? scene.labelOf.get(namedNode) ?? null : null;
    const isResult = new Set(scene.data.labels.filter((l) => l.kind === "result").map((l) => l.node));
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    const screen = (k: number): [number, number] => [x[k] * t.k + t.x, y[k] * t.k + t.y];
    const placed = placeLabels(
      scene.data.labels,
      screen,
      measure,
      relZoom,
      width,
      height,
      (k) => (k === scene.data.portal ? portalRadius(t.k) : cls[k] === GEM ? scene.gemRadius[k] * gemScale : k === root ? 5 : isResult.has(k) ? 8 : 4),
      reservedBoxes(wrapRef.current, width, height),
      named,
    );
    placedRef.current = placed;
    ctx.strokeStyle = pal.muted;
    ctx.globalAlpha = 0.8;
    ctx.lineWidth = 1;
    for (const p of placed) {
      if (!p.leader) continue;
      const cx = Math.max(p.x, Math.min(p.ax, p.x + p.w));
      const cy = Math.max(p.y, Math.min(p.ay, p.y + p.h));
      ctx.beginPath();
      ctx.moveTo(p.ax, p.ay);
      ctx.lineTo(cx, cy);
      ctx.stroke();
    }
    ctx.globalAlpha = 1;
    syncLabels(placed, scene.data.labels, named);
    void size;
  };

  const schedule = () => {
    if (!frameRef.current) frameRef.current = requestAnimationFrame(draw);
  };

  const fontFamily = () => getComputedStyle(wrapRef.current ?? document.body).fontFamily;

  const measure = (l: PortalLabel, index: number) => {
    const cached = measureCache.current.get(index);
    if (cached) return cached;
    const ctx = (measureCtx ??= document.createElement("canvas").getContext("2d")!);
    const family = fontFamily();
    const big = l.level === 0 ? 14 : l.level === 1 ? 13 : 12;
    const mono = l.kind === "name" || l.kind === "gem";
    ctx.font = mono ? `500 11px "JetBrains Mono", ui-monospace, monospace` : `${l.level <= 1 ? 600 : 500} ${big}px ${family}`;
    let w = ctx.measureText(l.text).width;
    let h = mono ? 15 : big * 1.3 + 2;
    if (l.sub && l.level <= 1) {
      ctx.font = l.kind === "result" ? `400 12px ${family}` : `400 10.5px "JetBrains Mono", ui-monospace, monospace`;
      w = Math.max(w, ctx.measureText(l.sub).width);
      h += l.kind === "result" ? 15 : 13;
    }
    const box = { w: Math.ceil(w) + 12, h: Math.ceil(h) + 4 };
    measureCache.current.set(index, box);
    return box;
  };

  const syncLabels = (placed: Placed[], labels: PortalLabel[], litIndex: number | null) => {
    const host = labelsRef.current;
    if (!host) return;
    const seen = new Set<number>();
    for (const p of placed) {
      seen.add(p.index);
      let el = labelEls.current.get(p.index);
      const l = labels[p.index];
      if (!el) {
        el = document.createElement("button");
        el.type = "button";
        el.className = `portal__label portal__label--${l.kind} portal__label--l${l.level}`;
        el.dataset.index = String(p.index);
        const main = document.createElement("span");
        main.className = "portal__text";
        main.textContent = l.text;
        el.appendChild(main);
        if (l.sub && l.level <= 1) {
          const sub = document.createElement("span");
          sub.className = "portal__sub";
          sub.textContent = l.sub;
          el.appendChild(sub);
        }
        host.appendChild(el);
        labelEls.current.set(p.index, el);
      }
      el.classList.toggle("portal__label--lit", p.index === litIndex);
      el.style.transform = `translate(${Math.round(p.x)}px, ${Math.round(p.y)}px)`;
      el.style.width = `${p.w}px`;
      el.hidden = false;
    }
    for (const [index, el] of labelEls.current) if (!seen.has(index)) el.hidden = true;
    // A label the card would cover is hidden while the card is open, never shown half covered.
    const cardEl = wrapRef.current?.querySelector(".portal__card");
    if (cardEl && wrapRef.current) {
      const outer = wrapRef.current.getBoundingClientRect();
      const c = cardEl.getBoundingClientRect();
      const cx = c.left - outer.left, cy = c.top - outer.top;
      for (const p of placed) {
        if (p.x < cx + c.width && cx < p.x + p.w && p.y < cy + c.height && cy < p.y + p.h) {
          const el = labelEls.current.get(p.index);
          if (el) el.hidden = true;
        }
      }
    }
  };

  // Scene and camera.
  useLayoutEffect(() => {
    if (!data) return;
    const wrap = wrapRef.current!;
    const canvas = canvasRef.current!;
    const scene = buildScene(data);
    sceneRef.current = scene;
    measureCache.current.clear();
    for (const el of labelEls.current.values()) el.remove();
    labelEls.current.clear();
    const pad = 28;
    const bounds = { x0: scene.bounds.x0 - pad, y0: scene.bounds.y0 - pad, x1: scene.bounds.x1 + pad, y1: scene.bounds.y1 + pad };
    const fit = () => {
      const { width, height } = sizeRef.current;
      const v = fitBounds(bounds, { width, height, insets: { top: 16, right: 16, bottom: 36, left: 16 } }, { min: 0.01, max: 50 });
      return v;
    };
    const behaviour = d3zoom<HTMLDivElement, unknown>()
      .clickDistance(5)
      .filter((event: Event) => {
        if ((event.target as Element).closest?.(".portal__ui, .portal__card")) return false;
        // The wheel is handled below, with the other maps' gestures and the same momentum gate.
        if (event.type === "dblclick" || event.type === "wheel") return false;
        return !(event as MouseEvent).button;
      })
      .on("zoom", (event: { transform: ZoomTransform; sourceEvent?: Event | null }) => {
        if (event.sourceEvent) movedRef.current = true;
        viewRef.current = event.transform;
        setCard((c) => (c && !c.pinned ? null : c));
        schedule();
      });
    zoomRef.current = behaviour;
    const sel = select(wrap);
    sel.call(behaviour);
    const gate = wheelGate();
    const onWheel = (event: WheelEvent) => {
      if ((event.target as Element).closest?.(".portal__ui, .portal__card")) return;
      event.preventDefault();
      if (!gate(event)) return;
      movedRef.current = true;
      const gesture = graphWheel(event, wrap);
      if ("zoom" in gesture) {
        const r = wrap.getBoundingClientRect();
        sel.call(behaviour.scaleBy, gesture.zoom, [event.clientX - r.left, event.clientY - r.top]);
      } else sel.call(behaviour.translateBy, gesture.panX / viewRef.current.k, 0);
    };
    wrap.addEventListener("wheel", onWheel, { passive: false });
    const resize = () => {
      const r = wrap.getBoundingClientRect();
      const width = Math.max(1, Math.round(r.width));
      const height = Math.max(1, Math.round(r.height));
      sizeRef.current = { width, height };
      const dpr = window.devicePixelRatio || 1;
      canvas.width = Math.round(width * dpr);
      canvas.height = Math.round(height * dpr);
      canvas.style.width = `${width}px`;
      canvas.style.height = `${height}px`;
      const v = fit();
      fitKRef.current = v.k;
      behaviour.scaleExtent([v.k * 0.6, v.k * MAX_REL_ZOOM]);
      behaviour.translateExtent([
        [bounds.x0 - (bounds.x1 - bounds.x0), bounds.y0 - (bounds.y1 - bounds.y0)],
        [bounds.x1 + (bounds.x1 - bounds.x0), bounds.y1 + (bounds.y1 - bounds.y0)],
      ]);
      if (!movedRef.current) sel.call(behaviour.transform, zoomIdentity.translate(v.x, v.y).scale(v.k));
      schedule();
    };
    const observer = new ResizeObserver(resize);
    observer.observe(wrap);
    resize();
    return () => {
      observer.disconnect();
      wrap.removeEventListener("wheel", onWheel);
      sel.on(".zoom", null);
      if (frameRef.current) cancelAnimationFrame(frameRef.current);
      frameRef.current = 0;
    };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [data]);

  useEffect(() => {
    schedule();
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [theme]);

  // Labels under a newly opened or moved card are hidden on the next frame.
  useLayoutEffect(() => {
    schedule();
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [card]);

  // The declaration the host asks for is lit and named in place; the camera stays where it is.
  useEffect(() => {
    const scene = sceneRef.current;
    const k = scene && focus ? scene.byName.get(focus) : undefined;
    focusRef.current = k ?? null;
    schedule();
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [focus, data]);

  const nodeAt = (event: React.PointerEvent | React.MouseEvent): number | null => {
    const scene = sceneRef.current;
    const wrap = wrapRef.current;
    if (!scene || !wrap) return null;
    const r = wrap.getBoundingClientRect();
    const sx = event.clientX - r.left;
    const sy = event.clientY - r.top;
    const label = (event.target as Element).closest?.(".portal__label") as HTMLElement | null;
    if (label) return scene.data.labels[Number(label.dataset.index)].node;
    const t = viewRef.current;
    return hit(scene, (sx - t.x) / t.k, (sy - t.y) / t.k, 9 / t.k);
  };

  const onPointerMove = (event: React.PointerEvent) => {
    if (event.buttons) return;
    const k = nodeAt(event);
    if (k !== hoverRef.current) {
      hoverRef.current = k;
      schedule();
    }
    const wrap = wrapRef.current!;
    const r = wrap.getBoundingClientRect();
    setCard((c) => {
      if (c?.pinned) return c;
      if (k === null || k === sceneRef.current?.data.root) return null;
      return { node: k, x: event.clientX - r.left, y: event.clientY - r.top, pinned: false };
    });
  };

  const onClick = (event: React.MouseEvent) => {
    if ((event.target as Element).closest?.(".portal__card, .portal__ui")) return;
    const scene = sceneRef.current;
    if (!scene) return;
    const k = nodeAt(event);
    const r = wrapRef.current!.getBoundingClientRect();
    if (k === null || k === scene.data.root) {
      pinRef.current = null;
      setCard(null);
      schedule();
      return;
    }
    const row = scene.data.nodes.rows[k];
    const labelEl = (event.target as Element).closest?.(".portal__label") as HTMLElement | null;
    const label = labelEl ? scene.data.labels[Number(labelEl.dataset.index)] : null;
    pinRef.current = k;
    setCard({ node: k, x: event.clientX - r.left, y: event.clientY - r.top, pinned: true });
    schedule();
    // A printed result's name opens the paper there; a declaration opens its Lean.
    if (label?.kind === "result" && row.passages?.length) callbacks.current.onOpenPassage(row.passages[0]);
    else if (row.in_edition) callbacks.current.onOpenDeclaration(row.name);
  };

  const zoomBy = (factor: number) => {
    const wrap = wrapRef.current;
    if (!wrap || !zoomRef.current) return;
    movedRef.current = true;
    select(wrap).call(zoomRef.current.scaleBy, factor);
  };
  const refit = () => {
    const scene = sceneRef.current;
    const wrap = wrapRef.current;
    if (!scene || !wrap || !zoomRef.current) return;
    movedRef.current = false;
    pinRef.current = null;
    setCard(null);
    const pad = 28;
    const b = scene.bounds;
    const { width, height } = sizeRef.current;
    const v = fitBounds({ x0: b.x0 - pad, y0: b.y0 - pad, x1: b.x1 + pad, y1: b.y1 + pad }, { width, height, insets: { top: 16, right: 16, bottom: 36, left: 16 } }, { min: 0.01, max: 50 });
    select(wrap).call(zoomRef.current.transform, zoomIdentity.translate(v.x, v.y).scale(v.k));
  };

  const scene = sceneRef.current;
  return (
    <div
      ref={wrapRef}
      className={`portal portal--${theme}`}
      onPointerMove={onPointerMove}
      onPointerLeave={() => {
        hoverRef.current = null;
        setCard((c) => (c?.pinned ? c : null));
        schedule();
      }}
      onClick={onClick}
      onKeyDown={(e) => {
        if (e.key === "Escape") {
          pinRef.current = null;
          setCard(null);
          schedule();
        }
      }}
    >
      <canvas ref={canvasRef} className="portal__canvas" aria-hidden="true" />
      <div ref={labelsRef} className="portal__labels" />
      {error && <p className="portal__status">The labelled graph could not be loaded ({error}).</p>}
      {!data && !error && <p className="portal__status">Loading the Lean dependency graph…</p>}
      {data && (
        <div className="portal__ui">
          <button type="button" onClick={() => zoomBy(1.6)} aria-label="Zoom in">+</button>
          <button type="button" onClick={() => zoomBy(1 / 1.6)} aria-label="Zoom out">−</button>
          <button type="button" onClick={refit}>Fit</button>
        </div>
      )}
      {/* The caption folds to one line: the figure is the subject, its counts and sources are a click away. */}
      {data && (
        <details className="portal__caption" onToggle={() => schedule()}>
          <summary>How this drawing was made</summary>
          <p>{data.caption}</p>
        </details>
      )}
      {card && scene && <NodeCard scene={scene} node={card.node} x={card.x} y={card.y} pinned={card.pinned}
        size={sizeRef.current}
        onClose={() => { pinRef.current = null; setCard(null); schedule(); }}
        onOpenDeclaration={(n) => callbacks.current.onOpenDeclaration(n)}
        onOpenPassage={(p) => callbacks.current.onOpenPassage(p)} />}
    </div>
  );
}

let measureCtx: CanvasRenderingContext2D | undefined;

/** The controls and the caption keep their own space free of labels. */
function reservedBoxes(wrap: HTMLElement | null, width: number, height: number) {
  const boxes = [{ x: width - 140, y: 4, w: 136, h: 44 }];
  const caption = wrap?.querySelector(".portal__caption");
  if (wrap && caption) {
    const outer = wrap.getBoundingClientRect();
    const r = caption.getBoundingClientRect();
    boxes.push({ x: r.left - outer.left - 4, y: r.top - outer.top - 4, w: r.width + 8, h: r.height + 8 });
  } else {
    boxes.push({ x: 0, y: height - 60, w: Math.min(580, width), h: 60 });
  }
  return boxes;
}

function portalRadius(k: number) {
  return Math.max(16, Math.min(46, 24 * Math.sqrt(k)));
}

/** Figure 11's ring for Hypothesis 6.1: an ellipse with a spiral drawn into it. */
function drawPortal(ctx: CanvasRenderingContext2D, wx: number, wy: number, k: number, pal: Palette) {
  const r = portalRadius(k) / k;
  ctx.save();
  ctx.translate(wx, wy);
  ctx.rotate(-0.35);
  ctx.scale(0.8, 1);
  const glow = ctx.createRadialGradient(0, 0, r * 0.2, 0, 0, r * 1.25);
  glow.addColorStop(0, pal.portalGlow);
  glow.addColorStop(1, "rgba(0,0,0,0)");
  ctx.fillStyle = glow;
  ctx.beginPath();
  ctx.arc(0, 0, r * 1.25, 0, Math.PI * 2);
  ctx.fill();
  ctx.fillStyle = pal.ground;
  ctx.globalAlpha = 0.85;
  ctx.beginPath();
  ctx.arc(0, 0, r, 0, Math.PI * 2);
  ctx.fill();
  ctx.globalAlpha = 1;
  ctx.strokeStyle = pal.portal;
  ctx.lineWidth = (r * 0.16);
  ctx.beginPath();
  ctx.arc(0, 0, r, 0, Math.PI * 2);
  ctx.stroke();
  ctx.lineWidth = r * 0.07;
  for (let arm = 0; arm < 3; arm++) {
    ctx.globalAlpha = 0.75;
    ctx.beginPath();
    for (let s = 0; s <= 40; s++) {
      const f = s / 40;
      const a = arm * ((Math.PI * 2) / 3) + f * Math.PI * 1.6;
      const rr = r * (0.12 + 0.8 * f);
      const px = Math.cos(a) * rr, py = Math.sin(a) * rr;
      if (s === 0) ctx.moveTo(px, py);
      else ctx.lineTo(px, py);
    }
    ctx.stroke();
  }
  ctx.globalAlpha = 1;
  ctx.fillStyle = pal.portal;
  ctx.beginPath();
  ctx.arc(0, 0, r * 0.12, 0, Math.PI * 2);
  ctx.fill();
  ctx.restore();
}

function NodeCard(props: {
  scene: Scene;
  node: number;
  x: number;
  y: number;
  pinned: boolean;
  size: { width: number; height: number };
  onClose: () => void;
  onOpenDeclaration: (name: string) => void;
  onOpenPassage: (id: string) => void;
}) {
  const { scene, node, pinned } = props;
  const data = scene.data;
  const row = data.nodes.rows[node];
  const c = data.nodes.cls[node];
  const module = row.module !== undefined ? data.modules[row.module] : null;
  const url = sourceUrl(data, node);
  const cites = data.nodes.cites[node];
  // The builder's result_title never repeats the printed name, so the name shows once.
  const plain = row.result ? row.result_title : row.title;
  const title = row.result ? `${row.result}${plain ? `: ${plain}` : ""}` : plain ?? row.name;
  const width = 320;
  const left = Math.min(Math.max(8, props.x + 16), props.size.width - width - 8);
  const top = props.y + 16 + 200 > props.size.height ? Math.max(8, props.y - 216) : props.y + 16;
  return (
    <div className={`portal__card${pinned ? " portal__card--pinned" : ""}`} style={{ left, top, width }} role={pinned ? "dialog" : undefined} aria-label={pinned ? title : undefined}>
      <p className={`portal__kind portal__kind--${c === AUTHOR ? "author" : c === ARCHIVE ? "archive" : "gem"}`}>{kindWord(data, node)}</p>
      <p className="portal__title">{title}</p>
      {row.name !== title && <p className="portal__name">{row.name}</p>}
      {module && <p className="portal__module">{module.title ?? ""} <span>{module.name}</span></p>}
      {c === GEM && row.mathlib_module !== undefined && <p className="portal__module"><span>{data.mathlib_modules[row.mathlib_module]}</span></p>}
      <p className="portal__cites">
        {c === GEM
          ? `Cited by ${cites} declaration${cites === 1 ? "" : "s"} of the proof.`
          : `${cites ? `Cited by ${cites} declaration${cites === 1 ? "" : "s"} of the proof` : "No other declaration of the proof cites it"}${data.nodes.size[node] > 1 ? `; ${data.nodes.size[node] - 1} more grow from it in the tree` : ""}.`}
      </p>
      {pinned && (
        <p className="portal__actions">
          {row.in_edition && <button type="button" onClick={() => props.onOpenDeclaration(row.name)}>Open its Lean</button>}
          {row.passages?.length ? <button type="button" onClick={() => props.onOpenPassage(row.passages![0])}>Open in the paper</button> : null}
          {url && <a href={url} target="_blank" rel="noreferrer">Source on GitHub</a>}
          <button type="button" className="portal__close" onClick={props.onClose} aria-label="Close">×</button>
        </p>
      )}
    </div>
  );
}
