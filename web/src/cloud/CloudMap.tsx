// The whole Lean proof as a cloud a reader goes into. Every declaration the paper's numbered
// results reach is a point, placed once by tools/cloud_map.py and grouped into nested regions: the
// paper's colour families, then their topics and numbered results, then the modules, archive
// branches or Mathlib folders they were written in, as deep as the file goes. Points shared by
// several results sit together in grey.
//
// One cloud is in focus at a time. Clicking anywhere on a cloud flies into it: its sub-clouds are
// drawn and named, everything outside it stays in view but greyed, and the trail names where you
// are. Esc, the trail, or zooming out past the focused cloud goes up a level; zooming in on a
// sub-cloud goes into it. In a cloud with no sub-clouds its declarations are named and clickable;
// selecting one lights what it uses and what uses it and opens a card, and "Why it is needed"
// lights a chain of uses from Theorem 6.2 down to it.
//
// Interface borrowed from Will Cook's maps. From the Plectis atlas universe map (wcook04/plectis-
// atlas, site/assets/universe.js and universe.css): the drill trail with exact Back, Esc retracing
// the trail, arrows stepping between siblings, a region under the pointer edged more heavily,
// whatever the selection does not touch faded, labels named whole or not at all, the docked card
// and the flat warm ground. From the Practical Formal Verification maths and system maps
// (maths/assets/universe.js, assets/system-map.js): names by level of detail (at rest the top
// groups, chosen a group's own parts, pointed at a single name), a click that dims everything the
// chosen object does not hold, Escape or an empty click going one level up, and the wheel or a
// pinch zooming about the pointer. Camera input follows this reader's whole-proof map
// (web/src/map): d3-zoom, a click is a press that moves less than five pixels, views fitted with
// map/engine/camera. Drawing is plain canvas; names are HTML laid over it.

import { useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState, type JSX } from "react";
import { select } from "d3-selection";
import "d3-transition";
import { zoom as d3zoom, zoomIdentity, type ZoomBehavior, type ZoomTransform } from "d3-zoom";
import { wheelGate } from "../proof/graphWheel";
import { paperFile } from "../app/edition";
import { fitBounds } from "../map/engine/camera";
import {
  ARCHIVE, AUTHOR, THEMES, buildScene, transposed, chainToMain, onShape, kindWord, moduleWords, nearest, nodeLabel, regionChain, sourceUrl,
  type CloudData, type Scene,
} from "./data";
import { placeLabels, resetMeasures, type Box, type LabelSpec, type Placed } from "./labels";
import "./cloud.css";

export interface CloudMapProps {
  slug: string;
  theme: "light" | "dark";
  /** Lean declaration name to fly to. */
  focus?: string;
  onOpenDeclaration: (name: string) => void;
  onOpenPassage: (passageId: string) => void;
  onBack: () => void;
}

const MAX_ZOOM = 90; // relative to the whole-proof fit
/** One collision pass for every name, in this order: the subject, Theorem 6.2 and Hypothesis 6.1,
 * the other numbered results, regions, declarations (each tier's own score is added below 1e8). */
const PRI = { focus: 1e9, main: 5e8, result: 3e8, region: 1e8 };
const FLY_MS = 760;
/** Zooming out below this share of the focused cloud's own framing goes up a level. */
const POP_AT = 0.62;
/** Zooming in to this share of a sub-cloud's framing, with the pointer on it, goes into it. */
const ENTER_AT = 0.92;
/** Cloud borders: at least this many pixels on screen (the focused cloud, its sub-clouds, their parts,
 *  everything else)... */
const PAD = { focus: 22, child: 11, inner: 5, context: 11 };
/** ...and this many layout spacings, so a cloud's leaves merge into one blob, up to a ceiling in
 *  pixels so the border stays a border close up. */
const PAD_SPACING = { focus: 3.2, child: 2.4, inner: 0.75, context: 2.4 };
const PAD_MAX = { focus: 44, child: 30, inner: 10, context: 30 };
const easeInOut = (t: number) => (t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2);
const fmt = new Intl.NumberFormat("en-GB");
const plural = (n: number, one: string, many: string) => `${fmt.format(n)} ${n === 1 ? one : many}`;

function reducedMotion(): boolean {
  return typeof window !== "undefined" && !!window.matchMedia?.("(prefers-reduced-motion: reduce)").matches;
}

interface Size { width: number; height: number }

/** Uses of a lit declaration that lead out of view, gathered by the cloud they sit in. */
/** Uses of the selected declaration that lead out of view, gathered by the cloud they sit in: the
 *  direction toward that cloud, and the route drawn, its end and the direction it arrives in. */
interface Stub {
  region: number; from: number; uses: number; users: number; text: string;
  ux: number; uy: number; len: number;
  x: number; y: number; side: "left" | "right" | "above" | "below";
  pts: number[]; hx: number; hy: number;
}

/** Whether the segment (x0, y0)-(x1, y1) meets a box. */
function segMeetsBox(x0: number, y0: number, x1: number, y1: number, b: Box): boolean {
  if (Math.max(x0, x1) < b.x0 || Math.min(x0, x1) > b.x1 || Math.max(y0, y1) < b.y0 || Math.min(y0, y1) > b.y1) return false;
  const ex = x1 - x0, ey = y1 - y0;
  const c1 = ex * (b.y0 - y0) - ey * (b.x0 - x0), c2 = ex * (b.y0 - y0) - ey * (b.x1 - x0);
  const c3 = ex * (b.y1 - y0) - ey * (b.x0 - x0), c4 = ex * (b.y1 - y0) - ey * (b.x1 - x0);
  return !((c1 > 0 && c2 > 0 && c3 > 0 && c4 > 0) || (c1 < 0 && c2 < 0 && c3 < 0 && c4 < 0));
}

/** Turns (degrees) and bends (share of the length) a stub may take to keep clear of names, the
 *  plainest first. */
const STUB_TRIES: [number, number][] = (() => {
  const out: [number, number, number][] = [];
  for (const a of [0, 10, -10, 20, -20, 30, -30, 45, -45, 60, -60, 80, -80, 100, -100])
    for (const b of [0, 0.12, -0.12, 0.24, -0.24, 0.38, -0.38]) out.push([Math.abs(a) + 70 * Math.abs(b), a, b]);
  return out.sort((p, q) => p[0] - q[0]).map(([, a, b]) => [a, b]);
})();

/** Whether a convex polygon (x, y pairs; `sign` its orientation) meets a box. */
function polyMeetsBox(p: { q: Float64Array; x0: number; y0: number; x1: number; y1: number; sign: number }, bx0: number, by0: number, bx1: number, by1: number): boolean {
  if (p.x1 < bx0 || p.x0 > bx1 || p.y1 < by0 || p.y0 > by1) return false;
  const q = p.q, n = q.length;
  const cs = [bx0, by0, bx1, by0, bx1, by1, bx0, by1];
  for (let j = 0; j < n; j += 2) {
    const ax = q[j], ay = q[j + 1], ex = q[(j + 2) % n] - ax, ey = q[(j + 3) % n] - ay;
    let out = true;
    for (let c = 0; c < 8; c += 2) if ((ex * (cs[c + 1] - ay) - ey * (cs[c] - ax)) * p.sign >= 0) { out = false; break; }
    if (out) return false;
  }
  return true;
}

/** Signed distance from a screen point into a convex polygon (positive inside). */
function signedIn(p: Float64Array, x: number, y: number, sign: number): number {
  const m = p.length / 2;
  let best = Infinity;
  for (let a = 0; a < m; a++) {
    const b = (a + 1) % m;
    const ax = p[2 * a], ay = p[2 * a + 1], ex = p[2 * b] - ax, ey = p[2 * b + 1] - ay;
    const len = Math.hypot(ex, ey);
    if (len < 1e-6) continue;
    best = Math.min(best, (sign * (ex * (y - ay) - ey * (x - ax))) / len);
  }
  return best;
}

function orient(p: Float64Array): number {
  let s = 0;
  const m = p.length / 2;
  for (let a = 0; a < m; a++) {
    const b = (a + 1) % m;
    s += p[2 * a] * p[2 * b + 1] - p[2 * b] * p[2 * a + 1];
  }
  return s >= 0 ? 1 : -1;
}

/** The whole proof as a cloud you can go into. Fills its parent box. */
export function CloudMap(props: CloudMapProps): JSX.Element {
  const { slug, theme, focus } = props;
  const [data, setData] = useState<CloudData | null>(null);
  const [error, setError] = useState<string | null>(null);
  // A tall screen gets the cloud on its side, so it fills the screen.
  const [tall, setTall] = useState(false);
  const scene = useMemo(() => (data ? buildScene(tall ? transposed(data) : data) : null), [data, tall]);

  const wrapRef = useRef<HTMLDivElement>(null);
  const canvasRef = useRef<HTMLCanvasElement>(null);
  const layerRef = useRef<HTMLDivElement>(null);
  const tipRef = useRef<HTMLDivElement>(null);
  const viewRef = useRef<ZoomTransform>(zoomIdentity);
  const sizeRef = useRef<Size>({ width: 0, height: 0 });
  const fitKRef = useRef(1);
  const zoomRef = useRef<ZoomBehavior<HTMLDivElement, unknown> | null>(null);
  const frameRef = useRef(0);
  const hoverRef = useRef(-1); // declaration under the pointer
  const hoverCloudRef = useRef(-1); // cloud under the pointer
  const pointerRef = useRef<{ x: number; y: number } | null>(null);
  const kbRef = useRef(-1); // sub-cloud the arrow keys are on
  const labelEls = useRef(new Map<string, HTMLElement>());
  const callbacks = useRef(props);
  callbacks.current = props;
  const themeRef = useRef(theme);
  themeRef.current = theme;
  const stubsRef = useRef<Stub[]>([]);
  const shadeRef = useRef<{ scene: Scene | null; level: number; map: Map<number, number> }>({ scene: null, level: -1, map: new Map() });
  const sceneRef = useRef<Scene | null>(null);
  sceneRef.current = scene;

  // The focused cloud: 0 is the whole proof.
  const [level, setLevel] = useState(0);
  const levelRef = useRef(0);
  const inFocusRef = useRef<{ level: number; scene: Scene | null; mask: Uint8Array | null }>({ level: -1, scene: null, mask: null });
  const [selected, setSelected] = useState(-1);
  const selectedRef = useRef(-1);
  selectedRef.current = selected;
  const [pathOn, setPathOn] = useState(false);
  const pathRef = useRef<number[] | null>(null);
  const [query, setQuery] = useState("");
  const [searchOpen, setSearchOpen] = useState(false);
  const [activeHit, setActiveHit] = useState(0);
  const [aboutOpen, setAboutOpen] = useState(false);
  const [narrow, setNarrow] = useState(false);
  const [trailWhole, setTrailWhole] = useState(false);
  const searchRef = useRef<HTMLInputElement>(null);

  // ---- data
  useEffect(() => {
    let live = true;
    setData(null);
    setError(null);
    fetch(paperFile(slug, "cloud.json"))
      .then((r) => {
        if (!r.ok) throw new Error(`cloud.json: ${r.status}`);
        return r.json() as Promise<CloudData>;
      })
      .then((d) => live && setData(d))
      .catch((e: Error) => live && setError(e.message));
    return () => {
      live = false;
    };
  }, [slug]);

  // New data starts at the whole proof (turning the cloud for a tall screen keeps the focus).
  useEffect(() => {
    levelRef.current = 0;
    setLevel(0);
    kbRef.current = -1;
    hoverCloudRef.current = -1;
  }, [data]);

  const path = useMemo(() => (scene && pathOn && selected >= 0 ? chainToMain(scene, selected) : null), [scene, pathOn, selected]);
  pathRef.current = path;

  // ---- drawing
  const schedule = useCallback(() => {
    if (!frameRef.current) frameRef.current = requestAnimationFrame(paint);
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, []);

  function insets() {
    const { width } = sizeRef.current;
    const narrow = width < 700;
    const card = selectedRef.current >= 0 && !narrow ? Math.min(380, width * 0.3) + 24 : 0;
    const key = wrapRef.current?.querySelector<HTMLElement>(".cloud__key");
    const keyH = key ? key.getBoundingClientRect().height + 28 : 72;
    return { top: narrow ? 64 : 76, right: 24 + card, bottom: narrow ? (selectedRef.current >= 0 ? sizeRef.current.height * 0.5 : keyH) : Math.min(keyH, 120), left: 24 };
  }

  function viewFor(b: { x0: number; y0: number; x1: number; y1: number }, maxRel = MAX_ZOOM): ZoomTransform {
    const s = sizeRef.current;
    const v = fitBounds(b, { width: s.width, height: s.height, insets: insets() }, { min: fitKRef.current * 0.5, max: fitKRef.current * maxRel });
    return zoomIdentity.translate(v.x, v.y).scale(v.k);
  }

  function fly(t: ZoomTransform, ms = FLY_MS) {
    const wrap = wrapRef.current;
    const z = zoomRef.current;
    if (!wrap || !z) return;
    if (reducedMotion() || ms === 0) select(wrap).interrupt().call(z.transform, t);
    else select(wrap).interrupt().transition().duration(ms).ease(easeInOut).call(z.transform, t);
  }

  /** The box a cloud is framed by: its points' box with room for its border, never so small that
   *  its few declarations crowd the screen. */
  function regionBox(i: number) {
    const sc = sceneRef.current!;
    if (i === 0) {
      const b = sc.bounds;
      return { x0: b.x0 - 10, y0: b.y0 - 10, x1: b.x1 + 10, y1: b.y1 + 10 };
    }
    const b = sc.data.regions[i].box;
    // A cloud with no parts fills the screen: its declarations are named, so they need the room.
    const leaf = sc.kids[i].length === 0;
    const pad = leaf ? 0.9 * sc.spacing : Math.max(2 * sc.spacing, (b[2] - b[0]) * 0.035);
    // A leaf of a few declarations keeps its neighbours in view, named, so it is not lost in space.
    const half = (leaf ? (sc.data.regions[i].n <= 8 ? 7 : 4) : 9) * sc.spacing;
    let cx = (b[0] + b[2]) / 2;
    const cy = (b[1] + b[3]) / 2;
    let hx = Math.max(half, (b[2] - b[0]) / 2 + pad), hy = Math.max(half * 0.7, (b[3] - b[1]) / 2 + pad);
    if (leaf) {
      // ...but no smaller on screen than its outline and names fairly fill: a small leaf comes
      // closer, as close as an ordinary leaf is framed and no closer.
      const f = leafFrame(i);
      if (f) {
        hx = Math.max(Math.min(half, f.hx), (b[2] - b[0]) / 2 + pad);
        hy = Math.max(Math.min(half * 0.7, f.hy), (b[3] - b[1]) / 2 + pad);
        // Names run to the right of their points: the frame leans that way to hold them.
        cx += Math.max(0, Math.min(f.lean, hx - (b[2] - b[0]) / 2 - pad));
      }
    }
    return { x0: cx - hx, y0: cy - hy, x1: cx + hx, y1: cy + hy };
  }

  /** For a cloud with no parts: the half-sizes (in layout units) of a frame in which its outline
   *  and its declarations' names take about two thirds of the view, at no closer a zoom than puts
   *  seven layout spacings across the short side of the view (as an ordinary leaf is framed), and
   *  how far right the frame leans to hold the names. */
  function leafFrame(i: number): { hx: number; hy: number; lean: number } | null {
    const sc = sceneRef.current!;
    const { width, height } = sizeRef.current;
    if (!width) return null;
    const ins = insets();
    const aw = width - ins.left - ins.right, ah = height - ins.top - ins.bottom;
    if (aw < 120 || ah < 120) return null;
    const cap = Math.min(aw, ah) / (7 * sc.spacing);
    const [bx0, by0, bx1, by1] = sc.data.regions[i].box;
    const { x } = sc.data.nodes;
    // Each name's width in pixels, roughly as set (Lean names are cut at 56 characters).
    const names: [number, number][] = [];
    for (let j = 0; j < sc.n; j++) {
      if (sc.leafOf[j] !== i) continue;
      const res = sc.data.nodes.result[j];
      let w: number;
      if (res) w = Math.max(res.label.length * 7.6, (res.title ?? "").length * 6.4) + 16;
      else {
        const lab = nodeLabel(sc.data, j);
        w = Math.min(56, lab.text.length) * (lab.plain ? 6.6 : 7.3) + 12;
      }
      names.push([x[j], w]);
    }
    const FILL = 0.7, border = 2 * PAD_MAX.focus;
    let k = cap, over = 0;
    for (let q = 0; q < 4; q++) {
      over = 0;
      for (const [nx, w] of names) over = Math.max(over, (nx - bx1) * k + w);
      const kw = (FILL * aw - border - over) / Math.max(1e-6, bx1 - bx0);
      const kh = (FILL * ah - border) / Math.max(1e-6, by1 - by0);
      k = Math.min(cap, kw, kh);
      if (k <= 0) return null;
    }
    return { hx: aw / (2 * k), hy: ah / (2 * k), lean: over / (2 * k) };
  }

  /** The whole proof framed as large as its clouds allow: their outlines kept clear of the trail,
   *  the search, the key and the zoom buttons, rather than of whole bands across the top and
   *  bottom, and as near the middle of the open map as that allows. */
  function wholeView(): { x: number; y: number; k: number } {
    const sc = sceneRef.current!;
    const s = sizeRef.current;
    const b = sc.bounds;
    const base = fitBounds({ x0: b.x0 - 10, y0: b.y0 - 10, x1: b.x1 + 10, y1: b.y1 + 10 },
      { width: s.width, height: s.height, insets: insets() }, { min: 0.01, max: 100 });
    if (selectedRef.current >= 0 || !s.width) return base;
    const polys = sc.kids[0].flatMap((c) => sc.hullOf[c]).filter((p) => p.length >= 6);
    const obs = chromeBoxes();
    if (!polys.length) return base;
    const ins = insets();
    const m = 8;
    const fits = (k: number): [number, number] | null => {
      const g = Math.max(PAD.child, Math.min(PAD_MAX.child, PAD_SPACING.child * sc.spacing * k)) + 6;
      const txLo = m + g - k * b.x0, txHi = s.width - m - g - k * b.x1;
      const tyLo = m + g - k * b.y0, tyHi = s.height - m - g - k * b.y1;
      if (txHi < txLo || tyHi < tyLo) return null;
      const scaled = polys.map((p) => {
        const q = new Float64Array(p.length);
        let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
        for (let j = 0; j < p.length; j += 2) {
          q[j] = p[j] * k;
          q[j + 1] = p[j + 1] * k;
          x0 = Math.min(x0, q[j]); x1 = Math.max(x1, q[j]); y0 = Math.min(y0, q[j + 1]); y1 = Math.max(y1, q[j + 1]);
        }
        return { q, x0, y0, x1, y1, sign: orient(q) };
      });
      const clamp = (v: number, lo: number, hi: number) => Math.max(lo, Math.min(hi, v));
      const px = clamp((ins.left + s.width - ins.right) / 2 - (k * (b.x0 + b.x1)) / 2, txLo, txHi);
      const py = clamp((ins.top + s.height - ins.bottom) / 2 - (k * (b.y0 + b.y1)) / 2, tyLo, tyHi);
      // Kept near the middle across: a frame pushed to one side reads as empty space on the other.
      const sx0 = Math.max(txLo, px - 0.05 * s.width), sx1 = Math.min(txHi, px + 0.05 * s.width);
      const N = 20;
      const cands: [number, number, number][] = [[0, px, py]];
      for (let a = 0; a <= N; a++) for (let c = 0; c <= N; c++) {
        const tx = sx0 + ((sx1 - sx0) * a) / N, ty = tyLo + ((tyHi - tyLo) * c) / N;
        cands.push([Math.hypot(tx - px, ty - py), tx, ty]);
      }
      cands.sort((u, v) => u[0] - v[0]);
      for (const [, tx, ty] of cands) {
        let clear = true;
        for (const o of obs) {
          const rx0 = o.x0 - g - tx, ry0 = o.y0 - g - ty, rx1 = o.x1 + g - tx, ry1 = o.y1 + g - ty;
          if (scaled.some((p) => polyMeetsBox(p, rx0, ry0, rx1, ry1))) { clear = false; break; }
        }
        if (clear) return [tx, ty];
      }
      return null;
    };
    let best: { x: number; y: number; k: number } = base;
    const first = fits(base.k);
    if (!first) return base;
    best = { x: first[0], y: first[1], k: base.k };
    let lo = base.k, hi = base.k * 1.6;
    for (let q = 0; q < 9; q++) {
      const mid = (lo + hi) / 2;
      const t = fits(mid);
      if (t) { lo = mid; best = { x: t[0], y: t[1], k: mid }; } else hi = mid;
    }
    return best;
  }

  /** The chrome the whole proof keeps clear of, in map pixels: the trail as far as its words go. */
  function chromeBoxes(): { x0: number; y0: number; x1: number; y1: number }[] {
    const wrap = wrapRef.current;
    if (!wrap) return [];
    const base = wrap.getBoundingClientRect();
    const out: { x0: number; y0: number; x1: number; y1: number }[] = [];
    for (const el of Array.from(wrap.querySelectorAll<HTMLElement>("[data-cl-chrome]"))) {
      if (el.classList.contains("cloud__card")) continue;
      const r = el.getBoundingClientRect();
      let right = r.right;
      if (el.classList.contains("cloud__trail")) {
        // At the whole proof the trail is its first button and "Whole proof".
        const first = el.querySelector("button, a");
        right = Math.min(r.right, (first ? first.getBoundingClientRect().right : r.left + 160) + 150);
      }
      if (right > r.left && r.bottom > r.top) out.push({ x0: r.left - base.left, y0: r.top - base.top, x1: right - base.left, y1: r.bottom - base.top });
    }
    return out;
  }

  /** The zoom at which a cloud is framed. */
  function frameK(i: number): number {
    return viewFor(regionBox(i)).k;
  }

  /** Which declarations are inside the focused cloud, kept until the focus changes. */
  function inFocus(sc: Scene): Uint8Array | null {
    const L = levelRef.current;
    const c = inFocusRef.current;
    if (c.level === L && c.scene === sc) return c.mask;
    let mask: Uint8Array | null = null;
    if (L > 0) {
      mask = new Uint8Array(sc.n);
      for (let i = 0; i < sc.n; i++) if (sc.chain[i].includes(L)) mask[i] = 1;
    }
    inFocusRef.current = { level: L, scene: sc, mask };
    return mask;
  }

  /** A cloud that is nearly all one sub-cloud is passed through to that sub-cloud: going into it
   *  would show the same points again. */
  function through(sc: Scene, r: number): number {
    for (let guard = 0; guard < 64; guard++) {
      const k = sc.kids[r];
      if (r === 0 || k.length !== 1 || sc.data.regions[k[0]].n < 0.85 * sc.data.regions[r].n) break;
      r = k[0];
    }
    return r;
  }

  /** The cloud one level up, skipping any cloud that would pass straight back down. */
  function parentOf(sc: Scene, r: number): number {
    let p = sc.named[Math.max(0, sc.data.regions[r].parent)];
    while (p > 0 && through(sc, p) !== p) p = sc.named[Math.max(0, sc.data.regions[p].parent)];
    return p;
  }

  /** Focus a cloud. With `flyTo`, the camera frames it; a zoom gesture changes the focus without
   *  moving the camera, so it never fights the hand. */
  function focusCloud(r: number, flyTo = true) {
    const sc = sceneRef.current;
    if (!sc) return;
    r = through(sc, sc.named[r]);
    levelRef.current = r;
    setLevel(r);
    kbRef.current = -1;
    hoverCloudRef.current = -1;
    // A selection outside the new focus is let go.
    const s = selectedRef.current;
    if (s >= 0 && r > 0 && !sc.chain[s].includes(r)) clear();
    if (flyTo) {
      if (r === 0) {
        const w = wholeView();
        fly(zoomIdentity.translate(w.x, w.y).scale(w.k));
      } else fly(viewFor(regionBox(r)));
    }
    schedule();
  }

  /** One level up from the focus; false at the whole proof. */
  function up(): boolean {
    const sc = sceneRef.current;
    const L = levelRef.current;
    if (!sc || L <= 0) return false;
    focusCloud(parentOf(sc, L));
    return true;
  }

  function flyToNode(i: number, rel?: number, wide = false) {
    const sc = sceneRef.current;
    if (!sc) return;
    const { x, y } = sc.data.nodes;
    const b = regionBox(sc.leafOf[i]);
    // Close enough that the declaration and its neighbours are named, never closer than its group.
    let half = Math.max(16 * sc.spacing, Math.min(30 * sc.spacing, Math.max(b.x1 - b.x0, b.y1 - b.y0) / 2));
    if (wide) half = Math.max(half * 2, Math.max(b.x1 - b.x0, b.y1 - b.y0) / 2 + 4 * sc.spacing);
    fly(viewFor({ x0: x[i] - half, y0: y[i] - half, x1: x[i] + half, y1: y[i] + half }, rel ?? MAX_ZOOM));
  }

  function relZoom() {
    return viewRef.current.k / fitKRef.current;
  }

  /** A cloud border in screen pixels at the current zoom. */
  function padPx(role: keyof typeof PAD): number {
    const sc = sceneRef.current;
    return Math.max(PAD[role], Math.min(PAD_MAX[role], sc ? PAD_SPACING[role] * sc.spacing * viewRef.current.k : 0));
  }

  /** The clouds drawn around the focus for bearings: at every level above it, the siblings of the
   *  cloud the trail passes through, outermost first. */
  function contextClouds(sc: Scene, L: number): number[] {
    const out: number[] = [];
    const chain = regionChain(sc.data, L).filter((r) => r === sc.named[r]);
    for (let q = 0; q < chain.length - 1; q++) for (const c of sc.kids[chain[q]]) if (c !== chain[q + 1]) out.push(c);
    return out;
  }

  /** The cloud at a screen point: a sub-cloud of the focus first (the smallest that holds it), then
   *  the greyed clouds around, innermost level first. -1 for open ground. */
  function cloudAt(sc: Scene, px: number, py: number): number {
    const t = viewRef.current;
    const wx = t.invertX(px), wy = t.invertY(py);
    const L = levelRef.current;
    const pick = (list: number[], pad: number) => {
      let best = -1, area = Infinity;
      for (const c of list) {
        const h = sc.hullOf[c];
        if (!h.length || !onShape(h, wx, wy, pad / t.k)) continue;
        const b = sc.data.regions[c].box;
        const a = (b[2] - b[0] + 1) * (b[3] - b[1] + 1);
        if (a < area) {
          area = a;
          best = c;
        }
      }
      return best;
    };
    const chain = regionChain(sc.data, L).filter((r) => r === sc.named[r]);
    // On or beside a point, its own cloud: hulls of uneven groups can overlap, points never do.
    const near = nearest(sc, wx, wy, 12 / t.k);
    if (near >= 0) {
      const own = sc.chain[near].map((r) => sc.named[r]);
      for (let q = chain.length - 1; q >= 0; q--) {
        const at = own.indexOf(chain[q]);
        if (at < 0) continue;
        const next = own.slice(at + 1).find((r) => r !== chain[q]);
        if (next !== undefined && next !== chain[q + 1] && sc.kids[chain[q]].includes(next)) return next;
        break;
      }
    }
    const kid = pick(sc.kids[L], padPx("child"));
    if (kid >= 0) return kid;
    for (let q = chain.length - 2; q >= 0; q--) {
      const c = pick(sc.kids[chain[q]].filter((r) => r !== chain[q + 1]), padPx("context"));
      if (c >= 0) return c;
    }
    return -1;
  }

  function onFocusHull(sc: Scene, px: number, py: number): boolean {
    const L = levelRef.current;
    if (L <= 0) return false;
    const t = viewRef.current;
    return onShape(sc.shapes[L], t.invertX(px), t.invertY(py), padPx("focus") / t.k);
  }

  /** After a zoom by hand: out past the focused cloud's frame goes up a level; in on a sub-cloud,
   *  with the pointer on it, goes into it. The camera is left where the hand put it. */
  function levelByZoom(px: number, py: number, zoomingIn: boolean) {
    const sc = sceneRef.current;
    if (!sc) return;
    const L = levelRef.current;
    const k = viewRef.current.k;
    if (!zoomingIn && L > 0 && k < frameK(L) * POP_AT) {
      focusCloud(parentOf(sc, L), false);
      return;
    }
    if (zoomingIn) {
      const c = cloudAt(sc, px, py);
      if (c >= 0 && sc.kids[L].includes(c) && k >= frameK(c) * ENTER_AT) focusCloud(c, false);
    }
  }

  function paint() {
    frameRef.current = 0;
    const sc = sceneRef.current;
    const canvas = canvasRef.current;
    if (!sc || !canvas) return;
    const ctx = canvas.getContext("2d")!;
    const dpr = Math.min(2, window.devicePixelRatio || 1);
    const { width, height } = sizeRef.current;
    const t = viewRef.current;
    const theme = themeRef.current;
    const th = THEMES[theme];
    const { x, y, cls } = sc.data.nodes;
    const z = relZoom();
    const L = levelRef.current;
    const mask = inFocus(sc);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.fillStyle = th.ground;
    ctx.fillRect(0, 0, width, height);

    // What is lit: a path, or a declaration's neighbourhood.
    const sel = selectedRef.current;
    const hov = hoverRef.current;
    const focusNode = hov >= 0 ? hov : sel;
    const chain = pathRef.current;
    let lit: Uint8Array | null = null;
    if (chain) {
      lit = new Uint8Array(sc.n);
      for (const i of chain) lit[i] = 1;
      if (hov >= 0) lit[hov] = 1;
    } else if (focusNode >= 0) {
      lit = new Uint8Array(sc.n);
      lit[focusNode] = 1;
      for (const j of sc.out[focusNode]) lit[j] = 1;
      for (const j of sc.inn[focusNode]) lit[j] = 1;
    }

    // Marks grow a little as the camera goes in, never into blobs.
    const grow = Math.pow(z, 0.42);
    const radius = [Math.min(2.3 * grow, 7.5), Math.min(1.9 * grow, 6.2), Math.min(1.45 * grow, 4.8)];
    const resultR = Math.min(4.2 * grow, 11);
    const x0 = t.invertX(-40), x1 = t.invertX(width + 40), y0 = t.invertY(-40), y1 = t.invertY(height + 40);
    const styles = sc.styles[theme];
    const styleOf = sc.styleOf[theme];
    ctx.setTransform(dpr * t.k, 0, 0, dpr * t.k, dpr * t.x, dpr * t.y);
    const k = t.k;

    // ---- clouds
    const paints = sc.paint[theme];
    const hot = hoverCloudRef.current >= 0 ? hoverCloudRef.current : kbRef.current;
    const visible = (r: number) => {
      const b = sc.data.regions[r].box;
      return !(b[2] < x0 || b[0] > x1 || b[3] < y0 || b[1] > y1);
    };
    const trace = (pieces: Float64Array[]) => {
      ctx.beginPath();
      for (const p of pieces) {
        ctx.moveTo(p[0], p[1]);
        for (let q = 2; q < p.length; q += 2) ctx.lineTo(p[q], p[q + 1]);
        if (p.length === 2) ctx.lineTo(p[0] + 1e-3, p[1]);
        ctx.closePath();
      }
    };
    /** A cloud: its convex outline with a round border `pad` pixels wide, flat `fill`, and an edge
     *  `edgeW` pixels wide round the outside. */
    const cloud = (r: number, pad: number, fill: string, edge?: string, edgeW = 0) => {
      const pieces = sc.hullOf[r];
      if (!pieces.length || !visible(r)) return;
      trace(pieces);
      if (edge && edgeW > 0) {
        ctx.lineWidth = (2 * pad + 2 * edgeW) / k;
        ctx.strokeStyle = edge;
        ctx.stroke();
      }
      ctx.lineWidth = (2 * pad) / k;
      ctx.strokeStyle = fill;
      ctx.fillStyle = fill;
      ctx.stroke();
      ctx.fill();
    };
    ctx.lineJoin = "round";
    ctx.lineCap = "round";
    // Around the focus, for bearings: flat slices of the ground edged by a hairline, the one under
    // the pointer a shade darker with a heavier edge (the atlas universe map's regions).
    for (const r of contextClouds(sc, L)) {
      const pr = paints[r];
      const on = r === hot;
      cloud(r, padPx("context"), on ? pr.greyHot : pr.grey, on ? pr.greyEdge : pr.greyLine, on ? 1.4 : 0.75);
    }
    // The focused cloud: one quiet field, its whole convex outline edged crisply.
    if (L > 0) cloud(L, padPx("focus"), paints[L].focus, paints[L].edge, 1.25);
    // Its parts: each a flat tint of its topic colour, neighbours in different tints, edged by a
    // hairline; their own parts drawn as hairlines inside them.
    const kids = sc.kids[L];
    const shadeOf = shades(sc, L);
    const partFill = new Map<number, string>();
    for (const c of kids) {
      const pc = paints[c];
      const on = c === hot;
      const fill = on ? pc.hot : pc.shade[shadeOf.get(c) ?? 0];
      partFill.set(c, fill);
      cloud(c, padPx("child"), fill, on ? pc.edge : pc.line, on ? 1.8 : 0.9);
    }
    for (const c of kids) {
      for (const g of sc.kids[c]) {
        const b = sc.data.regions[g].box;
        if (Math.max(b[2] - b[0], b[3] - b[1]) * k < 46) continue;
        cloud(g, padPx("inner"), partFill.get(c)!, paints[g].inner, 0.8);
      }
    }

    // ---- declarations
    // Inside the focus, the points of its parts are a light texture until the camera is close, so
    // the names lead; the focused cloud's own points (all of them, at a leaf) are drawn whole.
    const spacingPx = sc.spacing * k;
    const texture = Math.max(0.2, Math.min(0.5, (spacingPx - 3) / 30));
    const drawMarks = (pass: "dim" | "lit" | "all", alpha: number) => {
      const ring = radius[ARCHIVE] >= 3.4;
      // Batch by style: one path per colour.
      const buckets = new Map<number, number[]>();
      for (let i = 0; i < sc.n; i++) {
        if (sc.isResult[i]) continue;
        if (mask && !mask[i]) continue;
        if (pass === "dim" && lit![i]) continue;
        if (pass === "lit" && !lit![i]) continue;
        if (x[i] < x0 || x[i] > x1 || y[i] < y0 || y[i] > y1) continue;
        const open = pass === "lit" || sc.leafOf[i] === L ? 1 : 0;
        const s = (styleOf[i] * 4 + cls[i]) * 2 + open;
        let b = buckets.get(s);
        if (!b) buckets.set(s, (b = []));
        b.push(i);
      }
      for (const [s, list] of buckets) {
        const open = s & 1;
        const c = (s >> 1) & 3;
        const st = styles[s >> 3];
        const r = (radius[c] * (open ? 1 : 0.85)) / k;
        ctx.globalAlpha = alpha * (open ? 1 : texture);
        ctx.beginPath();
        for (const i of list) {
          ctx.moveTo(x[i] + r, y[i]);
          ctx.arc(x[i], y[i], r, 0, Math.PI * 2);
        }
        if (c === ARCHIVE && ring && st.ring && open) {
          ctx.fillStyle = th.ground;
          ctx.fill();
          ctx.lineWidth = Math.max(1 / k, r * 0.32);
          ctx.strokeStyle = st.ring;
          ctx.stroke();
        } else {
          ctx.fillStyle = st.fill;
          ctx.fill();
        }
      }
      ctx.globalAlpha = 1;
    };
    if (lit) drawMarks("dim", theme === "dark" ? 0.3 : 0.32);
    else drawMarks("all", 1);

    // Uses and users of the lit declaration: thin curves to those in view inside the focused cloud;
    // the rest are gathered by the cloud they sit in, as a short stub toward it with a count.
    const curve = (a: number, b: number, bend: number) => {
      const mx = (x[a] + x[b]) / 2, my = (y[a] + y[b]) / 2;
      const dx = x[b] - x[a], dy = y[b] - y[a];
      ctx.moveTo(x[a], y[a]);
      ctx.quadraticCurveTo(mx - dy * bend, my + dx * bend, x[b], y[b]);
    };
    ctx.lineCap = "butt";
    stubsRef.current = [];
    if (chain) {
      ctx.beginPath();
      for (let s = 1; s < chain.length; s++) curve(chain[s - 1], chain[s], 0.12);
      ctx.strokeStyle = th.path;
      ctx.lineWidth = 2.2 / k;
      ctx.globalAlpha = 0.85;
      ctx.stroke();
      ctx.globalAlpha = 1;
    } else if (focusNode >= 0) {
      const sx0 = t.invertX(8), sx1 = t.invertX(width - 8), sy0 = t.invertY(8), sy1 = t.invertY(height - 8);
      const near = (j: number) => (!mask || !!mask[j]) && x[j] >= sx0 && x[j] <= sx1 && y[j] >= sy0 && y[j] <= sy1;
      const far = new Map<number, { uses: number; users: number; x: number; y: number }>();
      const away = (j: number, use: boolean) => {
        const g = awayCloud(sc, L, j);
        let e = far.get(g);
        if (!e) far.set(g, (e = { uses: 0, users: 0, x: 0, y: 0 }));
        if (use) e.uses++;
        else e.users++;
        e.x += x[j];
        e.y += y[j];
      };
      ctx.lineWidth = 1.1 / k;
      ctx.globalAlpha = 0.6;
      ctx.beginPath();
      for (const j of sc.out[focusNode]) if (near(j)) curve(focusNode, j, 0.14); else away(j, true);
      ctx.strokeStyle = th.uses;
      ctx.stroke();
      ctx.beginPath();
      for (const j of sc.inn[focusNode]) if (near(j)) curve(j, focusNode, 0.14); else away(j, false);
      ctx.strokeStyle = th.users;
      ctx.stroke();
      ctx.globalAlpha = 1;
      stubsRef.current = stubsFor(sc, focusNode, far);
      // Only those in view are lit.
      for (let j = 0; j < sc.n; j++) if (lit![j] && j !== focusNode && !near(j)) lit![j] = 0;
    }
    if (lit) drawMarks("lit", 1);

    // Numbered results: larger, with a ring in ink; Theorem 6.2 twice ringed.
    const main = sc.data.main, open = sc.data.open;
    for (const key of Object.keys(sc.data.nodes.result)) {
      const i = +key;
      if (x[i] < x0 || x[i] > x1 || y[i] < y0 || y[i] > y1) continue;
      // Outside the focused cloud only its slices are drawn, for bearings.
      if (mask && !mask[i]) continue;
      ctx.globalAlpha = lit && !lit[i] ? 0.3 : 1;
      const r = (i === main ? resultR * 1.25 : i === open ? resultR * 1.45 : resultR) / k;
      ctx.beginPath();
      ctx.arc(x[i], y[i], r, 0, Math.PI * 2);
      if (i === open) {
        ctx.fillStyle = th.ground;
        ctx.fill();
        ctx.setLineDash([3 / k, 2.2 / k]);
        ctx.lineWidth = 2.2 / k;
        ctx.strokeStyle = th.open;
        ctx.stroke();
        ctx.setLineDash([]);
        ctx.beginPath();
        ctx.arc(x[i], y[i], r + 3.2 / k, 0, Math.PI * 2);
        ctx.lineWidth = 1 / k;
        ctx.stroke();
        continue;
      }
      ctx.fillStyle = styles[styleOf[i]].fill;
      ctx.fill();
      ctx.lineWidth = 1.4 / k;
      ctx.strokeStyle = th.ground;
      ctx.stroke();
      ctx.beginPath();
      ctx.arc(x[i], y[i], r + 1.6 / k, 0, Math.PI * 2);
      ctx.lineWidth = 1.1 / k;
      ctx.strokeStyle = th.ink;
      ctx.stroke();
      if (i === main) {
        ctx.beginPath();
        ctx.arc(x[i], y[i], r + 4.2 / k, 0, Math.PI * 2);
        ctx.lineWidth = 0.9 / k;
        ctx.stroke();
      }
    }
    ctx.globalAlpha = 1;
    // The steps of a chain.
    if (chain) {
      ctx.beginPath();
      for (const i of chain) {
        if (sc.isResult[i]) continue;
        const r = (radius[cls[i]] + 2) / k;
        ctx.moveTo(x[i] + r, y[i]);
        ctx.arc(x[i], y[i], r, 0, Math.PI * 2);
      }
      ctx.lineWidth = 1.4 / k;
      ctx.strokeStyle = th.path;
      ctx.stroke();
    }
    // The selected declaration.
    if (sel >= 0) {
      const r = (sc.isResult[sel] ? resultR * 1.3 + 4 : radius[cls[sel]] + 3.5) / k;
      ctx.beginPath();
      ctx.arc(x[sel], y[sel], r, 0, Math.PI * 2);
      ctx.lineWidth = 1.8 / k;
      ctx.strokeStyle = th.ink;
      ctx.stroke();
    }
    const marks = updateLabels(sc, lit, mask, radius, resultR, partFill);
    // In screen pixels: the leaders of names set beside their clouds, and the stubs of uses that
    // lead out of view, each only with its name on the map.
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.lineCap = "round";
    ctx.lineWidth = 1;
    ctx.strokeStyle = th.muted;
    ctx.globalAlpha = 0.7;
    ctx.beginPath();
    for (const [ax, ay, bx, by] of marks.leaders) {
      ctx.moveTo(ax, ay);
      ctx.lineTo(bx, by);
    }
    ctx.stroke();
    ctx.globalAlpha = 1;
    const arrows: { text: string; pts: number[] }[] = [];
    for (const s of stubsRef.current) {
      if (!marks.stubs.has(s.region) || s.pts.length < 4) continue;
      arrows.push({ text: s.text, pts: s.pts });
      ctx.strokeStyle = s.uses ? th.uses : th.users;
      ctx.lineWidth = 1.4;
      ctx.setLineDash([2, 3]);
      ctx.beginPath();
      ctx.moveTo(s.pts[0], s.pts[1]);
      for (let q = 2; q < s.pts.length; q += 2) ctx.lineTo(s.pts[q], s.pts[q + 1]);
      ctx.stroke();
      ctx.setLineDash([]);
      // An arrowhead at the far end, pointing the way the stub arrives.
      const hx = s.hx, hy = s.hy, hs = 6;
      ctx.fillStyle = ctx.strokeStyle;
      ctx.beginPath();
      ctx.moveTo(s.x + hx * 2, s.y + hy * 2);
      ctx.lineTo(s.x - hx * hs - hy * hs * 0.55, s.y - hy * hs + hx * hs * 0.55);
      ctx.lineTo(s.x - hx * hs + hy * hs * 0.55, s.y - hy * hs - hx * hs * 0.55);
      ctx.closePath();
      ctx.fill();
    }
    // For the tests: the stubs as drawn, in map pixels.
    if (wrapRef.current) (wrapRef.current as HTMLDivElement & { __arrows?: unknown }).__arrows = arrows;
  }

  /** Whether a declaration is named and clickable on its own: it belongs to the focused cloud
   *  itself rather than to one of its sub-clouds (in a cloud with no sub-clouds, every one). Above
   *  that, a click goes into the sub-cloud that holds it. */
  function pointOpen(sc: Scene, i: number): boolean {
    return sc.leafOf[i] === levelRef.current;
  }

  /** A cloud's outline on screen, as one convex polygon (x, y pairs). */
  function screenHull(sc: Scene, r: number): Float64Array {
    const t = viewRef.current;
    const h = sc.hullOf[r][0];
    if (!h) return new Float64Array(0);
    const out = new Float64Array(h.length);
    for (let q = 0; q < h.length; q += 2) {
      out[q] = t.applyX(h[q]);
      out[q + 1] = t.applyY(h[q + 1]);
    }
    return out;
  }

  /** Three tints for the focused cloud's parts, so that no two neighbouring parts share one. */
  function shades(sc: Scene, L: number): Map<number, number> {
    const c = shadeRef.current;
    if (c.scene === sc && c.level === L) return c.map;
    const kids = sc.kids[L].slice().sort((a, b) => sc.data.regions[b].n - sc.data.regions[a].n);
    const map = new Map<number, number>();
    const gap = 4 * sc.spacing;
    const near = (a: number, b: number) => {
      const p = sc.data.regions[a].box, q = sc.data.regions[b].box;
      return p[0] - gap < q[2] && q[0] - gap < p[2] && p[1] - gap < q[3] && q[1] - gap < p[3];
    };
    for (const k of kids) {
      const used = [0, 0, 0];
      for (const [o, s] of map) if (near(k, o)) used[s]++;
      let best = 0;
      for (let s = 1; s < 3; s++) if (used[s] < used[best]) best = s;
      map.set(k, best);
    }
    shadeRef.current = { scene: sc, level: L, map };
    return map;
  }

  /** The cloud on the map that holds a declaration outside the view: the sibling, at the level
   *  where its chain leaves the trail, of the cloud the trail goes on through. */
  function awayCloud(sc: Scene, L: number, j: number): number {
    const trail = regionChain(sc.data, L).filter((r) => r === sc.named[r]);
    const own = sc.chain[j].map((r) => sc.named[r]);
    for (let q = trail.length - 1; q >= 0; q--) {
      const at = own.indexOf(trail[q]);
      if (at < 0) continue;
      const next = own.slice(at + 1).find((r) => r !== trail[q] && sc.kids[trail[q]].includes(r));
      return next ?? trail[q];
    }
    return 0;
  }

  /** Stubs for the uses of a declaration that lead out of view: one per cloud they sit in, the
   *  largest first, from the declaration toward that cloud. Their routes are drawn by routeStub once
   *  the names are placed. */
  function stubsFor(sc: Scene, from: number, far: Map<number, { uses: number; users: number; x: number; y: number }>): Stub[] {
    const t = viewRef.current;
    const ax = t.applyX(sc.data.nodes.x[from]), ay = t.applyY(sc.data.nodes.y[from]);
    const list = [...far.entries()].sort((a, b) => b[1].uses + b[1].users - (a[1].uses + a[1].users)).slice(0, 6);
    const out: Stub[] = [];
    for (const [region, e] of list) {
      const n = e.uses + e.users;
      const tx = t.applyX(e.x / n), ty = t.applyY(e.y / n);
      let ux = tx - ax, uy = ty - ay;
      const len = Math.hypot(ux, uy);
      if (len < 1) continue;
      ux /= len;
      uy /= len;
      const label = sc.data.regions[region].label;
      const text = e.uses && e.users ? `Uses ${fmt.format(e.uses)}, used by ${fmt.format(e.users)}, in ${label}` : e.uses ? `Uses ${fmt.format(e.uses)} in ${label}` : `Used by ${fmt.format(e.users)} in ${label}`;
      out.push({ region, from, uses: e.uses, users: e.users, text, ux, uy, len, x: ax, y: ay, side: "right", pts: [], hx: ux, hy: uy });
    }
    return out;
  }

  /** A stub's route: from beside its declaration out past the focused cloud's border, inside the
   *  map's frame, turned and bent as little as keeps it clear of `boxes` (the names on the map).
   *  Sets the stub's points, end, arrival direction and the side its count goes on. */
  function routeStub(sc: Scene, s: Stub, boxes: Box[], start: number) {
    const t = viewRef.current;
    const { width, height } = sizeRef.current;
    const ins = insets();
    const L = levelRef.current;
    const ax = t.applyX(sc.data.nodes.x[s.from]), ay = t.applyY(sc.data.nodes.y[s.from]);
    const hull = L > 0 ? screenHull(sc, L) : null;
    const sign = hull && hull.length >= 6 ? orient(hull) : 1;
    const pad = padPx("focus");
    const lim = (lo: number, hi: number, u: number, p: number) => (u > 0 ? (hi - p) / u : u < 0 ? (lo - p) / u : Infinity);
    const base = Math.atan2(s.uy, s.ux);
    const N = 22;
    let best: { pts: number[]; hits: number; x: number; y: number; hx: number; hy: number } | null = null;
    for (const [turn, bend] of STUB_TRIES) {
      const a = base + (turn * Math.PI) / 180;
      const ux = Math.cos(a), uy = Math.sin(a);
      // Out to the focused cloud's border and a little beyond, inside the map's frame.
      let d = 70;
      if (hull && hull.length >= 6) {
        for (d = 20; d < 2000; d += 6) if (signedIn(hull, ax + ux * d, ay + uy * d, sign) < -pad - 4) break;
        d += 22;
      }
      d = Math.min(d, Math.max(s.len, 70), lim(ins.left + 12, width - ins.right - 12, ux, ax), lim(ins.top + 12, height - ins.bottom - 12, uy, ay));
      if (d < start + 24) continue;
      const ex = ax + ux * d, ey = ay + uy * d;
      const cx = (ax + ex) / 2 - uy * bend * d, cy = (ay + ey) / 2 + ux * bend * d;
      const pts: number[] = [];
      let inFrame = true;
      for (let q = 0; q <= N; q++) {
        const u = q / N, v = 1 - u;
        const px = v * v * ax + 2 * v * u * cx + u * u * ex, py = v * v * ay + 2 * v * u * cy + u * u * ey;
        if (Math.hypot(px - ax, py - ay) < start && q < N) continue;
        if (px < 6 || py < 6 || px > width - 6 || py > height - 6) inFrame = false;
        pts.push(px, py);
      }
      if (!inFrame || pts.length < 6) continue;
      let hits = 0;
      for (let q = 2; q < pts.length && hits < 99; q += 2) {
        for (const o of boxes) if (segMeetsBox(pts[q - 2], pts[q - 1], pts[q], pts[q + 1], o)) hits++;
      }
      if (!best || hits < best.hits) {
        const hl = Math.hypot(ex - cx, ey - cy) || 1;
        best = { pts, hits, x: ex, y: ey, hx: (ex - cx) / hl, hy: (ey - cy) / hl };
        if (!hits) break;
      }
    }
    if (!best) {
      const ex = ax + s.ux * (start + 30), ey = ay + s.uy * (start + 30);
      best = { pts: [ax + s.ux * start, ay + s.uy * start, ex, ey], hits: 0, x: ex, y: ey, hx: s.ux, hy: s.uy };
    }
    s.pts = best.pts;
    s.x = best.x;
    s.y = best.y;
    s.hx = best.hx;
    s.hy = best.hy;
    s.side = Math.abs(best.hx) >= Math.abs(best.hy) ? (best.hx > 0 ? "right" : "left") : best.hy > 0 ? "below" : "above";
  }

  function updateLabels(sc: Scene, lit: Uint8Array | null, mask: Uint8Array | null, radius: number[], resultR: number, partFill: Map<number, string>) {
    const layer = layerRef.current;
    const marks = { leaders: [] as [number, number, number, number][], stubs: new Set<number>() };
    if (!layer) return marks;
    const { width, height } = sizeRef.current;
    const t = viewRef.current;
    const z = relZoom();
    const regions = sc.data.regions;
    const specs: LabelSpec[] = [];
    const L = levelRef.current;
    const hot = hoverCloudRef.current >= 0 ? hoverCloudRef.current : kbRef.current;
    const chainNow = pathRef.current;
    const theme = themeRef.current;
    const paints = sc.paint[theme];
    const ground = THEMES[theme].ground;
    const field = L > 0 ? paints[L].focus : ground;
    // The focused cloud's parts, each named inside itself with its second line when there is room.
    if (!chainNow) {
      const partHulls = new Map(sc.kids[L].map((c) => [c, screenHull(sc, c)] as const));
      for (const c of sc.kids[L]) {
        const r = regions[c];
        const [bx0, by0, bx1, by1] = r.box;
        const s = Math.max(bx1 - bx0, by1 - by0) * t.k;
        if (s < 18 && c !== hot) continue;
        const sx = t.applyX(r.at[0]), sy = t.applyY(r.at[1]);
        if (t.applyX(bx1) < 0 || t.applyX(bx0) > width || t.applyY(by1) < 0 || t.applyY(by0) > height) continue;
        const tier = L === 0 ? "a" : s > 260 ? "b" : "c";
        const sub = r.sub ? r.sub : tier === "c" ? undefined : plural(r.n, "declaration", "declarations");
        specs.push({
          id: `r${c}`, kind: "region", tier, text: r.label, sub, x: sx, y: sy, anchor: "centre",
          priority: PRI.region + (c === hot ? 5e6 : 0) + (tier === "a" ? 3e6 : tier === "b" ? 2e6 : 1e6) + r.n,
          tone: r.tone, region: c, faint: !!lit, hot: c === hot, halo: partFill.get(c),
          fit: { poly: partHulls.get(c)!, grow: padPx("child"), min: tier === "a" ? 0.58 : tier === "b" ? 0.62 : 0.75, callout: true, sub: "keep",
            avoid: sc.kids[L].filter((o) => o !== c).map((o) => partHulls.get(o)!) },
        });
      }
      // Their own parts, once they are large on screen: a small name inside each, the third level.
      for (const c of L > 0 ? sc.kids[L] : []) {
        for (const g of sc.kids[c]) {
          const r = regions[g];
          const b = r.box;
          if (Math.min(b[2] - b[0], b[3] - b[1]) * t.k < 110) continue;
          if (t.applyX(b[2]) < 0 || t.applyX(b[0]) > width || t.applyY(b[3]) < 0 || t.applyY(b[1]) > height) continue;
          specs.push({
            id: `g${g}`, kind: "region", tier: "g", text: r.label, x: t.applyX(r.at[0]), y: t.applyY(r.at[1]), anchor: "centre",
            priority: 1e3 + r.n, tone: r.tone, region: g, faint: !!lit, hot: g === hot, halo: partFill.get(c),
            fit: { poly: screenHull(sc, g), grow: padPx("inner"), min: 0.9, callout: false, sub: "drop" },
          });
        }
      }
      if (L > 0) {
        // The focused cloud's own name, quietly, along its top edge: the context the parts sit in.
        const r = regions[L];
        // Centred on its line, so half a line above the border as well.
        const sx = t.applyX((r.box[0] + r.box[2]) / 2), sy = t.applyY(r.box[1]) - padPx("focus") - 14;
        if (sy > 0 && sy < height) {
          specs.push({ id: `q${L}`, kind: "region", tier: "q", text: r.label, x: sx, y: sy, anchor: "centre", priority: PRI.region - 1, region: L, faint: true });
        }
        // The clouds beside it, named quietly inside what shows of them, in whatever room is left.
        const trail = regionChain(sc.data, L).filter((q) => q === sc.named[q]);
        const parent = trail[trail.length - 2] ?? 0;
        for (const c of sc.kids[parent]) {
          if (c === L) continue;
          const b = regions[c].box;
          if (Math.max(b[2] - b[0], b[3] - b[1]) * t.k + 2 * padPx("context") < 60) continue;
          if (t.applyX(b[2]) < 0 || t.applyX(b[0]) > width || t.applyY(b[3]) < 0 || t.applyY(b[1]) > height) continue;
          specs.push({
            id: `x${c}`, kind: "region", tier: "x", text: regions[c].label, x: t.applyX(regions[c].at[0]), y: t.applyY(regions[c].at[1]), anchor: "centre",
            priority: 10 + regions[c].n * 1e-3, region: c, faint: !!lit, hot: c === hot, halo: c === hot ? paints[c].greyHot : paints[c].grey,
            fit: { poly: screenHull(sc, c), grow: padPx("context"), min: 0.86, callout: true, sub: "drop" },
          });
        }
      }
    }
    // Numbered results: Theorem 6.2 and Hypothesis 6.1 at the whole proof; inside a cloud, those
    // it holds, unless their sub-cloud is already named.
    const { x, y } = sc.data.nodes;
    const namedHeads = new Set(specs.map((sp) => (sp.region !== undefined && sp.tier !== "q" && sp.tier !== "x" ? regions[sp.region].head : undefined)).filter((h) => h !== undefined));
    for (const key of Object.keys(sc.data.nodes.result)) {
      const i = +key;
      const isSel = i === selectedRef.current;
      const anchor = i === sc.data.main || i === sc.data.open;
      const inside = !mask || !!mask[i];
      if (!isSel && namedHeads.has(i) && !(anchor && L === 0)) continue;
      if (!inside) continue;
      if (!isSel && L === 0 && !anchor && z < 1.7) continue;
      const sx = t.applyX(x[i]), sy = t.applyY(y[i]);
      if (sx < -10 || sx > width + 10 || sy < -10 || sy > height + 10) continue;
      const res = sc.data.nodes.result[i];
      const words = i === sc.data.open ? "The open premise" : res.title;
      specs.push({
        id: `n${i}`, kind: "result", tier: "r", text: res.label, sub: words, x: sx + resultR + 7, y: sy, anchor: "left", r: resultR + 3,
        priority: (isSel ? PRI.focus : i === sc.data.main ? PRI.main + 1 : anchor ? PRI.main : PRI.result) + (sc.data.nodes.cites[i] ?? 0),
        node: i, open: i === sc.data.open, halo: L === 0 ? partFill.get(sc.kids[0].find((c) => sc.chain[i].includes(c)) ?? -1) ?? ground : field,
        dim: !!lit && !lit[i],
      });
    }
    // Declarations of the focused cloud itself: plain titles first, Lean names once there is room.
    // In a chain, or around a selection, every lit step in view is named.
    const spacingPx = sc.spacing * t.k;
    {
      const x0 = t.invertX(0), x1 = t.invertX(width), y0 = t.invertY(0), y1 = t.invertY(height);
      const names = spacingPx > 16;
      const cand: number[] = [];
      for (let i = 0; i < sc.n; i++) {
        if (sc.isResult[i]) continue;
        if (x[i] < x0 || x[i] > x1 || y[i] < y0 || y[i] > y1) continue;
        const open = pointOpen(sc, i);
        if (!open && !(lit && lit[i])) continue;
        const inside = !mask || !!mask[i];
        if (!inside) continue;
        const named = !!sc.data.nodes.title[i] || names;
        if (lit) {
          if (!lit[i] && !(open && named && !chainNow)) continue;
        } else if (!open || !named) continue;
        cand.push(i);
      }
      const onChain = new Set(chainNow ?? []);
      const score = (i: number) => (i === selectedRef.current ? PRI.focus : 0) + (onChain.has(i) ? 8e6 : 0) + (lit && lit[i] ? 4e5 : 0) + (sc.data.nodes.title[i] ? 2e5 : 0) + (sc.data.nodes.cls[i] === AUTHOR ? 1e5 : 0) + sc.data.nodes.cites[i];
      cand.sort((a, b) => score(b) - score(a));
      for (const i of cand.slice(0, 300)) {
        const lab = nodeLabel(sc.data, i);
        const r = radius[sc.data.nodes.cls[i]];
        specs.push({
          id: `n${i}`, kind: "node", tier: lab.plain ? "p" : "m", text: lab.text, x: t.applyX(x[i]) + r + 4, y: t.applyY(y[i]),
          anchor: "left", r, priority: score(i), node: i, dim: !!lit && !lit[i], halo: pointOpen(sc, i) ? field : partFill.get(sc.kids[L].find((c) => sc.chain[i].includes(c)) ?? -1) ?? field,
        });
      }
    }
    // Numbered results' marks are kept clear of names, as the controls are.
    const keep: { x0: number; y0: number; x1: number; y1: number }[] = [];
    for (const key of Object.keys(sc.data.nodes.result)) {
      const i = +key;
      if (mask && !mask[i]) continue;
      const sx = t.applyX(x[i]), sy = t.applyY(y[i]), rr = resultR * 1.5 + 3;
      if (sx > -rr && sx < width + rr && sy > -rr && sy < height + rr) keep.push({ x0: sx - rr, y0: sy - rr, x1: sx + rr, y1: sy + rr });
    }
    const chrome = reserved();
    const placed = placeLabels(specs, width, height, chrome, t.k, keep);
    // Uses that lead out of view: each stub routed clear of the names now placed and of the chrome,
    // then a count at its end, which goes to that cloud, clear of them and of the stubs before it.
    if (stubsRef.current.length) {
      const taken: Box[] = [...chrome, ...keep, ...placed.flatMap((p) => (p.box ? [p.box] : []))];
      const start = 14 + (sc.isResult[stubsRef.current[0].from] ? resultR * 1.3 : radius[sc.data.nodes.cls[stubsRef.current[0].from]]);
      for (const s of stubsRef.current) {
        routeStub(sc, s, taken, start);
        const got: Placed[] = placeLabels([{
          id: `s${s.region}`, kind: "stub", tier: "s", text: s.text, x: s.x, y: s.y, anchor: "left", side: s.side,
          priority: PRI.result - 10 + s.uses + s.users, region: s.region, halo: ground,
        }], width, height, taken, t.k);
        if (!got.length) continue;
        placed.push(got[0]);
        if (got[0].box) taken.push(got[0].box);
        // Later stubs keep off this one's line too.
        for (let q = 0; q < s.pts.length; q += 2) taken.push({ x0: s.pts[q] - 3, y0: s.pts[q + 1] - 3, x1: s.pts[q] + 3, y1: s.pts[q + 1] + 3 });
      }
    }
    // Write the overlay: reuse elements, fade the rest out.
    const seen = new Set<string>();
    for (const p of placed) {
      seen.add(p.spec.id);
      let el = labelEls.current.get(p.spec.id);
      if (!el) {
        const button = document.createElement("button");
        button.type = "button";
        el = button;
        el.className = "cl-label";
        el.tabIndex = -1;
        const spec = p.spec;
        el.addEventListener("click", (e) => {
          e.stopPropagation();
          if (spec.region !== undefined) {
            if (spec.region !== levelRef.current) focusCloud(spec.region);
          } else if (spec.node !== undefined) choose(spec.node, !pointOpen(sceneRef.current!, spec.node));
        });
        el.addEventListener("pointerenter", () => {
          if (spec.region !== undefined && spec.region !== levelRef.current) hoverCloudRef.current = spec.region;
          else if (spec.node !== undefined && pointOpen(sceneRef.current!, spec.node)) hoverRef.current = spec.node;
          schedule();
        });
        el.addEventListener("pointerleave", () => {
          hoverCloudRef.current = -1;
          hoverRef.current = -1;
          schedule();
        });
        layer.appendChild(el);
        labelEls.current.set(p.spec.id, el);
      }
      const s = p.spec;
      const sub = p.sub ? s.sub : undefined;
      const cls = `cl-label cl-label--${s.kind} cl-tier-${s.tier}${s.faint ? " is-faint" : ""}${s.dim ? " is-dim" : ""}${s.open ? " is-open" : ""}${s.hot ? " is-hot" : ""}${p.leader ? " is-callout" : ""}`;
      if (el.className !== cls + " is-on") el.className = cls + " is-on";
      if (el.dataset.text !== s.text + "|" + (sub ?? "")) {
        el.innerHTML = sub ? `<span class="cl-label__t"></span><span class="cl-label__s"></span>` : `<span class="cl-label__t"></span>`;
        // A name breaks only between words, never after a hyphen or dash, as it was measured.
        const t0 = el.firstChild as HTMLElement;
        if (/[-–—]/.test(s.text)) {
          s.text.split(" ").forEach((word, q) => {
            if (q) t0.appendChild(document.createTextNode(" "));
            const w = document.createElement("span");
            w.className = "cl-word";
            w.textContent = word;
            t0.appendChild(w);
          });
        } else t0.textContent = s.text;
        if (sub) (el.lastChild as HTMLElement).textContent = sub;
        el.dataset.text = s.text + "|" + (sub ?? "");
      }
      if (s.tone !== undefined && s.tone >= 0) el.style.setProperty("--tone", sc.toneCss[theme][s.tone]);
      else el.style.removeProperty("--tone");
      el.style.setProperty("--halo", p.leader ? ground : s.halo ?? ground);
      el.style.setProperty("--s", String(+p.scale.toFixed(3)));
      el.style.transform = `translate(${Math.round(p.x)}px, ${Math.round(p.y)}px)`;
      el.style.maxWidth = `${p.maxW}px`;
    }
    for (const [id, el] of labelEls.current) {
      if (!seen.has(id) && el.classList.contains("is-on")) el.classList.remove("is-on");
    }
    // The placement measured text on a canvas; check it against the type as set. In order of
    // importance, a name that crosses the map's edge or touches a name already kept is hidden.
    const kept: DOMRect[] = [];
    const frame = layer.getBoundingClientRect();
    for (const p of placed) {
      const el = labelEls.current.get(p.spec.id)!;
      const b = el.getBoundingClientRect();
      const out = b.left < frame.left || b.top < frame.top || b.right > frame.right || b.bottom > frame.bottom;
      const hit = out || kept.some((o) => b.left < o.right + 2 && b.right > o.left - 2 && b.top < o.bottom + 1 && b.bottom > o.top - 1);
      if (hit) {
        el.classList.remove("is-on");
        seen.delete(p.spec.id);
      } else {
        kept.push(b);
        if (p.leader) marks.leaders.push(p.leader);
        if (p.spec.kind === "stub" && p.spec.region !== undefined) marks.stubs.add(p.spec.region);
      }
    }
    // The tip: a cloud under the pointer whose name is not on the map, or a declaration's name.
    const tip = tipRef.current;
    const hov = hoverRef.current;
    if (tip) {
      if (hov >= 0 && !seen.has(`n${hov}`)) {
        const lab = nodeLabel(sc.data, hov);
        tip.textContent = lab.text;
        delete tip.dataset.cloud;
        tip.className = `cl-tip is-on${lab.plain ? "" : " is-code"}`;
        tip.style.transform = `translate(${Math.round(t.applyX(x[hov]) + 10)}px, ${Math.round(t.applyY(y[hov]) - 10)}px)`;
      } else if (hot >= 0 && !seen.has(`r${hot}`)) {
        const r = regions[hot];
        if (tip.dataset.cloud !== String(hot)) {
          tip.innerHTML = `<span class="cl-tip__t"></span><span class="cl-tip__s"></span>`;
          (tip.firstChild as HTMLElement).textContent = r.label;
          (tip.lastChild as HTMLElement).textContent = plural(r.n, "declaration", "declarations");
          tip.dataset.cloud = String(hot);
        }
        tip.className = "cl-tip cl-tip--cloud is-on";
        placeTip();
      } else tip.className = "cl-tip";
    }
    return marks;
  }

  /** A cloud's tip beside the pointer, or for the arrow keys at the cloud's own anchor; inside the map. */
  function placeTip() {
    const tip = tipRef.current;
    const sc = sceneRef.current;
    const hot = hoverCloudRef.current >= 0 ? hoverCloudRef.current : kbRef.current;
    if (!tip || !sc || hot < 0 || !tip.classList.contains("cl-tip--cloud")) return;
    const t = viewRef.current;
    const { width, height } = sizeRef.current;
    const ptr = pointerRef.current;
    const at = sc.data.regions[hot].at;
    const ax = ptr && hoverCloudRef.current >= 0 ? ptr.x + 14 : t.applyX(at[0]);
    const ay = ptr && hoverCloudRef.current >= 0 ? ptr.y + 16 : t.applyY(at[1]);
    const tw = tip.offsetWidth, th = tip.offsetHeight;
    tip.style.transform = `translate(${Math.round(Math.max(8, Math.min(width - tw - 8, ax)))}px, ${Math.round(Math.max(8, Math.min(height - th - 8, ay)))}px)`;
  }

  /** Screen boxes the chrome covers, which labels avoid. */
  function reserved() {
    const wrap = wrapRef.current;
    if (!wrap) return [];
    const base = wrap.getBoundingClientRect();
    return Array.from(wrap.querySelectorAll<HTMLElement>("[data-cl-chrome]")).map((el) => {
      const r = el.getBoundingClientRect();
      return { x0: r.left - base.left - 6, y0: r.top - base.top - 6, x1: r.right - base.left + 6, y1: r.bottom - base.top + 6 };
    }).filter((b) => b.x1 > b.x0 && b.y1 > b.y0);
  }

  // ---- choosing
  /** Select a declaration. With `flyTo`, its own cloud is focused and framed, its ancestors in the trail. */
  function choose(i: number, flyTo: boolean, wide = false) {
    const sc = sceneRef.current;
    setSelected(i);
    selectedRef.current = i;
    setPathOn(false);
    pathRef.current = null;
    if (flyTo && sc) {
      const leaf = sc.leafOf[i];
      levelRef.current = leaf;
      setLevel(leaf);
      kbRef.current = -1;
      requestAnimationFrame(() => {
        // The leaf framed whole, with the declaration inside the frame; a wide view for the Reader.
        const b = regionBox(leaf);
        const { x, y } = sc.data.nodes;
        const m = 2.5 * sc.spacing;
        const box = { x0: Math.min(b.x0, x[i] - m), y0: Math.min(b.y0, y[i] - m), x1: Math.max(b.x1, x[i] + m), y1: Math.max(b.y1, y[i] + m) };
        if (wide) {
          const gx = 0.07 * (box.x1 - box.x0), gy = 0.07 * (box.y1 - box.y0);
          box.x0 -= gx; box.x1 += gx; box.y0 -= gy; box.y1 += gy;
        }
        fly(viewFor(box));
      });
    }
    schedule();
  }

  function clear() {
    setSelected(-1);
    selectedRef.current = -1;
    setPathOn(false);
    pathRef.current = null;
    schedule();
  }

  function back() {
    if (!up()) callbacks.current.onBack();
  }

  /** The arrow keys: among the focused cloud's sub-clouds, the nearest in that direction; in a cloud
   *  with none, straight to the nearest sibling cloud. */
  function step(dir: "ArrowLeft" | "ArrowRight" | "ArrowUp" | "ArrowDown") {
    const sc = sceneRef.current;
    if (!sc) return;
    const L = levelRef.current;
    const leaf = sc.kids[L].length === 0;
    const list = leaf ? sc.kids[parentOf(sc, L)] : sc.kids[L];
    if (!list.length) return;
    const at = (r: number) => sc.data.regions[r].at;
    let from = leaf ? regionChain(sc.data, L).find((r) => list.includes(r)) ?? -1 : kbRef.current;
    if (from < 0 || !list.includes(from)) {
      if (leaf) return;
      // The first press lands on the sub-cloud nearest the middle of the view.
      const t = viewRef.current;
      const cx = t.invertX(sizeRef.current.width / 2), cy = t.invertY(sizeRef.current.height / 2);
      let best = list[0], d = Infinity;
      for (const c of list) {
        const e = Math.hypot(at(c)[0] - cx, at(c)[1] - cy);
        if (e < d) { d = e; best = c; }
      }
      kbRef.current = best;
      schedule();
      return;
    }
    const [ux, uy] = dir === "ArrowLeft" ? [-1, 0] : dir === "ArrowRight" ? [1, 0] : dir === "ArrowUp" ? [0, -1] : [0, 1];
    const [fx, fy] = at(from);
    let best = -1, score = Infinity;
    for (const c of list) {
      if (c === from) continue;
      const dx = at(c)[0] - fx, dy = at(c)[1] - fy;
      const along = dx * ux + dy * uy;
      if (along <= 0) continue;
      const across = Math.abs(dx * uy - dy * ux);
      const s = along + 2.2 * across;
      if (s < score) { score = s; best = c; }
    }
    if (best < 0) return;
    if (leaf) focusCloud(best);
    else {
      kbRef.current = best;
      schedule();
    }
  }

  // ---- camera, size and pointer
  useLayoutEffect(() => {
    const wrap = wrapRef.current;
    const canvas = canvasRef.current;
    if (!wrap || !canvas || !scene) return;
    const fitWhole = () => {
      const v = wholeView();
      fitKRef.current = v.k;
      return zoomIdentity.translate(v.x, v.y).scale(v.k);
    };
    const resize = () => {
      const r = wrap.getBoundingClientRect();
      const nowTall = r.height > r.width * 1.15;
      if (nowTall !== tall) {
        setTall(nowTall);
        return;
      }
      const dpr = Math.min(2, window.devicePixelRatio || 1);
      const first = sizeRef.current.width === 0;
      const before = { ...sizeRef.current };
      sizeRef.current = { width: r.width, height: r.height };
      setNarrow(r.width < 700);
      canvas.width = Math.max(1, Math.round(r.width * dpr));
      canvas.height = Math.max(1, Math.round(r.height * dpr));
      canvas.style.width = `${r.width}px`;
      canvas.style.height = `${r.height}px`;
      const whole = fitWhole();
      zoomRef.current?.scaleExtent([fitKRef.current * 0.5, fitKRef.current * MAX_ZOOM]);
      if (first) select(wrap).call(zoomRef.current!.transform, whole);
      else if (before.width && zoomRef.current) {
        // Keep the centre where it was.
        const t = viewRef.current;
        const cx = t.invertX(before.width / 2), cy = t.invertY(before.height / 2);
        select(wrap).call(zoomRef.current.transform, zoomIdentity.translate(r.width / 2 - cx * t.k, r.height / 2 - cy * t.k).scale(t.k));
      }
      schedule();
    };
    let lastK = 0;
    const z = d3zoom<HTMLDivElement, unknown>()
      .filter((e: Event) => {
        const target = e.target as HTMLElement;
        if (target.closest("[data-cl-chrome]")) return false;
        if (e.type === "wheel") return false; // handled below, one to one
        return !(e as MouseEvent).button;
      })
      .on("start", (e) => {
        lastK = e.transform.k;
      })
      .on("zoom", (e) => {
        viewRef.current = e.transform;
        schedule();
      })
      .on("end", (e) => {
        // A pinch on a touch screen changes the level as the wheel does.
        if (e.sourceEvent && Math.abs(e.transform.k / lastK - 1) > 0.02) {
          const s = sizeRef.current;
          levelByZoom(s.width / 2, s.height / 2, e.transform.k > lastK);
        }
      });
    zoomRef.current = z;
    select(wrap).call(z).on("dblclick.zoom", null);
    // Wheel and trackpad: each event moves the camera once, by exactly its delta, with nothing
    // added afterwards. A pinch (ctrlKey) or a mouse wheel's notched steps zoom about the pointer;
    // a two-finger trackpad scroll pans. Any input stops a flight in progress.
    let padUntil = 0;
    // A macOS trackpad keeps sending shrinking events after the fingers lift; the shared gate
    // drops that tail so the cloud stops when the reader stops (the reader's other maps use it too).
    const gate = wheelGate();
    const onWheel = (e: WheelEvent) => {
      if ((e.target as HTMLElement).closest("[data-cl-chrome]")) return;
      e.preventDefault();
      if (!gate(e)) return;
      const unit = e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? sizeRef.current.height : 1;
      const dx = e.deltaX * unit, dy = e.deltaY * unit;
      // A mouse wheel moves in whole notches (lines, or 100 or 120 pixels); a trackpad does not.
      // Once a gesture looks like a trackpad it stays one until it pauses, so it never flips to zoom.
      const ay = Math.abs(e.deltaY);
      const stepped = e.deltaMode === 1 || (e.deltaX === 0 && ay > 0 && (ay % 100 === 0 || ay % 120 === 0));
      if (!stepped) padUntil = e.timeStamp + 250;
      const notched = stepped && e.timeStamp > padUntil;
      const sel = select(wrap);
      sel.interrupt();
      const t = viewRef.current;
      let next: ZoomTransform;
      const r = wrap.getBoundingClientRect();
      const px = e.clientX - r.left, py = e.clientY - r.top;
      const zooming = e.ctrlKey || notched;
      if (zooming) {
        const lo = fitKRef.current * 0.5, hi = fitKRef.current * MAX_ZOOM;
        const k = Math.max(lo, Math.min(hi, t.k * Math.exp(-dy * (e.ctrlKey ? 0.01 : 0.0022))));
        const wx = t.invertX(px), wy = t.invertY(py);
        next = zoomIdentity.translate(px - wx * k, py - wy * k).scale(k);
      } else next = t.translate(-dx / t.k, -dy / t.k);
      z.transform(sel, next);
      if (zooming && dy) levelByZoom(px, py, dy < 0);
    };
    const stopFlight = () => select(wrap).interrupt();
    wrap.addEventListener("wheel", onWheel, { passive: false });
    wrap.addEventListener("pointerdown", stopFlight, { capture: true });
    wrap.addEventListener("touchstart", stopFlight, { capture: true, passive: true });
    const ro = new ResizeObserver(resize);
    ro.observe(wrap);
    resize();
    // Names are measured with their webfonts; when a face arrives, measure again.
    const refit = () => {
      resetMeasures();
      schedule();
    };
    document.fonts?.ready.then(refit);
    document.fonts?.addEventListener?.("loadingdone", refit);
    return () => {
      ro.disconnect();
      document.fonts?.removeEventListener?.("loadingdone", refit);
      wrap.removeEventListener("wheel", onWheel);
      wrap.removeEventListener("pointerdown", stopFlight, { capture: true });
      wrap.removeEventListener("touchstart", stopFlight, { capture: true });
      sizeRef.current = { width: 0, height: 0 }; // a new scene starts from the whole proof
      select(wrap).on(".zoom", null);
      cancelAnimationFrame(frameRef.current);
      frameRef.current = 0;
      for (const el of labelEls.current.values()) el.remove();
      labelEls.current.clear();
    };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [scene]);

  useEffect(() => {
    schedule();
  }, [theme, selected, pathOn, level, schedule]);
  // A long trail is shortened again whenever the level changes.
  useEffect(() => setTrailWhole(false), [level]);

  // Pointer: hover edges a cloud or lights a declaration; a click (a press that hardly moves) goes
  // into the cloud under it, selects a declaration, or on open ground goes up a level.
  useEffect(() => {
    const wrap = wrapRef.current;
    if (!wrap || !scene) return;
    let down: { x: number; y: number } | null = null;
    const local = (e: PointerEvent) => {
      const r = wrap.getBoundingClientRect();
      return { x: e.clientX - r.left, y: e.clientY - r.top };
    };
    /** The declaration under a screen point: one of the focused cloud's own, or a numbered result's
     *  larger mark inside it. */
    const nodeAt = (p: { x: number; y: number }, px: number) => {
      const t = viewRef.current;
      const i = nearest(scene, t.invertX(p.x), t.invertY(p.y), px / t.k);
      if (i < 0) return -1;
      if (pointOpen(scene, i)) return i;
      const mask = inFocus(scene);
      return scene.isResult[i] && (!mask || mask[i]) ? i : -1;
    };
    const onMove = (e: PointerEvent) => {
      if ((e.target as HTMLElement).closest("[data-cl-chrome], .cl-label")) return;
      if (e.pointerType !== "mouse") return;
      const p = local(e);
      pointerRef.current = p;
      const i = down ? -1 : nodeAt(p, 9);
      const c = down || i >= 0 ? -1 : cloudAt(scene, p.x, p.y);
      if (i !== hoverRef.current || c !== hoverCloudRef.current) {
        hoverRef.current = i;
        hoverCloudRef.current = c;
        if (c >= 0) kbRef.current = -1;
        wrap.style.cursor = i >= 0 || c >= 0 ? "pointer" : "";
        schedule();
      } else if (c >= 0) placeTip(); // the tip follows the pointer without a redraw
    };
    const onDown = (e: PointerEvent) => {
      if ((e.target as HTMLElement).closest("[data-cl-chrome], .cl-label")) return;
      down = local(e);
    };
    const onUp = (e: PointerEvent) => {
      if (!down) return;
      const p = local(e);
      const moved = Math.hypot(p.x - down.x, p.y - down.y);
      down = null;
      if (moved > 5) return;
      const i = nodeAt(p, e.pointerType === "mouse" ? 9 : 18);
      if (i >= 0) {
        choose(i, false);
        return;
      }
      const c = cloudAt(scene, p.x, p.y);
      if (c >= 0) {
        focusCloud(c);
        return;
      }
      // Open ground: let go of a selection; outside the focused cloud, go up a level.
      if (selectedRef.current >= 0) clear();
      else if (!onFocusHull(scene, p.x, p.y)) up();
    };
    const onLeave = () => {
      pointerRef.current = null;
      if (hoverRef.current >= 0 || hoverCloudRef.current >= 0) {
        hoverRef.current = -1;
        hoverCloudRef.current = -1;
        schedule();
      }
    };
    wrap.addEventListener("pointermove", onMove);
    wrap.addEventListener("pointerdown", onDown);
    wrap.addEventListener("pointerup", onUp);
    wrap.addEventListener("pointerleave", onLeave);
    return () => {
      wrap.removeEventListener("pointermove", onMove);
      wrap.removeEventListener("pointerdown", onDown);
      wrap.removeEventListener("pointerup", onUp);
      wrap.removeEventListener("pointerleave", onLeave);
    };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [scene]);

  // Keys: / searches; Esc lets go of one thing at a time, then goes up a level; arrows move between
  // sibling clouds and Enter goes in; + and − zoom; 0 returns to the whole proof.
  useEffect(() => {
    const onKey = (e: KeyboardEvent) => {
      const target = e.target as HTMLElement;
      const typing = target.tagName === "INPUT" || target.tagName === "TEXTAREA" || target.isContentEditable;
      if (e.key === "/" && !typing) {
        e.preventDefault();
        setSearchOpen(true);
        requestAnimationFrame(() => searchRef.current?.focus());
        return;
      }
      if (typing && e.key !== "Escape") return;
      if (e.key === "Escape") {
        if (searchOpen) {
          setSearchOpen(false);
          setQuery("");
          searchRef.current?.blur();
        } else if (aboutOpen) setAboutOpen(false);
        else if (pathOn) setPathOn(false);
        else if (selectedRef.current >= 0) clear();
        else if (kbRef.current >= 0 && levelRef.current === 0) {
          kbRef.current = -1;
          schedule();
        } else up();
        return;
      }
      if (e.metaKey || e.ctrlKey || e.altKey) return;
      // A focused button or link keeps Enter for itself; the arrows always move between clouds.
      const control = !!target.closest?.("button, a") && !target.classList.contains("cl-label");
      if (e.key === "ArrowLeft" || e.key === "ArrowRight" || e.key === "ArrowUp" || e.key === "ArrowDown") {
        e.preventDefault();
        step(e.key);
        return;
      }
      if (e.key === "Enter" && kbRef.current >= 0 && !control) {
        e.preventDefault();
        focusCloud(kbRef.current);
        return;
      }
      if (e.key === "+" || e.key === "=") zoomBy(1.6);
      else if (e.key === "-" || e.key === "_") zoomBy(1 / 1.6);
      else if (e.key === "0") {
        clear();
        focusCloud(0);
      }
    };
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  });

  function zoomBy(f: number) {
    const wrap = wrapRef.current;
    const z = zoomRef.current;
    if (!wrap || !z) return;
    const s = sizeRef.current;
    const after = () => levelByZoom(s.width / 2, s.height / 2, f > 1);
    if (reducedMotion()) {
      z.scaleBy(select(wrap), f);
      after();
    } else z.scaleBy(select(wrap).transition().duration(260).on("end", after), f);
  }

  // The focus prop opens on the declaration's own cloud, its ancestors in the trail.
  useEffect(() => {
    if (!scene || !focus) return;
    const i = scene.data.nodes.name.indexOf(focus);
    if (i < 0) return;
    const id = requestAnimationFrame(() => choose(i, true, true));
    return () => cancelAnimationFrame(id);
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [scene, focus]);

  // Path mode fits the chain, and focuses the smallest cloud that holds all of it.
  useEffect(() => {
    if (!scene || !path) return;
    const { x, y } = scene.data.nodes;
    let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    for (const i of path) {
      x0 = Math.min(x0, x[i]); x1 = Math.max(x1, x[i]);
      y0 = Math.min(y0, y[i]); y1 = Math.max(y1, y[i]);
    }
    let common = scene.chain[path[0]];
    for (const i of path) common = common.filter((r) => scene.chain[i].includes(r));
    const holder = scene.named[common[common.length - 1] ?? 0];
    levelRef.current = holder;
    setLevel(holder);
    const pad = 24;
    fly(viewFor({ x0: x0 - pad, y0: y0 - pad, x1: x1 + pad, y1: y1 + pad }, 30));
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [path]);

  // ---- search
  const hits = useMemo(() => {
    if (!scene) return [];
    const q = query.trim().toLowerCase();
    if (q.length < 2) return [];
    const words = q.split(/\s+/);
    const out: { node?: number; region?: number; rank: number }[] = [];
    for (const s of scene.search) {
      if (!words.every((w) => s.text.includes(w))) continue;
      const starts = s.text.startsWith(q) ? 0 : 1;
      const rank = (s.region !== undefined ? 0 : s.node !== undefined && scene.isResult[s.node] ? 1 : s.node !== undefined && scene.data.nodes.title[s.node] ? 2 : 3) * 2 + starts;
      out.push({ ...s, rank });
    }
    // A numbered result found both as a region and as its declaration is listed once, as the region.
    const heads = new Set(out.map((h) => (h.region !== undefined ? scene.data.regions[h.region].head : undefined)));
    const once = out.filter((h) => h.node === undefined || !heads.has(h.node));
    once.sort((a, b) => a.rank - b.rank);
    return once.slice(0, 8);
  }, [scene, query]);

  function pickHit(h: { node?: number; region?: number }) {
    setSearchOpen(false);
    setQuery("");
    searchRef.current?.blur();
    if (h.region !== undefined) {
      clear();
      focusCloud(h.region);
    } else if (h.node !== undefined) choose(h.node, true);
  }

  // ---- render
  const sc = scene;
  const regions = sc?.data.regions;
  const crumbs = sc ? regionChain(sc.data, level).filter((r) => r === sc.named[r]) : [0];
  const card = sc && selected >= 0 ? <Card scene={sc} node={selected} pathOn={pathOn} path={path} theme={theme}
    onPath={() => setPathOn((v) => !v)} onClose={clear} onStep={(i) => flyToNode(i, 24)}
    onOpenDeclaration={(n) => callbacks.current.onOpenDeclaration(n)} onOpenPassage={(p) => callbacks.current.onOpenPassage(p)} /> : null;

  return (
    <div className={`cloud cloud--${theme}`} data-theme={theme} data-level={level} data-leaf={sc && sc.kids[level].length === 0 ? "" : undefined} ref={wrapRef}>
      <canvas ref={canvasRef} className="cloud__canvas" aria-hidden="true" />
      <div ref={layerRef} className="cloud__labels" />
      <div ref={tipRef} className="cl-tip" aria-hidden="true" />
      {error && <p className="cloud__status">The map could not load: {error}</p>}
      {!sc && !error && <p className="cloud__status">Drawing the map…</p>}
      {sc && regions && (
        <>
          <nav className="cloud__trail" aria-label="Where you are in the map" data-cl-chrome>
            <button type="button" className="cloud__back" onClick={back} aria-keyshortcuts="Escape">
              <span aria-hidden="true">←</span> {crumbs.length > 1 ? "Up a level" : "Back to the paper"}
            </button>
            <ol>
              {(crumbs.length > (narrow ? 3 : 4) && !trailWhole ? [crumbs[0], -1, ...crumbs.slice(-2)] : crumbs).map((r, i, shown) => (
                <li key={r}>
                  {r < 0
                    ? <button type="button" className="cloud__trail-more" aria-label="Show the whole trail"
                      title={crumbs.slice(1, -2).map((q) => regions[q].label).join(" › ")} onClick={() => setTrailWhole(true)}>…</button>
                    : i < shown.length - 1
                      ? <button type="button" onClick={() => { clear(); focusCloud(r); }}>{regions[r].label}</button>
                      : <span aria-current="location">{regions[r].label}</span>}
                </li>
              ))}
            </ol>
          </nav>
          <p className="cloud__live" aria-live="polite">{crumbs.length > 1 ? `${regions[level].label}, ${plural(regions[level].n, "declaration", "declarations")}` : ""}</p>
          <div className={`cloud__search${searchOpen || query ? " is-open" : ""}`} data-cl-chrome role="search">
            <input ref={searchRef} type="search" value={query} placeholder={narrow ? "Search" : "Search declarations and results"}
              aria-label="Search declarations and results" aria-controls="cloud-hits" aria-expanded={hits.length > 0}
              onFocus={() => setSearchOpen(true)}
              onBlur={() => setTimeout(() => setSearchOpen(false), 150)}
              onChange={(e) => {
                setQuery(e.target.value);
                setActiveHit(0);
              }}
              onKeyDown={(e) => {
                if (e.key === "ArrowDown") {
                  e.preventDefault();
                  setActiveHit((a) => Math.min(hits.length - 1, a + 1));
                } else if (e.key === "ArrowUp") {
                  e.preventDefault();
                  setActiveHit((a) => Math.max(0, a - 1));
                } else if (e.key === "Enter" && hits[activeHit]) pickHit(hits[activeHit]);
              }} />
            {!query && <kbd aria-hidden="true">/</kbd>}
            {searchOpen && hits.length > 0 && (
              <ul id="cloud-hits" className="cloud__hits" role="listbox">
                {hits.map((h, i) => (
                  <li key={`${h.node ?? "r"}-${h.region ?? ""}`} role="option" aria-selected={i === activeHit}>
                    <button type="button" onMouseDown={(e) => e.preventDefault()} onClick={() => pickHit(h)}>
                      <HitText scene={sc} hit={h} />
                    </button>
                  </li>
                ))}
              </ul>
            )}
          </div>
          <Key scene={sc} theme={theme} open={aboutOpen} onToggle={() => setAboutOpen((v) => !v)} />
          <div className="cloud__zoom" data-cl-chrome>
            <button type="button" aria-label="Zoom out" onClick={() => zoomBy(1 / 1.6)}>−</button>
            <button type="button" aria-label="Zoom in" onClick={() => zoomBy(1.6)}>+</button>
            <button type="button" aria-keyshortcuts="0" onClick={() => { clear(); focusCloud(0); }}>Whole proof</button>
          </div>
          {card}
        </>
      )}
    </div>
  );
}

function HitText({ scene, hit }: { scene: Scene; hit: { node?: number; region?: number } }): JSX.Element {
  if (hit.region !== undefined) {
    const r = scene.data.regions[hit.region];
    // Where it sits: the nearest enclosing numbered result or family, so like-named groups differ.
    let up = r.parent;
    while (up > 0 && !["result", "family", "shared"].includes(scene.data.regions[up].kind)) up = scene.data.regions[up].parent;
    const within = up > 0 && r.kind !== "family" && r.kind !== "shared" ? `in ${scene.data.regions[up].label}, ` : "";
    return <><span className="cloud__hit-t">{r.label}</span><span className="cloud__hit-s">{within}{plural(r.n, "declaration", "declarations")}</span></>;
  }
  const i = hit.node!;
  const res = scene.data.nodes.result[i];
  const title = res ? `${res.label}${res.title ? `: ${res.title}` : ""}` : scene.data.nodes.title[i];
  return <><span className={`cloud__hit-t${title ? "" : " is-code"}`}>{title ?? scene.data.nodes.name[i]}</span>
    {title && <span className="cloud__hit-s is-code">{scene.data.nodes.name[i]}</span>}</>;
}

/** The key: one quiet line in the corner for the three kinds of point (the clouds, the open
 *  premise and the shared grey name themselves on the map), and the About sheet behind it. */
function Key({ scene, theme, open, onToggle }: { scene: Scene; theme: "light" | "dark"; open: boolean; onToggle: () => void }): JSX.Element {
  const d = scene.data;
  const c = d.counts;
  const families = d.families.map((f) => {
    const t = d.topics.find((tp) => tp.family === f.id)!;
    return { name: f.name, colour: t[theme] };
  });
  return (
    <aside className={`cloud__key${open ? " is-open" : ""}`} data-cl-chrome aria-label="Key">
      <div className="cloud__key-row">
        <ul className="cloud__marks">
          <li><i className="mk mk--author" /> {d.classes.author} <b>{fmt.format(c.author)}</b></li>
          <li><i className="mk mk--archive" /> {d.classes.archive} <b>{fmt.format(c.archive)}</b></li>
          <li><i className="mk mk--gem" /> {d.classes.gem} <b>{fmt.format(c.gems)}</b></li>
        </ul>
        <button type="button" className="cloud__about-toggle" aria-expanded={open} onClick={onToggle}>
          <span className="cloud__about-wide">{open ? "Close" : "About this map"}</span>
          <span className="cloud__about-narrow">{open ? "Hide the key" : "Key"}</span>
        </button>
      </div>
      {open && (
        <div className="cloud__about">
          <ul className="cloud__families">
            {families.map((f) => <li key={f.name}><i style={{ background: f.colour }} /> {f.name}</li>)}
            <li><i className="is-shared" /> Shared by several results</li>
            <li><i className="mk mk--open" /> Hypothesis 6.1, the open premise</li>
          </ul>
          <p>Each point is a declaration that the Lean proofs of the paper's numbered results use, directly or through other declarations. Colour gives the part of the paper whose result alone reaches it; grey points are reached through several results. Distance means only grouping.</p>
          <p>{d.caption}</p>
          <p>{d.provenance}</p>
        </div>
      )}
    </aside>
  );
}

interface CardProps {
  scene: Scene;
  node: number;
  pathOn: boolean;
  path: number[] | null;
  theme: "light" | "dark";
  onPath: () => void;
  onClose: () => void;
  onStep: (i: number) => void;
  onOpenDeclaration: (name: string) => void;
  onOpenPassage: (id: string) => void;
}

/** A long archive module path keeps its last two parts; the full path is its tooltip. */
const shortModule = (file: string) => {
  const parts = file.split(".");
  return parts.length > 3 ? `…${parts.slice(-2).join(".")}` : file;
};

function Card(p: CardProps): JSX.Element {
  const { scene, node } = p;
  const d = scene.data;
  const res = d.nodes.result[node];
  const title = res ? res.title : d.nodes.title[node];
  const name = d.nodes.name[node];
  const mod = moduleWords(d, node);
  const passages = d.nodes.passages[node];
  const url = sourceUrl(d, node);
  const uses = scene.out[node].length;
  const users = scene.inn[node].length;
  const chain = scene.chain[node].filter((r) => r > 0 && !d.regions[r].quiet);
  const territory = chain.map((r) => d.regions[r]);
  const shared = territory[0]?.kind === "shared";
  const head = territory.find((r) => r.head !== undefined)?.head;
  const ownerLabel = head !== undefined ? d.nodes.result[head]?.label : undefined;
  const reach = d.nodes.reach[node];
  const fromMain = reach === d.main;
  const reachLabel = d.nodes.result[reach]?.label ?? "a numbered result";
  const kind = d.kinds[d.nodes.kind[node]];
  const tone = d.nodes.tone[node];
  const toneCss = tone >= 0 ? scene.toneCss[p.theme][tone] : undefined;
  const isResult = !!res;
  let where: string;
  if (node === d.main) where = "The paper's main result in Lean. Chains of uses on this map that start here reach " + plural(scene.data.nodes.reach.filter((r) => r === d.main).length - 1, "declaration", "declarations") + ".";
  else if (isResult && !fromMain) where = "One of the paper's numbered results. Lean's proof of Theorem 6.2 does not use it, directly or through other declarations, by the uses read from the source.";
  else if (isResult) where = "One of the paper's numbered results, used by Lean's proof of Theorem 6.2.";
  else if (shared) where = "Reached through more than one of the paper's numbered results.";
  else where = `Reached only through ${ownerLabel ?? "one numbered result"}.`;
  const canChain = node !== d.main && !(isResult && reach === node);
  return (
    <section className="cloud__card" data-cl-chrome aria-label="Selected declaration" style={toneCss ? ({ "--tone": toneCss } as React.CSSProperties) : undefined}>
      <button type="button" className="cloud__card-close" aria-label="Close" onClick={p.onClose}>×</button>
      <p className="cloud__card-kind">
        {res ? <span className="cloud__card-result">{res.label}</span> : null}
        {res ? " " : ""}{kindWord(d, node)}, {kind}
      </p>
      <h2 className={title ? "" : "is-code"}>{node === d.open ? "One-shift arithmetic, the open premise" : title || name}</h2>
      {title && <p className="cloud__card-name"><code>{name}</code></p>}
      <dl>
        <div><dt>Module</dt><dd>{mod.title && <>{mod.title} </>}<code title={mod.file}>{shortModule(mod.file).split(".").map((part, q) => <span key={q}>{q ? <>.<wbr /></> : null}{part}</span>)}</code></dd></div>
        <div><dt><i className="cloud__line cloud__line--uses" aria-hidden="true" />Uses</dt><dd>{uses ? `${plural(uses, "declaration", "declarations")} on this map` : "none on this map"}</dd></div>
        <div><dt><i className="cloud__line cloud__line--users" aria-hidden="true" />Used by</dt><dd>{users ? plural(users, "declaration", "declarations") : "none on this map"}</dd></div>
      </dl>
      <p className="cloud__card-where">{where}</p>
      {node === d.open && <p className="cloud__card-where">Lean takes it as a hypothesis of Theorem 6.2; nothing on this map proves it.</p>}
      <div className="cloud__card-actions">
        {passages?.length ? <button type="button" className="is-primary" onClick={() => p.onOpenPassage(passages[0])}>Read it in the paper</button> : null}
        {scene.inEdition[node] ? <button type="button" onClick={() => p.onOpenDeclaration(name)}>Open its Lean</button> : null}
        {!scene.inEdition[node] && url ? <a href={url} target="_blank" rel="noreferrer">Its source<span aria-hidden="true"> ↗</span></a> : null}
      </div>
      {canChain && (
        <div className="cloud__why">
          <button type="button" className={`cloud__why-toggle${p.pathOn ? " is-on" : ""}`} aria-pressed={p.pathOn} onClick={p.onPath}>
            {p.pathOn ? "Hide the chain" : fromMain ? "Why Theorem 6.2 needs it" : `Why ${reachLabel} needs it`}
          </button>
          {p.pathOn && p.path && (
            <>
              <p className="cloud__why-lede">
                {fromMain
                  ? `A shortest chain of uses from Theorem 6.2 down to this declaration: ${p.path.length - 1} ${p.path.length === 2 ? "step" : "steps"}.`
                  : `Lean's proof of Theorem 6.2 does not use this declaration, directly or through others, by the uses read from the source. ${reachLabel} does; a shortest chain of uses from it has ${p.path.length - 1} ${p.path.length === 2 ? "step" : "steps"}.`}
              </p>
              <ol className="cloud__chain">
                {p.path.map((i, s) => {
                  const lab = nodeLabel(d, i);
                  return (
                    <li key={i} className={i === node ? "is-here" : ""}>
                      <button type="button" onClick={() => p.onStep(i)}>
                        <span className={lab.plain ? "" : "is-code"}>{lab.text}</span>
                      </button>
                      {s < p.path!.length - 1 && <span className="cloud__chain-uses">uses</span>}
                    </li>
                  );
                })}
              </ol>
            </>
          )}
        </div>
      )}
    </section>
  );
}
