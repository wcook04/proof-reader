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
import { placeLabels, resetMeasures, type LabelSpec } from "./labels";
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
    const pad = Math.max(2 * sc.spacing, (b[2] - b[0]) * 0.035);
    const half = 9 * sc.spacing;
    const cx = (b[0] + b[2]) / 2, cy = (b[1] + b[3]) / 2;
    const hx = Math.max(half, (b[2] - b[0]) / 2 + pad), hy = Math.max(half * 0.7, (b[3] - b[1]) / 2 + pad);
    return { x0: cx - hx, y0: cy - hy, x1: cx + hx, y1: cy + hy };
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
    if (flyTo) fly(viewFor(regionBox(r)));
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
    const greys = sc.grey[theme];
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
    /** A cloud: its pieces with a round border `pad` pixels wide, and an outline `edgeW` wide round
     *  the outside of their union (the border in the fill colour covers the inner edges). */
    const cloud = (r: number, pad: number, fill: string, edge?: string, edgeW = 0, outline = false) => {
      const pieces = outline ? sc.shapes[r] : sc.hullOf[r];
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
    // Around the focus, for bearings: greyed, the one under the pointer a shade darker.
    for (const r of contextClouds(sc, L)) {
      const pr = paints[r];
      cloud(r, padPx("context"), r === hot ? pr.greyHot : pr.grey, r === hot ? pr.greyEdge : undefined, r === hot ? 1 : 0);
    }
    // The focused cloud, crisp.
    if (L > 0) cloud(L, padPx("focus"), paints[L].focus, paints[L].edge, 1.25, true);
    // Its sub-clouds, and theirs a step deeper in tone once they have room.
    const kids = sc.kids[L];
    for (const c of kids) {
      const pc = paints[c];
      const on = c === hot;
      cloud(c, padPx("child"), on ? pc.hot : pc.soft, on ? pc.edge : undefined, on ? 1.6 : 0);
      for (const g of sc.kids[c]) {
        const b = sc.data.regions[g].box;
        if (Math.max(b[2] - b[0], b[3] - b[1]) * k < 46) continue;
        cloud(g, padPx("inner"), paints[g].inner);
      }
    }

    // ---- declarations
    const drawMarks = (pass: "dim" | "lit" | "all", outside: boolean) => {
      const ring = radius[ARCHIVE] >= 3.4;
      // Batch by style: one path per colour.
      const buckets = new Map<number, number[]>();
      for (let i = 0; i < sc.n; i++) {
        if (sc.isResult[i]) continue;
        if (pass !== "lit" && (mask ? !mask[i] !== outside : outside)) continue;
        if (pass === "dim" && lit![i]) continue;
        if (pass === "lit" && !lit![i]) continue;
        if (x[i] < x0 || x[i] > x1 || y[i] < y0 || y[i] > y1) continue;
        const s = (outside && pass !== "lit" ? 0x3fff : styleOf[i]) * 4 + cls[i];
        let b = buckets.get(s);
        if (!b) buckets.set(s, (b = []));
        b.push(i);
      }
      for (const [s, list] of buckets) {
        const c = s & 3;
        const st = s >> 2 === 0x3fff ? greys[c] : styles[s >> 2];
        const r = radius[c] / k;
        ctx.beginPath();
        for (const i of list) {
          ctx.moveTo(x[i] + r, y[i]);
          ctx.arc(x[i], y[i], r, 0, Math.PI * 2);
        }
        if (c === ARCHIVE && ring && st.ring) {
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
    };
    // Outside the focus: grey and faint.
    if (mask) {
      ctx.globalAlpha = theme === "dark" ? 0.5 : 0.55;
      drawMarks("all", true);
      ctx.globalAlpha = 1;
    }
    if (lit) {
      ctx.globalAlpha = theme === "dark" ? 0.2 : 0.22;
      drawMarks("dim", false);
      ctx.globalAlpha = 1;
    } else drawMarks("all", false);

    // Uses and users of the lit declaration, as thin curves.
    const curve = (a: number, b: number, bend: number) => {
      const mx = (x[a] + x[b]) / 2, my = (y[a] + y[b]) / 2;
      const dx = x[b] - x[a], dy = y[b] - y[a];
      ctx.moveTo(x[a], y[a]);
      ctx.quadraticCurveTo(mx - dy * bend, my + dx * bend, x[b], y[b]);
    };
    ctx.lineCap = "butt";
    if (chain) {
      ctx.beginPath();
      for (let s = 1; s < chain.length; s++) curve(chain[s - 1], chain[s], 0.12);
      ctx.strokeStyle = th.path;
      ctx.lineWidth = 2.2 / k;
      ctx.globalAlpha = 0.85;
      ctx.stroke();
      ctx.globalAlpha = 1;
    } else if (focusNode >= 0) {
      ctx.lineWidth = 1.1 / k;
      ctx.beginPath();
      for (const j of sc.out[focusNode]) curve(focusNode, j, 0.14);
      ctx.strokeStyle = th.uses;
      ctx.globalAlpha = 0.55;
      ctx.stroke();
      ctx.beginPath();
      for (const j of sc.inn[focusNode]) curve(j, focusNode, 0.14);
      ctx.strokeStyle = th.users;
      ctx.stroke();
      ctx.globalAlpha = 1;
    }
    if (lit) drawMarks("lit", false);

    // Numbered results: larger, with a ring in ink; Theorem 6.2 twice ringed.
    const main = sc.data.main, open = sc.data.open;
    for (const key of Object.keys(sc.data.nodes.result)) {
      const i = +key;
      if (x[i] < x0 || x[i] > x1 || y[i] < y0 || y[i] > y1) continue;
      const away = !!mask && !mask[i] && !(lit && lit[i]);
      ctx.globalAlpha = away ? 0.35 : lit && !lit[i] ? 0.3 : 1;
      const r = (i === main ? resultR * 1.25 : i === open ? resultR * 1.45 : resultR) / k;
      ctx.beginPath();
      ctx.arc(x[i], y[i], r, 0, Math.PI * 2);
      if (i === open) {
        ctx.fillStyle = th.ground;
        ctx.fill();
        ctx.setLineDash([3 / k, 2.2 / k]);
        ctx.lineWidth = 2.2 / k;
        ctx.strokeStyle = away ? greys[AUTHOR].fill : th.open;
        ctx.stroke();
        ctx.setLineDash([]);
        ctx.beginPath();
        ctx.arc(x[i], y[i], r + 3.2 / k, 0, Math.PI * 2);
        ctx.lineWidth = 1 / k;
        ctx.stroke();
        continue;
      }
      ctx.fillStyle = away ? greys[AUTHOR].fill : styles[styleOf[i]].fill;
      ctx.fill();
      ctx.lineWidth = 1.4 / k;
      ctx.strokeStyle = th.ground;
      ctx.stroke();
      ctx.beginPath();
      ctx.arc(x[i], y[i], r + 1.6 / k, 0, Math.PI * 2);
      ctx.lineWidth = 1.1 / k;
      ctx.strokeStyle = away ? greys[AUTHOR].fill : th.ink;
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
    updateLabels(sc, lit, mask, radius, resultR);
  }

  /** Whether a declaration is named and clickable on its own: it belongs to the focused cloud
   *  itself rather than to one of its sub-clouds (in a cloud with no sub-clouds, every one). Above
   *  that, a click goes into the sub-cloud that holds it. */
  function pointOpen(sc: Scene, i: number): boolean {
    return sc.leafOf[i] === levelRef.current;
  }

  function updateLabels(sc: Scene, lit: Uint8Array | null, mask: Uint8Array | null, radius: number[], resultR: number) {
    const layer = layerRef.current;
    if (!layer) return;
    const { width, height } = sizeRef.current;
    const t = viewRef.current;
    const z = relZoom();
    const regions = sc.data.regions;
    const specs: LabelSpec[] = [];
    const L = levelRef.current;
    const hot = hoverCloudRef.current >= 0 ? hoverCloudRef.current : kbRef.current;
    const chainNow = pathRef.current;
    // The focused cloud's sub-clouds, each named with its size; nothing else is named as a cloud.
    if (!chainNow) {
      for (const c of sc.kids[L]) {
        const r = regions[c];
        const [bx0, by0, bx1, by1] = r.box;
        const s = Math.max(bx1 - bx0, by1 - by0) * t.k;
        if (s < 30 && c !== hot) continue;
        const sx = t.applyX(r.at[0]), sy = t.applyY(r.at[1]);
        if (sx < -40 || sx > width + 40 || sy < -20 || sy > height + 20) continue;
        const tier = L === 0 ? "a" : s > 240 ? "b" : "c";
        const sub = r.kind === "result" && r.sub ? r.sub : tier === "c" ? undefined : plural(r.n, "declaration", "declarations");
        specs.push({
          id: `r${c}`, kind: "region", tier, text: r.label, sub, x: sx, y: sy, anchor: "centre",
          priority: PRI.region + (c === hot ? 5e6 : 0) + (tier === "a" ? 3e6 : tier === "b" ? 2e6 : 1e6) + r.n,
          tone: r.tone, region: c, faint: !!lit, hot: c === hot,
        });
      }
      // The focused cloud's own name, quietly, along its top edge: the context the parts sit in.
      if (L > 0) {
        const r = regions[L];
        const sx = t.applyX((r.box[0] + r.box[2]) / 2), sy = t.applyY(r.box[1]) - padPx("focus") - 4;
        if (sy > 0 && sy < height) {
          specs.push({ id: `q${L}`, kind: "region", tier: "q", text: r.label, x: sx, y: sy, anchor: "centre", priority: PRI.region - 1, region: L, faint: true });
        }
      }
    }
    // Numbered results: Theorem 6.2 and Hypothesis 6.1 at the whole proof; inside a cloud, those
    // it holds, unless their sub-cloud is already named.
    const { x, y } = sc.data.nodes;
    const namedHeads = new Set(specs.map((sp) => (sp.region !== undefined && sp.tier !== "q" ? regions[sp.region].head : undefined)).filter((h) => h !== undefined));
    for (const key of Object.keys(sc.data.nodes.result)) {
      const i = +key;
      const isSel = i === selectedRef.current;
      const anchor = i === sc.data.main || i === sc.data.open;
      const inside = !mask || !!mask[i];
      if (!isSel && namedHeads.has(i) && !(anchor && L === 0)) continue;
      if (!isSel && !inside) continue;
      if (!isSel && L === 0 && !anchor && z < 1.7) continue;
      const sx = t.applyX(x[i]), sy = t.applyY(y[i]);
      if (sx < -10 || sx > width + 10 || sy < -10 || sy > height + 10) continue;
      const res = sc.data.nodes.result[i];
      const words = i === sc.data.open ? "The open premise" : res.title;
      specs.push({
        id: `n${i}`, kind: "result", tier: "r", text: res.label, sub: words, x: sx + resultR + 7, y: sy, anchor: "left", r: resultR + 3,
        priority: (isSel ? PRI.focus : i === sc.data.main ? PRI.main + 1 : anchor ? PRI.main : PRI.result) + (sc.data.nodes.cites[i] ?? 0),
        node: i, open: i === sc.data.open,
        dim: !!lit && !lit[i],
      });
    }
    // Declarations of the focused cloud itself: plain titles first, Lean names once there is room.
    // In a chain, or around a selection, every lit step is named, however far out the camera is.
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
        const named = !!sc.data.nodes.title[i] || names;
        if (lit) {
          if (!lit[i] && !(open && inside && named && !chainNow)) continue;
        } else if (!open || !inside || !named) continue;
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
          anchor: "left", r, priority: score(i), node: i, dim: !!lit && !lit[i],
        });
      }
    }
    const placed = placeLabels(specs, width, height, reserved());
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
      const cls = `cl-label cl-label--${s.kind} cl-tier-${s.tier}${s.faint ? " is-faint" : ""}${s.dim ? " is-dim" : ""}${s.open ? " is-open" : ""}${s.hot ? " is-hot" : ""}`;
      if (el.className !== cls + " is-on") el.className = cls + " is-on";
      const html = s.sub ? `<span class="cl-label__t"></span><span class="cl-label__s"></span>` : `<span class="cl-label__t"></span>`;
      if (el.dataset.text !== s.text + "|" + (s.sub ?? "")) {
        el.innerHTML = html;
        (el.firstChild as HTMLElement).textContent = s.text;
        if (s.sub) (el.lastChild as HTMLElement).textContent = s.sub;
        el.dataset.text = s.text + "|" + (s.sub ?? "");
      }
      if (s.tone !== undefined && s.tone >= 0) el.style.setProperty("--tone", sc.toneCss[themeRef.current][s.tone]);
      else el.style.removeProperty("--tone");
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
      } else kept.push(b);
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
        const m = 4 * sc.spacing;
        const box = { x0: Math.min(b.x0, x[i] - m), y0: Math.min(b.y0, y[i] - m), x1: Math.max(b.x1, x[i] + m), y1: Math.max(b.y1, y[i] + m) };
        if (wide) {
          const g = 0.18 * Math.max(box.x1 - box.x0, box.y1 - box.y0);
          box.x0 -= g; box.x1 += g; box.y0 -= g; box.y1 += g;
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
      const s = sizeRef.current;
      const b = scene.bounds;
      const pad = 10;
      const v = fitBounds({ x0: b.x0 - pad, y0: b.y0 - pad, x1: b.x1 + pad, y1: b.y1 + pad },
        { width: s.width, height: s.height, insets: insets() }, { min: 0.01, max: 100 });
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

function Key({ scene, theme, open, onToggle }: { scene: Scene; theme: "light" | "dark"; open: boolean; onToggle: () => void }): JSX.Element {
  const d = scene.data;
  const c = d.counts;
  const families = d.families.map((f) => {
    const t = d.topics.find((tp) => tp.family === f.id)!;
    return { name: f.name, colour: t[theme] };
  });
  return (
    <aside className={`cloud__key${open ? " is-open" : ""}`} data-cl-chrome aria-label="Key">
      <ul className="cloud__marks">
        <li><i className="mk mk--author" /> {d.classes.author} <b>{fmt.format(c.author)}</b></li>
        <li><i className="mk mk--archive" /> {d.classes.archive} <b>{fmt.format(c.archive)}</b></li>
        <li><i className="mk mk--gem" /> {d.classes.gem} <b>{fmt.format(c.gems)}</b></li>
      </ul>
      <ul className="cloud__families">
        {families.map((f) => <li key={f.name}><i style={{ background: f.colour }} /> {f.name}</li>)}
        <li><i className="is-shared" /> Shared by several results</li>
        <li><i className="mk mk--open" /> Hypothesis 6.1, the open premise</li>
      </ul>
      <button type="button" className="cloud__about-toggle" aria-expanded={open} onClick={onToggle}>
        <span className="cloud__about-wide">{open ? "Less about this map" : "About this map"}</span>
        <span className="cloud__about-narrow">{open ? "Hide the key" : "Key"}</span>
      </button>
      {open && (
        <div className="cloud__about">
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
