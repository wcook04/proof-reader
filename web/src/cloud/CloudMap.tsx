// The whole Lean proof as a cloud a reader can go into. Every declaration the paper's numbered
// results reach is a point, placed once by tools/cloud_map.py: grouped by the paper's colour
// families, then its topics, then the numbered result each declaration serves alone, then the
// module, archive branch or Mathlib folder it was written in. Points shared by several results
// sit together in grey. Zooming in, or clicking a name, flies into a region; its parts are named
// as they gain room, then its declarations. Selecting a declaration lights what it uses and what
// uses it and opens a card; "Why it is needed" lights a chain of uses from Theorem 6.2 down to it.
//
// Interface borrowed from Will Cook's maps: the drill trail with exact Back, Esc retracing the
// trail, labels named whole or not at all, the docked card and the flat warm ground follow the
// Plectis atlas universe map (wcook04/plectis-atlas, site/assets/universe.js and universe.css).
// Camera input follows this reader's whole-proof map (web/src/map): d3-zoom, a click is a press
// that moves less than five pixels, views fitted with map/engine/camera. Drawing is plain canvas;
// names are HTML laid over it.

import { useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState, type JSX } from "react";
import { select } from "d3-selection";
import "d3-transition";
import { zoom as d3zoom, zoomIdentity, type ZoomBehavior, type ZoomTransform } from "d3-zoom";
import { wheelGate } from "../proof/graphWheel";
import { paperFile } from "../app/edition";
import { fitBounds } from "../map/engine/camera";
import {
  ARCHIVE, AUTHOR, THEMES, buildScene, transposed, chainToMain, kindWord, moduleWords, nearest, nodeLabel, sourceUrl,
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
  const hoverRef = useRef(-1);
  const hoverRegionRef = useRef(-1);
  const enteredRef = useRef(-1); // the region last flown into, which the trail keeps while the view stays on it
  const labelEls = useRef(new Map<string, HTMLElement>());
  const crumbKey = useRef("");
  const callbacks = useRef(props);
  callbacks.current = props;
  const themeRef = useRef(theme);
  themeRef.current = theme;
  const sceneRef = useRef<Scene | null>(null);
  sceneRef.current = scene;

  const [crumbs, setCrumbs] = useState<number[]>([0]);
  const [selected, setSelected] = useState(-1);
  const selectedRef = useRef(-1);
  selectedRef.current = selected;
  const [pathOn, setPathOn] = useState(false);
  const pathRef = useRef<number[] | null>(null);
  const [query, setQuery] = useState("");
  const [searchOpen, setSearchOpen] = useState(false);
  const [activeHit, setActiveHit] = useState(0);
  const [aboutOpen, setAboutOpen] = useState(false);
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
    return { top: narrow ? 64 : 72, right: 24 + card, bottom: narrow ? (selectedRef.current >= 0 ? sizeRef.current.height * 0.5 : keyH) : Math.min(keyH, 120), left: 24 };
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

  function regionBox(i: number) {
    const b = sceneRef.current!.data.regions[i].box;
    const pad = Math.max(6, (b[2] - b[0]) * 0.04);
    return { x0: b[0] - pad, y0: b[1] - pad, x1: b[2] + pad, y1: b[3] + pad };
  }

  function enterRegion(i: number) {
    enteredRef.current = i;
    fly(viewFor(regionBox(i)));
  }

  function flyToNode(i: number, rel?: number, wide = false) {
    const sc = sceneRef.current;
    if (!sc) return;
    const { x, y } = sc.data.nodes;
    const g = sc.data.nodes.group[i];
    const b = sc.data.regions[g].box;
    // Close enough that the declaration and its neighbours are named, never closer than its group.
    let half = Math.max(16 * sc.spacing, Math.min(30 * sc.spacing, Math.max(b[2] - b[0], b[3] - b[1]) / 2));
    // Opened on a subject from the Reader: one level further out, so its region is in view too.
    if (wide) half = Math.max(half * 2, Math.max(b[2] - b[0], b[3] - b[1]) / 2 + 4 * sc.spacing);
    const target = viewFor({ x0: x[i] - half, y0: y[i] - half, x1: x[i] + half, y1: y[i] + half }, rel ?? MAX_ZOOM);
    fly(target);
  }

  function relZoom() {
    return viewRef.current.k / fitKRef.current;
  }

  /** The zoom that fits a region in the view. */
  function fitK(i: number): number {
    const s = sizeRef.current;
    return fitBounds(regionBox(i), { width: s.width, height: s.height, insets: insets() }, { min: 0, max: 1e6 }).k;
  }

  /** The deepest named region the view has gone into: the camera is near or past the zoom that
   *  fits it, and the middle of the view is inside it. This is what the trail shows. */
  function currentChain(sc: Scene): number[] {
    const { width, height } = sizeRef.current;
    const t = viewRef.current;
    const cx = t.invertX(width / 2), cy = t.invertY(height / 2);
    const out = [0];
    let at = 0;
    for (;;) {
      let next = -1, best = Infinity;
      for (const c of sc.children[at]) {
        const r = sc.data.regions[c];
        if (r.quiet) continue;
        const [x0, y0, x1, y1] = r.box;
        if (cx < x0 || cx > x1 || cy < y0 || cy > y1) continue;
        // Going into a region means zooming well past the view of its parent.
        if (t.k < Math.max(fitK(c) * 0.82, fitK(at) * 1.3)) continue;
        const d = Math.hypot((x0 + x1) / 2 - cx, (y0 + y1) / 2 - cy);
        if (d < best) {
          best = d;
          next = c;
        }
      }
      if (next < 0) break;
      out.push(next);
      at = next;
    }
    // A region flown into by name stays in the trail while the view is still on it, even when it
    // nearly fills its parent.
    const e = enteredRef.current;
    if (e > 0 && !out.includes(e)) {
      const chain: number[] = [];
      for (let r = e; r >= 0; r = sc.data.regions[r].parent) chain.unshift(r);
      const [x0, y0, x1, y1] = sc.data.regions[e].box;
      const onIt = cx >= x0 && cx <= x1 && cy >= y0 && cy <= y1 && t.k >= fitK(e) * 0.82;
      if (onIt && chain.slice(0, out.length).every((r, i) => r === out[i])) return chain;
      if (!onIt) enteredRef.current = -1;
    }
    return out;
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
    const th = THEMES[themeRef.current];
    const { x, y, cls } = sc.data.nodes;
    const z = relZoom();
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.fillStyle = th.ground;
    ctx.fillRect(0, 0, width, height);

    // What is lit: a path, a declaration's neighbourhood, or a region under the pointer.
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
    } else if (hoverRegionRef.current > 0) {
      const r = hoverRegionRef.current;
      lit = new Uint8Array(sc.n);
      for (let i = 0; i < sc.n; i++) if (sc.chain[i].includes(r)) lit[i] = 1;
    }

    // Marks grow a little as the camera goes in, never into blobs.
    const grow = Math.pow(z, 0.42);
    const radius = [Math.min(2.3 * grow, 7.5), Math.min(1.9 * grow, 6.2), Math.min(1.45 * grow, 4.8)];
    const resultR = Math.min(4.2 * grow, 11);
    const x0 = t.invertX(-12), x1 = t.invertX(width + 12), y0 = t.invertY(-12), y1 = t.invertY(height + 12);
    const styles = sc.styles[themeRef.current];
    const styleOf = sc.styleOf[themeRef.current];
    ctx.setTransform(dpr * t.k, 0, 0, dpr * t.k, dpr * t.x, dpr * t.y);
    const k = t.k;

    const drawMarks = (pass: "dim" | "lit" | "all") => {
      const ring = radius[ARCHIVE] >= 3.4;
      // Batch by style: one path per colour.
      const buckets = new Map<number, number[]>();
      for (let i = 0; i < sc.n; i++) {
        if (sc.isResult[i]) continue;
        if (pass === "dim" && lit![i]) continue;
        if (pass === "lit" && !lit![i]) continue;
        if (x[i] < x0 || x[i] > x1 || y[i] < y0 || y[i] > y1) continue;
        const s = styleOf[i] * 4 + cls[i];
        let b = buckets.get(s);
        if (!b) buckets.set(s, (b = []));
        b.push(i);
      }
      for (const [s, list] of buckets) {
        const st = styles[s >> 2];
        const c = s & 3;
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

    // Soft fields behind the regions: families, then their topics and results, then modules once
    // they have room. Each is its points' hull with a wide round border in the same flat colour.
    ctx.lineJoin = "round";
    for (const h of sc.hulls) {
      const r = sc.data.regions[h.region];
      if (r.box[2] < x0 || r.box[0] > x1 || r.box[3] < y0 || r.box[1] > y1) continue;
      const screen = Math.max(r.box[2] - r.box[0], r.box[3] - r.box[1]) * k;
      if (h.depth >= 3 && screen < 70) continue;
      // A field much larger than the screen is only a wash behind everything: the trail names it.
      if (screen > 1.8 * Math.max(sizeRef.current.width, sizeRef.current.height) && sc.data.regions[h.region].parent >= 0) continue;
      const pad = sc.spacing * (h.depth === 1 ? 4.2 : h.depth === 2 ? 2.6 : 1.5);
      const p = h.pts;
      ctx.beginPath();
      ctx.moveTo(p[0], p[1]);
      for (let q = 2; q < p.length; q += 2) ctx.lineTo(p[q], p[q + 1]);
      ctx.closePath();
      ctx.fillStyle = h.colour[themeRef.current];
      ctx.strokeStyle = h.colour[themeRef.current];
      ctx.lineWidth = pad * 2;
      ctx.globalAlpha = lit ? 0.4 : h.depth >= 3 ? Math.min(1, (screen - 70) / 110) : 1;
      ctx.stroke();
      ctx.fill();
    }
    ctx.globalAlpha = 1;

    if (lit) {
      ctx.globalAlpha = themeRef.current === "dark" ? 0.2 : 0.22;
      drawMarks("dim");
      ctx.globalAlpha = 1;
    } else drawMarks("all");

    // Uses and users of the lit declaration, as thin curves.
    const curve = (a: number, b: number, bend: number) => {
      const mx = (x[a] + x[b]) / 2, my = (y[a] + y[b]) / 2;
      const dx = x[b] - x[a], dy = y[b] - y[a];
      ctx.moveTo(x[a], y[a]);
      ctx.quadraticCurveTo(mx - dy * bend, my + dx * bend, x[b], y[b]);
    };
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
    if (lit) drawMarks("lit");

    // Numbered results: larger, with a ring in ink; Theorem 6.2 twice ringed.
    const main = sc.data.main, open = sc.data.open;
    for (const key of Object.keys(sc.data.nodes.result)) {
      const i = +key;
      if (x[i] < x0 || x[i] > x1 || y[i] < y0 || y[i] > y1) continue;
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

    // The trail follows the camera.
    const now = currentChain(sc);
    const keyNow = now.join(".");
    if (keyNow !== crumbKey.current) {
      crumbKey.current = keyNow;
      setCrumbs(now);
    }
    updateLabels(sc, now, lit, radius, resultR);
  }

  function updateLabels(sc: Scene, now: number[], lit: Uint8Array | null, radius: number[], resultR: number) {
    const layer = layerRef.current;
    if (!layer) return;
    const { width, height } = sizeRef.current;
    const t = viewRef.current;
    const z = relZoom();
    const regions = sc.data.regions;
    const specs: LabelSpec[] = [];
    const here = now[now.length - 1];
    const minSide = Math.min(width, height);
    // Regions: the parts of where the view is, their parts when they have room, and neighbours.
    const consider = new Set<number>();
    const addKids = (r: number, depth: number) => {
      for (const c of sc.children[r]) {
        if (regions[c].quiet) continue;
        consider.add(c);
        const [bx0, by0, bx1, by1] = regions[c].box;
        const s = Math.max(bx1 - bx0, by1 - by0) * t.k;
        // Name a part's own parts once it takes up much of the screen.
        const area = (bx1 - bx0) * (by1 - by0) * t.k * t.k;
        if (depth > 0 && (area > width * height * 0.34 || s > minSide * 1.1)) addKids(c, depth - 1);
      }
    };
    addKids(here, 2);
    if (now.length > 1) for (const c of sc.children[now[now.length - 2]]) if (c !== here && !regions[c].quiet) consider.add(c);
    const chainNow = pathRef.current;
    for (const i of chainNow ? [] : consider) {
      const r = regions[i];
      const [bx0, by0, bx1, by1] = r.box;
      const s = Math.max(bx1 - bx0, by1 - by0) * t.k;
      if (s < 34) continue;
      // A region that fills the view is named by the trail instead.
      if (s > minSide * 1.25 && sc.children[i].some((c) => !regions[c].quiet)) continue;
      const sx = t.applyX(r.at[0]), sy = t.applyY(r.at[1]);
      if (sx < -40 || sx > width + 40 || sy < -20 || sy > height + 20) continue;
      const big = r.kind === "family" || r.kind === "shared" || (r.kind === "result" && sc.depth[i] === 1);
      const tier = big ? "a" : r.kind === "topic" || r.kind === "result" || r.kind === "class" ? "b" : "c";
      const neighbour = now.length > 1 && regions[i].parent === now[now.length - 2] && i !== here;
      // Groups are named alone; their sizes show in the search and the trail's card.
      const sub = r.sub && (r.kind === "result" || r.kind === "topic") ? r.sub : tier === "c" ? undefined : plural(r.n, "declaration", "declarations");
      if (r.kind === "mathlib" && s < 120) continue;
      specs.push({
        id: `r${i}`, kind: "region", tier, text: r.label, sub, x: sx, y: sy, anchor: "centre",
        priority: PRI.region + (tier === "a" ? 3e6 : tier === "b" ? 2e6 : 1e6) + r.n - (neighbour ? 5e5 : 0) - (r.kind === "mathlib" ? 4e5 : 0),
        tone: r.tone, region: i, faint: neighbour || !!lit,
      });
    }
    // A region whose parts are named gives way to them: the trail and the parts say where it is.
    const namedParents = new Set(specs.map((sp) => regions[sp.region!].parent));
    for (let q = specs.length - 1; q >= 0; q--) if (namedParents.has(specs[q].region!)) specs.splice(q, 1);
    // At most ten small regions are named at once, the largest; the rest are named while the
    // pointer is over one of their declarations.
    const under = new Set(hoverRef.current >= 0 ? sc.chain[hoverRef.current] : []);
    const small = specs.filter((sp) => sp.kind === "region" && sp.tier === "c" && !under.has(sp.region!));
    if (small.length > 10) {
      small.sort((a, b) => b.priority - a.priority);
      const drop = new Set(small.slice(10));
      for (let q = specs.length - 1; q >= 0; q--) if (drop.has(specs[q])) specs.splice(q, 1);
    }
    // Numbered results: Theorem 6.2 and Hypothesis 6.1 always; the others once inside the cloud,
    // unless their region is already named.
    const { x, y } = sc.data.nodes;
    const namedHeads = new Set(specs.map((sp) => (sp.region !== undefined ? regions[sp.region].head : undefined)).filter((h) => h !== undefined));
    for (const key of Object.keys(sc.data.nodes.result)) {
      const i = +key;
      if (namedHeads.has(i) && i !== sc.data.main && i !== sc.data.open && i !== selectedRef.current) continue;
      const always = i === sc.data.main || i === sc.data.open || i === selectedRef.current;
      if (!always && (now.length < 2 ? z < 1.7 : !sc.chain[i].includes(here))) continue;
      const sx = t.applyX(x[i]), sy = t.applyY(y[i]);
      if (sx < -10 || sx > width + 10 || sy < -10 || sy > height + 10) continue;
      const res = sc.data.nodes.result[i];
      const words = i === sc.data.open ? "The open premise" : res.title;
      specs.push({
        id: `n${i}`, kind: "result", tier: "r", text: res.label, sub: words, x: sx + resultR + 7, y: sy, anchor: "left", r: resultR + 3,
        priority: (i === selectedRef.current ? PRI.focus : i === sc.data.main ? PRI.main + 1 : always ? PRI.main : PRI.result) + (sc.data.nodes.cites[i] ?? 0),
        node: i, open: i === sc.data.open,
        dim: !!lit && !lit[i],
      });
    }
    // Declarations, once there is room between them: plain titles first, Lean names closer in.
    const spacingPx = sc.spacing * t.k;
    if (spacingPx > 30 || lit) {
      // In a chain every step is named, however far out the camera is.
      const x0 = t.invertX(0), x1 = t.invertX(width), y0 = t.invertY(0), y1 = t.invertY(height);
      const names = spacingPx > 40;
      const cand: number[] = [];
      for (let i = 0; i < sc.n; i++) {
        if (sc.isResult[i]) continue;
        if (x[i] < x0 || x[i] > x1 || y[i] < y0 || y[i] > y1) continue;
        const named = !!sc.data.nodes.title[i] || names;
        if (lit ? !lit[i] && !(named && spacingPx > 30 && !chainNow) : !named) continue;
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
          if (spec.region !== undefined) enterRegion(spec.region);
          else if (spec.node !== undefined) choose(spec.node, true);
        });
        el.addEventListener("pointerenter", () => {
          if (spec.region !== undefined) hoverRegionRef.current = spec.region;
          else if (spec.node !== undefined) hoverRef.current = spec.node;
          schedule();
        });
        el.addEventListener("pointerleave", () => {
          hoverRegionRef.current = -1;
          hoverRef.current = -1;
          schedule();
        });
        layer.appendChild(el);
        labelEls.current.set(p.spec.id, el);
      }
      const s = p.spec;
      const cls = `cl-label cl-label--${s.kind} cl-tier-${s.tier}${s.faint ? " is-faint" : ""}${s.dim ? " is-dim" : ""}${s.open ? " is-open" : ""}`;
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
    // The tip for a hovered declaration that is not already named.
    const tip = tipRef.current;
    const hov = hoverRef.current;
    if (tip) {
      if (hov >= 0 && !seen.has(`n${hov}`)) {
        const lab = nodeLabel(sc.data, hov);
        tip.textContent = lab.text;
        tip.className = `cl-tip is-on${lab.plain ? "" : " is-code"}`;
        tip.style.transform = `translate(${Math.round(t.applyX(x[hov]) + 10)}px, ${Math.round(t.applyY(y[hov]) - 10)}px)`;
      } else tip.className = "cl-tip";
    }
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
  function choose(i: number, flyTo: boolean, wide = false) {
    setSelected(i);
    selectedRef.current = i;
    setPathOn(false);
    pathRef.current = null;
    if (flyTo) requestAnimationFrame(() => flyToNode(i, undefined, wide));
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
    const sc = sceneRef.current;
    if (!sc) return;
    if (crumbs.length > 1) enterRegion(crumbs[crumbs.length - 2]);
    else callbacks.current.onBack();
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
    const z = d3zoom<HTMLDivElement, unknown>()
      .filter((e: Event) => {
        const target = e.target as HTMLElement;
        if (target.closest("[data-cl-chrome]")) return false;
        if (e.type === "wheel") return false; // handled below, one to one
        return !(e as MouseEvent).button;
      })
      .on("zoom", (e) => {
        viewRef.current = e.transform;
        schedule();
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
      if (e.ctrlKey || notched) {
        const r = wrap.getBoundingClientRect();
        const px = e.clientX - r.left, py = e.clientY - r.top;
        const lo = fitKRef.current * 0.5, hi = fitKRef.current * MAX_ZOOM;
        const k = Math.max(lo, Math.min(hi, t.k * Math.exp(-dy * (e.ctrlKey ? 0.01 : 0.0022))));
        const wx = t.invertX(px), wy = t.invertY(py);
        next = zoomIdentity.translate(px - wx * k, py - wy * k).scale(k);
      } else next = t.translate(-dx / t.k, -dy / t.k);
      z.transform(sel, next);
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
  }, [theme, selected, pathOn, schedule]);

  // Pointer: hover lights a declaration; a click (a press that hardly moves) selects or goes in.
  useEffect(() => {
    const wrap = wrapRef.current;
    if (!wrap || !scene) return;
    let down: { x: number; y: number } | null = null;
    const local = (e: PointerEvent) => {
      const r = wrap.getBoundingClientRect();
      return { x: e.clientX - r.left, y: e.clientY - r.top };
    };
    const hitAt = (p: { x: number; y: number }, px: number) => {
      const t = viewRef.current;
      return nearest(scene, t.invertX(p.x), t.invertY(p.y), px / t.k);
    };
    const onMove = (e: PointerEvent) => {
      if ((e.target as HTMLElement).closest("[data-cl-chrome], .cl-label")) return;
      if (e.pointerType !== "mouse") return;
      const i = down ? -1 : hitAt(local(e), 9);
      if (i !== hoverRef.current) {
        hoverRef.current = i;
        wrap.style.cursor = i >= 0 ? "pointer" : "";
        schedule();
      }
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
      const i = hitAt(p, e.pointerType === "mouse" ? 9 : 18);
      if (i >= 0) {
        choose(i, false);
        return;
      }
      // Empty ground: go one level into the region under the pointer, or let go of a selection.
      if (selectedRef.current >= 0) {
        clear();
        return;
      }
      const near = hitAt(p, 60);
      if (near >= 0) {
        const chain = scene.chain[near].filter((r) => !scene.data.regions[r].quiet);
        const here = currentChain(scene);
        const next = chain[here.length] ?? -1;
        if (next > 0 && chain[here.length - 1] === here[here.length - 1]) enterRegion(next);
      }
    };
    const onLeave = () => {
      if (hoverRef.current >= 0) {
        hoverRef.current = -1;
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

  // Keys: / searches, Esc lets go of one thing at a time, + and − zoom, 0 fits.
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
        else if (crumbs.length > 1) enterRegion(crumbs[crumbs.length - 2]);
        return;
      }
      if (e.metaKey || e.ctrlKey || e.altKey) return;
      if (e.key === "+" || e.key === "=") zoomBy(1.6);
      else if (e.key === "-" || e.key === "_") zoomBy(1 / 1.6);
      else if (e.key === "0") enterRegion(0);
    };
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  });

  function zoomBy(f: number) {
    const wrap = wrapRef.current;
    const z = zoomRef.current;
    if (!wrap || !z) return;
    if (reducedMotion()) z.scaleBy(select(wrap), f);
    else z.scaleBy(select(wrap).transition().duration(260), f);
  }

  // The focus prop flies to its declaration.
  useEffect(() => {
    if (!scene || !focus) return;
    const i = scene.data.nodes.name.indexOf(focus);
    if (i < 0) return;
    const id = requestAnimationFrame(() => choose(i, true, true));
    return () => cancelAnimationFrame(id);
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [scene, focus]);

  // Path mode fits the chain.
  useEffect(() => {
    if (!scene || !path) return;
    const { x, y } = scene.data.nodes;
    let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    for (const i of path) {
      x0 = Math.min(x0, x[i]); x1 = Math.max(x1, x[i]);
      y0 = Math.min(y0, y[i]); y1 = Math.max(y1, y[i]);
    }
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
      enterRegion(h.region);
    } else if (h.node !== undefined) choose(h.node, true);
  }

  // ---- render
  const sc = scene;
  const regions = sc?.data.regions;
  const card = sc && selected >= 0 ? <Card scene={sc} node={selected} pathOn={pathOn} path={path} theme={theme}
    onPath={() => setPathOn((v) => !v)} onClose={clear} onStep={(i) => flyToNode(i, 24)}
    onOpenDeclaration={(n) => callbacks.current.onOpenDeclaration(n)} onOpenPassage={(p) => callbacks.current.onOpenPassage(p)} /> : null;

  return (
    <div className={`cloud cloud--${theme}`} data-theme={theme} ref={wrapRef}>
      <canvas ref={canvasRef} className="cloud__canvas" aria-hidden="true" />
      <div ref={layerRef} className="cloud__labels" />
      <div ref={tipRef} className="cl-tip" aria-hidden="true" />
      {error && <p className="cloud__status">The map could not load: {error}</p>}
      {!sc && !error && <p className="cloud__status">Drawing the map…</p>}
      {sc && regions && (
        <>
          <nav className="cloud__trail" aria-label="Where you are in the map" data-cl-chrome>
            <button type="button" className="cloud__back" onClick={back}>
              <span aria-hidden="true">←</span> {crumbs.length > 1 ? "Back" : "Back to the paper"}
            </button>
            <ol>
              {crumbs.map((r, i) => (
                <li key={r}>
                  {i < crumbs.length - 1
                    ? <button type="button" onClick={() => enterRegion(r)}>{regions[r].label}</button>
                    : <span aria-current="location">{regions[r].label}</span>}
                </li>
              ))}
            </ol>
          </nav>
          <div className={`cloud__search${searchOpen || query ? " is-open" : ""}`} data-cl-chrome role="search">
            <input ref={searchRef} type="search" value={query} placeholder={sizeRef.current.width < 700 ? "Search" : "Search declarations and results"}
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
            <button type="button" onClick={() => enterRegion(0)}>Whole proof</button>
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
