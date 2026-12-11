// The whole-proof cloud's data (cloud.json, written by tools/cloud_map.py) and what the
// browser derives from it once: colours per theme, adjacency, a spatial index and the
// region tree. The layout itself arrives finished; nothing here moves a point.
//
// Colour mixing in Oklab is ported from the Plectis atlas universe map
// (wcook04/plectis-atlas, site/assets/universe.js, "Colour, mixed in Oklab").

export const AUTHOR = 0;
export const ARCHIVE = 1;
export const GEM = 2;

export interface CloudRegion {
  kind: "whole" | "family" | "topic" | "result" | "shared" | "class" | "module" | "branch" | "folder" | "mathlib";
  label: string;
  sub?: string;
  parent: number;
  tone?: number;
  box: [number, number, number, number];
  at: [number, number];
  n: number;
  counts: [number, number, number];
  results?: string[];
  quiet: boolean;
  /** For a numbered result's region: the result's declaration. */
  head?: number;
  /** Optional (newer cloud.json): depth below the whole proof, child regions, and whether it is a leaf.
   *  When absent they are derived from `parent`. */
  depth?: number;
  children?: number[];
  leaf?: boolean;
}

export interface CloudData {
  schema: number;
  slug: string;
  provenance: string;
  method_short: string;
  caption: string;
  counts: Record<string, number>;
  urls: { author: string; archive: string; mathlib: string };
  classes: { author: string; archive: string; gem: string };
  modules: { name: string; path: string; class: string; title: string | null; source_path?: string }[];
  mathlib_modules: string[];
  topics: { id: string; name: string; family: string; index: number; light: string; dark: string }[];
  families: { id: string; name: string }[];
  main: number;
  open: number | null;
  kinds: string[];
  nodes: {
    name: string[];
    kind: number[];
    cls: number[];
    x: number[];
    y: number[];
    module: number[];
    line: number[];
    end: number[];
    upstream: number[];
    in_edition: number[];
    group: number[];
    tone: number[];
    cites: number[];
    toward: number[];
    reach: number[];
    title: Record<string, string>;
    passages: Record<string, string[]>;
    result: Record<string, { label: string; title: string }>;
    /** Optional (newer cloud.json): each declaration's leaf region. Derived from `group` when absent. */
    leaf?: number[];
  };
  edges: number[];
  regions: CloudRegion[];
}

export type Rgb = [number, number, number];

export interface Theme {
  ground: string;
  groundRgb: Rgb;
  ink: string;
  muted: string;
  neutral: Rgb; // declarations shared by several results
  open: string; // Hypothesis 6.1
  uses: string; // what a declaration uses
  users: string; // what uses it
  path: string;
}

export const THEMES: Record<"light" | "dark", Theme> = {
  light: {
    ground: "#f7f2e9",
    groundRgb: [0xf7 / 255, 0xf2 / 255, 0xe9 / 255],
    ink: "#1d1823",
    muted: "#5c5463",
    neutral: [0x6b / 255, 0x62 / 255, 0x70 / 255],
    open: "#9a4a06",
    uses: "#3d4476",
    users: "#9a4a06",
    path: "#1d1823",
  },
  dark: {
    ground: "#16111d",
    groundRgb: [0x16 / 255, 0x11 / 255, 0x1d / 255],
    ink: "#f2eadf",
    muted: "#b9b1c2",
    neutral: [0xa9 / 255, 0xa1 / 255, 0xb2 / 255],
    open: "#f3a43a",
    uses: "#b3b9ee",
    users: "#f3a43a",
    path: "#f7efe4",
  },
};

// ---- Colour ------------------------------------------------------------------

const toLinear = (c: number) => (c <= 0.04045 ? c / 12.92 : Math.pow((c + 0.055) / 1.055, 2.4));
const toGamma = (c: number) => (c <= 0.0031308 ? 12.92 * c : 1.055 * Math.pow(c, 1 / 2.4) - 0.055);

function rgbToOklab(c: Rgb): Rgb {
  const r = toLinear(c[0]), g = toLinear(c[1]), b = toLinear(c[2]);
  const l = Math.cbrt(0.4122214708 * r + 0.5363325363 * g + 0.0514459929 * b);
  const m = Math.cbrt(0.2119034982 * r + 0.6806995451 * g + 0.1073969566 * b);
  const s = Math.cbrt(0.0883024619 * r + 0.2817188376 * g + 0.6299787005 * b);
  return [0.2104542553 * l + 0.793617785 * m - 0.0040720468 * s,
    1.9779984951 * l - 2.428592205 * m + 0.4505937099 * s,
    0.0259040371 * l + 0.7827717662 * m - 0.808675766 * s];
}

function oklabToRgb(c: Rgb): Rgb {
  const l = Math.pow(c[0] + 0.3963377774 * c[1] + 0.2158037573 * c[2], 3);
  const m = Math.pow(c[0] - 0.1055613458 * c[1] - 0.0638541728 * c[2], 3);
  const s = Math.pow(c[0] - 0.0894841775 * c[1] - 1.291485548 * c[2], 3);
  const clamp = (v: number) => Math.max(0, Math.min(1, v));
  return [clamp(toGamma(4.0767416621 * l - 3.3077115913 * m + 0.2309699292 * s)),
    clamp(toGamma(-1.2684380046 * l + 2.6097574011 * m - 0.3413193965 * s)),
    clamp(toGamma(-0.0041960863 * l - 0.7034186147 * m + 1.707614701 * s))];
}

/** An `oklch(L C h)` string as sRGB. */
export function parseOklch(text: string): Rgb {
  const m = /oklch\(\s*([\d.]+)\s+([\d.]+)\s+([\d.]+)/.exec(text);
  if (!m) return [0.5, 0.5, 0.5];
  const L = +m[1], C = +m[2], h = (+m[3] * Math.PI) / 180;
  return oklabToRgb([L, C * Math.cos(h), C * Math.sin(h)]);
}

export function mix(a: Rgb, b: Rgb, t: number): Rgb {
  const p = rgbToOklab(a), q = rgbToOklab(b);
  return oklabToRgb([p[0] + (q[0] - p[0]) * t, p[1] + (q[1] - p[1]) * t, p[2] + (q[2] - p[2]) * t]);
}

export const css = (c: Rgb) => `rgb(${Math.round(c[0] * 255)} ${Math.round(c[1] * 255)} ${Math.round(c[2] * 255)})`;

// ---- Scene ---------------------------------------------------------------------

/** How far each kind of mark is mixed toward the ground: the author's own darkest. */
const FADE = [0, 0.42, 0.66];

export interface Scene {
  data: CloudData;
  n: number;
  out: Int32Array[]; // what each declaration uses
  inn: Int32Array[]; // what uses it
  chain: number[][]; // region chain of each node, outermost first (region indices)
  children: number[][]; // child regions
  depth: number[]; // region depth
  inEdition: Uint8Array;
  isResult: Uint8Array;
  grid: Map<number, number[]>;
  cell: number;
  bounds: { x0: number; y0: number; x1: number; y1: number };
  /** Per theme, per node: fill colour index into `styles`. */
  styleOf: Record<"light" | "dark", Uint16Array>;
  styles: Record<"light" | "dark", { fill: string; ring: string | null }[]>;
  toneCss: Record<"light" | "dark", string[]>;
  search: { text: string; node?: number; region?: number }[];
  /** Median distance from a declaration to its nearest neighbour, in layout units. */
  spacing: number;
  /** Named child regions (quiet ones folded into their parent), in data order. */
  kids: number[][];
  /** The nearest named region at or above each region (a quiet region gives its parent). */
  named: Int32Array;
  /** Each declaration's leaf: the deepest named region holding it. */
  leafOf: Int32Array;
  /** Each named region's own cloud: the convex hull of its points (x, y pairs; one or two points
   *  for a tiny group), drawn with a round border into a soft blob. The layout packs siblings as
   *  separate convex blobs, so these do not overlap. */
  hullOf: Float64Array[][];
  /** The focused cloud's outline: the union of its sub-clouds' hulls and a point for each
   *  declaration it holds outside them, so the outline hugs its parts without empty wedges. */
  shapes: Float64Array[][];
  /** Per theme, per region: the flat colours its cloud is drawn in. */
  paint: Record<"light" | "dark", RegionPaint[]>;
  /** Per theme, per class: the grey a declaration outside the focused cloud is drawn in. */
  grey: Record<"light" | "dark", { fill: string; ring: string | null }[]>;
}

/** A cloud's colours, each already mixed with the ground so nested clouds stay opaque and cheap.
 *  After the Plectis atlas universe map: a region is a flat tint of the ground edged by a hairline,
 *  a heavier edge when pointed at; parts of one cloud alternate three tints of its topic colour so
 *  neighbours read apart. */
export interface RegionPaint {
  /** The focused cloud's own field. */
  focus: string;
  /** Its crisp outline. */
  edge: string;
  /** A part of the focused cloud: three tints, so neighbouring parts differ. */
  shade: [string, string, string];
  /** A part's hairline edge. */
  line: string;
  /** A part under the pointer. */
  hot: string;
  /** A part's own parts: a hairline only. */
  inner: string;
  /** Around the focus: a flat slice of the ground, edged by a hairline. */
  grey: string;
  greyLine: string;
  greyHot: string;
  greyEdge: string;
}

/** Andrew's monotone chain: the convex hull of a point set, as x, y pairs. */
function hull(px: number[], py: number[]): Float64Array {
  if (px.length < 3) return Float64Array.from(px.flatMap((x, i) => [x, py[i]]));
  const idx = px.map((_, i) => i).sort((a, b) => px[a] - px[b] || py[a] - py[b]);
  const cross = (o: number, a: number, b: number) => (px[a] - px[o]) * (py[b] - py[o]) - (py[a] - py[o]) * (px[b] - px[o]);
  const lower: number[] = [], upper: number[] = [];
  for (const i of idx) {
    while (lower.length >= 2 && cross(lower[lower.length - 2], lower[lower.length - 1], i) <= 0) lower.pop();
    lower.push(i);
  }
  for (let j = idx.length - 1; j >= 0; j--) {
    const i = idx[j];
    while (upper.length >= 2 && cross(upper[upper.length - 2], upper[upper.length - 1], i) <= 0) upper.pop();
    upper.push(i);
  }
  const ring = lower.slice(0, -1).concat(upper.slice(0, -1));
  const out = new Float64Array(ring.length * 2);
  ring.forEach((i, k) => {
    out[2 * k] = px[i];
    out[2 * k + 1] = py[i];
  });
  return out;
}

const key = (gx: number, gy: number) => gx * 100003 + gy;

/** The same cloud with its axes exchanged, for a tall screen: the layout is landscape. */
export function transposed(data: CloudData): CloudData {
  return {
    ...data,
    nodes: { ...data.nodes, x: data.nodes.y, y: data.nodes.x },
    regions: data.regions.map((r) => ({ ...r, box: [r.box[1], r.box[0], r.box[3], r.box[2]], at: [r.at[1], r.at[0]] })),
  };
}

export function buildScene(data: CloudData): Scene {
  const n = data.nodes.name.length;
  const outL: number[][] = Array.from({ length: n }, () => []);
  const inL: number[][] = Array.from({ length: n }, () => []);
  for (let i = 0; i < data.edges.length; i += 2) {
    outL[data.edges[i]].push(data.edges[i + 1]);
    inL[data.edges[i + 1]].push(data.edges[i]);
  }
  const regions = data.regions;
  const children: number[][] = regions.map((r) => (r.children ? r.children.slice() : []));
  const depth = regions.map((r) => r.depth ?? 0);
  const given = regions.some((r) => r.children);
  // Parents may come after their children in a file: derive depth by walking up.
  regions.forEach((r, i) => {
    if (r.parent >= 0 && !given) children[r.parent].push(i);
    if (r.depth === undefined) {
      let d = 0;
      for (let q = r.parent; q >= 0 && d < 64; q = regions[q].parent) d++;
      depth[i] = d;
    }
  });
  const named = new Int32Array(regions.length);
  regions.forEach((_, i) => {
    let q = i;
    while (q > 0 && regions[q].quiet) q = regions[q].parent;
    named[i] = Math.max(0, q);
  });
  const kids = children.map((list) => list.filter((c) => !regions[c].quiet && regions[c].n > 0));
  const chainOf = (g: number) => {
    const c: number[] = [];
    for (let r = g; r >= 0; r = regions[r].parent) c.unshift(r);
    return c;
  };
  const chainCache = new Map<number, number[]>();
  const chain = data.nodes.group.map((g) => {
    if (!chainCache.has(g)) chainCache.set(g, chainOf(g));
    return chainCache.get(g)!;
  });
  const inEdition = new Uint8Array(n);
  for (const i of data.nodes.in_edition) inEdition[i] = 1;
  const isResult = new Uint8Array(n);
  for (const k of Object.keys(data.nodes.result)) isResult[+k] = 1;

  const { x, y } = data.nodes;
  let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  for (let i = 0; i < n; i++) {
    x0 = Math.min(x0, x[i]); x1 = Math.max(x1, x[i]);
    y0 = Math.min(y0, y[i]); y1 = Math.max(y1, y[i]);
  }
  const cell = 12;
  const grid = new Map<number, number[]>();
  for (let i = 0; i < n; i++) {
    const k = key(Math.floor(x[i] / cell), Math.floor(y[i] / cell));
    let list = grid.get(k);
    if (!list) grid.set(k, (list = []));
    list.push(i);
  }

  const styles = { light: [] as { fill: string; ring: string | null }[], dark: [] as { fill: string; ring: string | null }[] };
  const styleOf = { light: new Uint16Array(n), dark: new Uint16Array(n) };
  const toneCss = { light: [] as string[], dark: [] as string[] };
  for (const theme of ["light", "dark"] as const) {
    const t = THEMES[theme];
    const tones = data.topics.map((tp) => parseOklch(tp[theme]));
    toneCss[theme] = data.topics.map((tp) => tp[theme]);
    const seen = new Map<string, number>();
    for (let i = 0; i < n; i++) {
      const base = data.nodes.tone[i] >= 0 ? tones[data.nodes.tone[i]] : t.neutral;
      const c = data.nodes.cls[i];
      const fill = css(mix(base, t.groundRgb, FADE[c]));
      const ring = c === ARCHIVE ? css(mix(base, t.groundRgb, 0.18)) : null;
      const id = `${fill}|${ring}`;
      if (!seen.has(id)) {
        seen.set(id, styles[theme].length);
        styles[theme].push({ fill, ring });
      }
      styleOf[theme][i] = seen.get(id)!;
    }
  }

  const search: Scene["search"] = [];
  for (let i = 0; i < n; i++) {
    const r = data.nodes.result[i];
    const title = data.nodes.title[i];
    search.push({ text: [r?.label, r?.title, title, data.nodes.name[i]].filter(Boolean).join("   ").toLowerCase(), node: i });
  }
  regions.forEach((r, i) => {
    if (i > 0 && !r.quiet) search.push({ text: `${r.label} ${r.sub ?? ""}`.toLowerCase(), region: i });
  });

  const near: number[] = [];
  for (let i = 0; i < n; i += Math.max(1, Math.floor(n / 600))) {
    const gx = Math.floor(x[i] / cell), gy = Math.floor(y[i] / cell);
    let best = Infinity;
    for (let ox = -1; ox <= 1; ox++) for (let oy = -1; oy <= 1; oy++) {
      for (const j of grid.get(key(gx + ox, gy + oy)) ?? []) {
        if (j !== i) best = Math.min(best, Math.hypot(x[j] - x[i], y[j] - y[i]));
      }
    }
    if (best < Infinity) near.push(best);
  }
  near.sort((a, b) => a - b);
  const spacing = near[Math.floor(near.length / 2)] ?? 4;

  const leafOf = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const given = data.nodes.leaf?.[i];
    leafOf[i] = named[given !== undefined && given >= 0 ? given : data.nodes.group[i]];
  }

  // Each named region's cloud: its own convex hull, and, for an outline, its parts' hulls.
  const members: number[][] = regions.map(() => []);
  for (let i = 0; i < n; i++) for (const r of chain[i]) members[r].push(i);
  const hullOf: Float64Array[][] = regions.map((_, i) =>
    i === 0 || named[i] !== i || !members[i].length ? [] : [hull(members[i].map((k) => x[k]), members[i].map((k) => y[k]))]);
  const shapes: Float64Array[][] = regions.map((_, i) => {
    if (!hullOf[i].length) return [];
    if (!kids[i].length) return hullOf[i];
    const out = kids[i].flatMap((c) => hullOf[c]);
    // Declarations held directly (in quiet parts), each as a point.
    for (const k of members[i]) {
      let q = data.nodes.group[k];
      while (q >= 0 && q !== i && !kids[i].includes(q)) q = regions[q].parent;
      if (q === i) out.push(Float64Array.of(x[k], y[k]));
    }
    return out;
  });
  const paint = { light: [] as RegionPaint[], dark: [] as RegionPaint[] };
  const grey = { light: [] as { fill: string; ring: string | null }[], dark: [] as { fill: string; ring: string | null }[] };
  const toneOf = regions.map((r, i) => {
    if (r.tone !== undefined && r.tone >= 0) return r.tone;
    const tally = new Map<number, number>();
    for (const k of members[i]) tally.set(data.nodes.tone[k], (tally.get(data.nodes.tone[k]) ?? 0) + 1);
    let tone = -1, most = -1;
    for (const [t, c] of tally) if (c > most) { most = c; tone = t; }
    return tone;
  });
  for (const theme of ["light", "dark"] as const) {
    const th = THEMES[theme];
    const g = th.groundRgb;
    const dark = theme === "dark";
    for (let c = 0; c < 3; c++) {
      grey[theme].push({ fill: css(mix(th.neutral, g, Math.min(0.86, FADE[c] + 0.32))), ring: c === ARCHIVE ? css(mix(th.neutral, g, 0.5)) : null });
    }
    regions.forEach((_, i) => {
      const base = toneOf[i] >= 0 ? parseOklch(data.topics[toneOf[i]][theme]) : th.neutral;
      paint[theme].push({
        focus: css(mix(base, g, dark ? 0.9 : 0.935)),
        edge: css(mix(base, g, dark ? 0.3 : 0.28)),
        shade: dark
          ? [css(mix(base, g, 0.76)), css(mix(base, g, 0.82)), css(mix(base, g, 0.71))]
          : [css(mix(base, g, 0.83)), css(mix(base, g, 0.875)), css(mix(base, g, 0.79))],
        line: css(mix(base, g, dark ? 0.5 : 0.55)),
        hot: css(mix(base, g, dark ? 0.64 : 0.72)),
        inner: css(mix(base, g, dark ? 0.6 : 0.66)),
        grey: css(mix(th.neutral, g, dark ? 0.935 : 0.94)),
        greyLine: css(mix(th.neutral, g, dark ? 0.82 : 0.8)),
        greyHot: css(mix(th.neutral, g, dark ? 0.87 : 0.88)),
        greyEdge: css(mix(th.neutral, g, 0.45)),
      });
    });
  }

  return {
    data, n, spacing, kids, named, leafOf, hullOf, shapes, paint, grey,
    out: outL.map((l) => Int32Array.from(l)),
    inn: inL.map((l) => Int32Array.from(l)),
    chain, children, depth, inEdition, isResult, grid, cell,
    bounds: { x0, y0, x1, y1 }, styleOf, styles, toneCss, search,
  };
}

/** The declaration nearest a world point within `radius`, or -1. */
export function nearest(scene: Scene, wx: number, wy: number, radius: number): number {
  const { cell, grid } = scene;
  const { x, y } = scene.data.nodes;
  const span = Math.ceil(radius / cell);
  const gx = Math.floor(wx / cell), gy = Math.floor(wy / cell);
  let best = -1, bestD = radius * radius;
  for (let ox = -span; ox <= span; ox++) {
    for (let oy = -span; oy <= span; oy++) {
      const list = grid.get(key(gx + ox, gy + oy));
      if (!list) continue;
      for (const i of list) {
        const dx = x[i] - wx, dy = y[i] - wy;
        const d = dx * dx + dy * dy;
        if (d < bestD) {
          bestD = d;
          best = i;
        }
      }
    }
  }
  return best;
}

/** The chain of uses from the main result down to a declaration, main first. */
export function chainToMain(scene: Scene, node: number): number[] {
  const path = [node];
  const toward = scene.data.nodes.toward;
  let at = node;
  for (let guard = 0; guard < 400 && toward[at] >= 0; guard++) {
    at = toward[at];
    path.push(at);
  }
  return path.reverse();
}

export function kindWord(data: CloudData, i: number): string {
  const c = data.nodes.cls[i];
  return c === GEM ? "Mathlib" : c === ARCHIVE ? data.classes.archive : data.classes.author;
}

export function moduleWords(data: CloudData, i: number): { title: string | null; file: string } {
  const c = data.nodes.cls[i];
  const m = data.nodes.module[i];
  if (c === GEM) return { title: null, file: data.mathlib_modules[m] };
  const mod = data.modules[m];
  return { title: mod.title, file: mod.name.replace(/^JustRHLean\./, "") };
}

export function sourceUrl(data: CloudData, i: number): string | null {
  const c = data.nodes.cls[i];
  const m = data.nodes.module[i];
  const line = String(data.nodes.line[i]);
  if (c === GEM) {
    const path = data.mathlib_modules[m].replaceAll(".", "/") + ".lean";
    return data.urls.mathlib.replace("{path}", path).replace("{line}", line);
  }
  const mod = data.modules[m];
  if (c === AUTHOR) return data.urls.author.replace("{path}", mod.path).replace("{line}", line).replace("{end}", String(data.nodes.end[i] || line));
  if (!mod.source_path) return null;
  const url = data.urls.archive.replace("{path}", mod.source_path);
  return data.nodes.upstream[i] ? url.replace("{line}", String(data.nodes.upstream[i])) : url.replace("#L{line}", "");
}

/** A declaration's words on the map: its plain title, or its Lean name without the namespace. */
export function nodeLabel(data: CloudData, i: number): { text: string; plain: boolean } {
  const r = data.nodes.result[i];
  if (r) return { text: r.label, plain: true };
  const title = data.nodes.title[i];
  if (title) return { text: title, plain: true };
  const name = data.nodes.name[i];
  return { text: name.slice(name.lastIndexOf(".") + 1) || name, plain: false };
}

/** Whether a world point lies on a cloud: on any of its pieces, grown by `pad`. */
export function onShape(shape: Float64Array[], wx: number, wy: number, pad: number): boolean {
  for (const p of shape) if (inHull(p, wx, wy, pad)) return true;
  return false;
}

/** Whether a world point lies inside a convex hull, or within `pad` of its edge. */
export function inHull(p: Float64Array, wx: number, wy: number, pad: number): boolean {
  const m = p.length / 2;
  if (m === 0) return false;
  let pos = 0, neg = 0, best = Infinity;
  for (let a = 0; a < m; a++) {
    const b = (a + 1) % m;
    const ax = p[2 * a], ay = p[2 * a + 1], bx = p[2 * b], by = p[2 * b + 1];
    const ex = bx - ax, ey = by - ay;
    const cr = ex * (wy - ay) - ey * (wx - ax);
    if (cr > 0) pos++;
    else if (cr < 0) neg++;
    const len = ex * ex + ey * ey;
    const u = len ? Math.max(0, Math.min(1, ((wx - ax) * ex + (wy - ay) * ey) / len)) : 0;
    best = Math.min(best, Math.hypot(ax + u * ex - wx, ay + u * ey - wy));
  }
  return (m >= 3 && (pos === 0 || neg === 0)) || best <= pad;
}

/** The regions from the whole proof down to `r`, outermost first. */
export function regionChain(data: CloudData, r: number): number[] {
  const out: number[] = [];
  for (let q = r; q >= 0 && out.length < 64; q = data.regions[q].parent) out.unshift(q);
  return out;
}
