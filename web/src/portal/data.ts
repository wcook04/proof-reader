// The built portal.json (tools/portal_graph.py) and what the drawing derives from it once.
// Uses between declarations are drawn along the dominator tree between their ends
// (hierarchical edge bundling, Holten 2006): the path climbs from the user to the two
// ends' nearest common ancestor and descends to the declaration it uses.

export const AUTHOR = 0;
export const ARCHIVE = 1;
export const GEM = 2;
export const ROOT = 3;

export interface PortalRow {
  name: string;
  kind?: string;
  module?: number;
  mathlib_module?: number;
  line?: number;
  end_line?: number;
  upstream_line?: number;
  title?: string;
  result?: string;
  result_title?: string;
  passages?: string[];
  in_edition?: boolean;
}

export interface PortalLabel {
  node: number;
  text: string;
  sub: string | null;
  level: number;
  priority: number;
  kind: "result" | "branch" | "module" | "decl" | "name" | "gem";
}

export interface PortalData {
  schema: number;
  slug: string;
  provenance: {
    kind: string;
    text: string;
    lean_revision: string;
    upstream: { repository: string; revision: string; modules: number };
    mathlib: { repository: string; revision: string };
    counts: Record<string, number>;
  };
  counts: Record<string, number>;
  /** What the root is, what was counted and how, in the builder's words. */
  caption: string;
  root: number;
  portal: number | null;
  urls: { author: string; archive: string; mathlib: string };
  classes: { author: string; archive: string; archive_short?: string };
  modules: { name: string; path: string; class: "author" | "archive"; title: string | null; source_path?: string }[];
  mathlib_modules: string[];
  nodes: {
    cls: number[];
    parent: number[];
    depth: number[];
    size: number[];
    cites: number[];
    x: number[];
    y: number[];
    rows: PortalRow[];
  };
  uses: number[];
  labels: PortalLabel[];
}

export interface Bounds {
  x0: number;
  y0: number;
  x1: number;
  y1: number;
}

export interface Scene {
  data: PortalData;
  n: number;
  bounds: Bounds;
  /** Bundled uses, one Path2D per class of the declaration used. */
  bundles: Path2D[];
  /** Tree branches by class and width bucket: [cls][bucket]. */
  branches: Path2D[][];
  branchWidth: number[];
  /** For each node, the uses touching it, as indices into data.uses / 2. */
  touching: number[][];
  /** Polyline control points of each use, flattened x,y. */
  usePoints: Float32Array[];
  byName: Map<string, number>;
  /** The label index naming each node, if any. */
  labelOf: Map<number, number>;
  grid: Map<string, number[]>;
  cell: number;
  gemRadius: Float32Array;
}

const BETA = 0.82; // bundling strength

export function buildScene(data: PortalData): Scene {
  const { x, y, parent, depth, cls, size, cites } = data.nodes;
  const n = x.length;
  let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  for (let i = 0; i < n; i++) {
    x0 = Math.min(x0, x[i]);
    x1 = Math.max(x1, x[i]);
    y0 = Math.min(y0, y[i]);
    y1 = Math.max(y1, y[i]);
  }
  const bundles = [new Path2D(), new Path2D(), new Path2D(), new Path2D()];
  const touching: number[][] = Array.from({ length: n }, () => []);
  const usePoints: Float32Array[] = [];
  const up: number[] = [];
  const down: number[] = [];
  for (let u = 0; u < data.uses.length / 2; u++) {
    const s = data.uses[2 * u];
    const t = data.uses[2 * u + 1];
    touching[s].push(u);
    touching[t].push(u);
    up.length = 0;
    down.length = 0;
    let a = s;
    let b = t;
    while (depth[a] > depth[b]) { up.push(a); a = parent[a]; }
    while (depth[b] > depth[a]) { down.push(b); b = parent[b]; }
    while (a !== b) { up.push(a); down.push(b); a = parent[a]; b = parent[b]; }
    const path = up.slice();
    // Holten leaves out the common ancestor when the path is longer than three points.
    if (up.length + down.length < 3) path.push(a);
    for (let i = down.length - 1; i >= 0; i--) path.push(down[i]);
    const m = path.length;
    const pts = new Float32Array(m * 2);
    const sx = x[path[0]], sy = y[path[0]], ex = x[path[m - 1]], ey = y[path[m - 1]];
    for (let i = 0; i < m; i++) {
      const f = m === 1 ? 0 : i / (m - 1);
      pts[2 * i] = BETA * x[path[i]] + (1 - BETA) * (sx + f * (ex - sx));
      pts[2 * i + 1] = BETA * y[path[i]] + (1 - BETA) * (sy + f * (ey - sy));
    }
    usePoints.push(pts);
    traceSpline(bundles[cls[t]], pts);
  }
  const branchWidth = [0.35, 0.7, 1.2, 2.0, 3.2];
  const branches = [0, 1, 2, 3].map(() => branchWidth.map(() => new Path2D()));
  for (let i = 0; i < n; i++) {
    const p = parent[i];
    if (p < 0) continue;
    const s = size[i];
    const bucket = s >= 300 ? 4 : s >= 60 ? 3 : s >= 12 ? 2 : s >= 3 ? 1 : 0;
    const path = branches[cls[i]][bucket];
    // A soft curve: leave the parent along the grandparent's heading.
    const g = parent[p];
    path.moveTo(x[p], y[p]);
    if (g >= 0) {
      const hx = x[p] - x[g], hy = y[p] - y[g];
      const len = Math.hypot(hx, hy) || 1;
      const d = Math.hypot(x[i] - x[p], y[i] - y[p]) * 0.35;
      path.quadraticCurveTo(x[p] + (hx / len) * d, y[p] + (hy / len) * d, x[i], y[i]);
    } else {
      path.lineTo(x[i], y[i]);
    }
  }
  const byName = new Map<string, number>();
  data.nodes.rows.forEach((row, i) => byName.set(row.name, i));
  const labelOf = new Map<number, number>();
  data.labels.forEach((l, i) => { if (!labelOf.has(l.node)) labelOf.set(l.node, i); });
  const cell = 12;
  const grid = new Map<string, number[]>();
  for (let i = 0; i < n; i++) {
    const key = `${Math.floor(x[i] / cell)},${Math.floor(y[i] / cell)}`;
    const list = grid.get(key);
    if (list) list.push(i);
    else grid.set(key, [i]);
  }
  const gemRadius = new Float32Array(n);
  for (let i = 0; i < n; i++) gemRadius[i] = cls[i] === GEM ? 1.1 + 0.55 * Math.sqrt(cites[i]) : 0;
  return { data, n, bounds: { x0, y0, x1, y1 }, bundles, branches, branchWidth, touching, usePoints, byName, labelOf, grid, cell, gemRadius };
}

/** A quadratic B-spline through midpoints: smooth, and it stays inside the control polygon. */
export function traceSpline(path: Path2D | CanvasRenderingContext2D, pts: Float32Array): void {
  const m = pts.length / 2;
  path.moveTo(pts[0], pts[1]);
  if (m === 2) {
    path.lineTo(pts[2], pts[3]);
    return;
  }
  for (let i = 1; i < m - 1; i++) {
    const mx = (pts[2 * i] + pts[2 * i + 2]) / 2;
    const my = (pts[2 * i + 1] + pts[2 * i + 3]) / 2;
    if (i === m - 2) path.quadraticCurveTo(pts[2 * i], pts[2 * i + 1], pts[2 * i + 2], pts[2 * i + 3]);
    else path.quadraticCurveTo(pts[2 * i], pts[2 * i + 1], mx, my);
  }
}

/** The node nearest a world point within `radius`, gems by their drawn size. */
export function hit(scene: Scene, wx: number, wy: number, radius: number): number | null {
  const { x, y } = scene.data.nodes;
  const c = scene.cell;
  const reach = Math.ceil((radius + 8) / c);
  const gx = Math.floor(wx / c), gy = Math.floor(wy / c);
  let best: number | null = null;
  let bestD = Infinity;
  for (let i = -reach; i <= reach; i++) {
    for (let j = -reach; j <= reach; j++) {
      const list = scene.grid.get(`${gx + i},${gy + j}`);
      if (!list) continue;
      for (const k of list) {
        const d = Math.hypot(x[k] - wx, y[k] - wy) - scene.gemRadius[k];
        if (d < radius && d < bestD) {
          bestD = d;
          best = k;
        }
      }
    }
  }
  return best;
}

export function kindWord(data: PortalData, k: number): string {
  const c = data.nodes.cls[k];
  if (c === GEM) return "Mathlib theorem or lemma";
  if (c === ARCHIVE) return data.classes.archive;
  if (c === AUTHOR) return data.classes.author;
  return "The paper's numbered results";
}

export function sourceUrl(data: PortalData, k: number): string | null {
  const row = data.nodes.rows[k];
  const c = data.nodes.cls[k];
  if (c === GEM && row.mathlib_module !== undefined) {
    const path = data.mathlib_modules[row.mathlib_module].replaceAll(".", "/") + ".lean";
    return data.urls.mathlib.replace("{path}", path).replace("{line}", String(row.line));
  }
  if (row.module === undefined) return null;
  const module = data.modules[row.module];
  if (c === AUTHOR) {
    return data.urls.author
      .replace("{path}", module.path)
      .replace("{line}", String(row.line))
      .replace("{end}", String(row.end_line ?? row.line));
  }
  if (c === ARCHIVE) {
    if (!module.source_path) return null;
    const url = data.urls.archive.replace("{path}", module.source_path);
    return row.upstream_line ? url.replace("{line}", String(row.upstream_line)) : url.replace("#L{line}", "");
  }
  return null;
}
