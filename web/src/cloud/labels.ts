// Which names the cloud shows at the current camera, and where. Each candidate is measured with
// the face it is set in, wrapped to its measure, and placed whole in order of importance; one that
// would overlap a placed name or the map's own controls is left out, never cut.
// After the Plectis atlas universe map's label pass (wcook04/plectis-atlas,
// site/assets/universe.js: balancedLines, fitLines, famLabel and the overlap scoring of
// placeCard): a cloud's name is fitted inside its own cloud, trying smaller sizes and more lines
// before giving up, as the atlas fits a family's title inside its disc; a name that cannot fit
// is set beside the cloud with a short leader line to it, so it never runs over other clouds.

export interface LabelSpec {
  id: string;
  kind: "region" | "result" | "node" | "stub";
  /** a: a family; b: a large sub-cloud; c: a small one; q: the focused cloud's own quiet name;
   *  g: a part of a part; x: a cloud around the focus; r: a numbered result; p: a plain title; m: a Lean name;
   *  s: uses that lead out of view */
  tier: "a" | "b" | "c" | "g" | "q" | "x" | "r" | "p" | "m" | "s";
  text: string;
  sub?: string;
  x: number;
  y: number;
  anchor: "centre" | "left";
  /** For a name beside a point: the point's radius, so the name can also sit left, above or below. */
  r?: number;
  priority: number;
  tone?: number;
  region?: number;
  node?: number;
  faint?: boolean;
  dim?: boolean;
  open?: boolean;
  /** The cloud under the pointer or the arrow keys. */
  hot?: boolean;
  /** The colour behind the name, for its halo. */
  halo?: string;
  /** A cloud's name: the cloud's outline on screen (a convex polygon, x, y pairs), grown by
   *  `grow` pixels; the name is fitted inside it, down to `min` of its full size. */
  fit?: { poly: Float64Array; grow: number; min: number; callout: boolean; sub: "keep" | "drop"; avoid?: Float64Array[] };
  /** For a stub: the label sits on this side of (x, y). */
  side?: "left" | "right" | "above" | "below";
}

export interface Placed {
  spec: LabelSpec;
  x: number;
  y: number;
  maxW: number;
  /** The title's size relative to its tier. */
  scale: number;
  /** Whether the second line is shown. */
  sub: boolean;
  /** A callout's leader, from the name to its cloud, in screen pixels. */
  leader?: [number, number, number, number];
  /** The room the name takes, with its margin, in screen pixels. */
  box?: Box;
}

interface Face { weight: string; size: number; family: string; line: number; subSize: number; subLine: number; maxW: number }

const SERIF = '"STIX Two Text", "Iowan Old Style", Georgia, serif';
const SANS = '"Source Sans 3 Variable", "Source Sans 3", -apple-system, "Segoe UI", sans-serif';
const MONO = '"JetBrains Mono", ui-monospace, Menlo, monospace';

// Keep in step with cloud.css (.cl-tier-*): the title is set at size × --s.
export function faces(narrow: boolean): Record<LabelSpec["tier"], Face> {
  const s = narrow ? 0.86 : 1;
  return {
    a: { weight: "500", size: Math.round(26 * s), family: SERIF, line: Math.round(30 * s), subSize: 13, subLine: 17, maxW: narrow ? 220 : 340 },
    b: { weight: "500", size: Math.round(20 * s), family: SERIF, line: Math.round(24 * s), subSize: 12.5, subLine: 16, maxW: narrow ? 200 : 290 },
    c: { weight: "500", size: Math.round(16 * s), family: SERIF, line: Math.round(19 * s), subSize: 12, subLine: 15, maxW: narrow ? 180 : 240 },
    g: { weight: "500", size: 13, family: SANS, line: 16, subSize: 12, subLine: 15, maxW: narrow ? 150 : 200 },
    q: { weight: "italic 400", size: Math.round(16 * s), family: SERIF, line: Math.round(20 * s), subSize: 12, subLine: 15, maxW: narrow ? 220 : 420 },
    x: { weight: "italic 400", size: Math.round(15 * s), family: SERIF, line: Math.round(18 * s), subSize: 12, subLine: 15, maxW: narrow ? 160 : 220 },
    r: { weight: "500", size: 15, family: SERIF, line: 18, subSize: 12.5, subLine: 16, maxW: narrow ? 170 : 230 },
    p: { weight: "400", size: 13, family: SANS, line: 16, subSize: 12, subLine: 15, maxW: narrow ? 150 : 210 },
    m: { weight: "400", size: 12, family: MONO, line: 15, subSize: 11, subLine: 14, maxW: 400 },
    s: { weight: "500", size: 12.5, family: SANS, line: 16, subSize: 12, subLine: 15, maxW: narrow ? 170 : 240 },
  };
}

const font = (f: Face, scale = 1) => `${f.weight} ${+(f.size * scale).toFixed(2)}px ${f.family}`;
const subFont = (f: Face) => `400 ${f.subSize}px ${SANS}`;

let ctx: CanvasRenderingContext2D | null = null;
const widths = new Map<string, number>();

export function resetMeasures(): void {
  widths.clear();
  fits.clear();
}

function width(text: string, f: string): number {
  const k = f + "\u0000" + text;
  let w = widths.get(k);
  if (w === undefined) {
    if (!ctx) ctx = document.createElement("canvas").getContext("2d");
    ctx!.font = f;
    w = ctx!.measureText(text).width;
    // A face still loading measures as its fallback: ask for it, and keep no such width.
    const ready = !document.fonts || document.fonts.check(f, text);
    if (ready) widths.set(k, w);
    else void document.fonts.load(f, text);
  }
  return w;
}

/** Greedy lines within `maxW`; the width of the widest. A word longer than the measure stays whole. */
function lines(text: string, f: string, maxW: number): { n: number; w: number } {
  const words = text.split(/\s+/).filter(Boolean);
  const space = width(" ", f);
  let n = 1, line = 0, widest = 0;
  for (const word of words) {
    const w = width(word, f);
    if (line > 0 && line + space + w > maxW) {
      widest = Math.max(widest, line);
      n++;
      line = w;
    } else line += (line > 0 ? space : 0) + w;
  }
  widest = Math.max(widest, line);
  return { n, w: widest };
}

/** The text in at most `n` lines as even as they can be: the narrowest measure, found by halving,
 *  at which the greedy break gives no more than n lines. */
function balanced(text: string, f: string, n: number, maxW: number): { n: number; w: number } {
  if (n <= 1) return lines(text, f, maxW);
  const words = text.split(/\s+/).filter(Boolean);
  if (words.length < 2) return lines(text, f, maxW);
  let lo = Math.max(...words.map((w) => width(w, f))), hi = Math.min(maxW, width(words.join(" "), f) + 1);
  if (lines(text, f, hi).n > n) return lines(text, f, hi);
  for (let q = 0; q < 9 && hi - lo > 1; q++) {
    const mid = (lo + hi) / 2;
    if (lines(text, f, mid).n <= n) hi = mid;
    else lo = mid;
  }
  return lines(text, f, hi);
}

export interface Box { x0: number; y0: number; x1: number; y1: number }

/** Signed distance from (x, y) to inside a convex polygon: positive inside, by its nearest edge. */
function inside(p: Float64Array, x: number, y: number, sign: number): number {
  const m = p.length / 2;
  let best = Infinity;
  for (let a = 0; a < m; a++) {
    const b = (a + 1) % m;
    const ax = p[2 * a], ay = p[2 * a + 1];
    const ex = p[2 * b] - ax, ey = p[2 * b + 1] - ay;
    const len = Math.hypot(ex, ey);
    if (len < 1e-6) continue;
    const d = (sign * (ex * (y - ay) - ey * (x - ax))) / len;
    if (d < best) best = d;
  }
  return best;
}

function orientation(p: Float64Array): number {
  let s = 0;
  const m = p.length / 2;
  for (let a = 0; a < m; a++) {
    const b = (a + 1) % m;
    s += p[2 * a] * p[2 * b + 1] - p[2 * b] * p[2 * a + 1];
  }
  return s >= 0 ? 1 : -1;
}

/** The point of a convex polygon nearest (x, y). */
function nearestOn(p: Float64Array, x: number, y: number): [number, number] {
  const m = p.length / 2;
  let best: [number, number] = [p[0], p[1]], bd = Infinity;
  for (let a = 0; a < m; a++) {
    const b = (a + 1) % m;
    const ax = p[2 * a], ay = p[2 * a + 1], ex = p[2 * b] - ax, ey = p[2 * b + 1] - ay;
    const len = ex * ex + ey * ey;
    const u = len ? Math.max(0, Math.min(1, ((x - ax) * ex + (y - ay) * ey) / len)) : 0;
    const qx = ax + u * ex, qy = ay + u * ey;
    const d = (qx - x) ** 2 + (qy - y) ** 2;
    if (d < bd) {
      bd = d;
      best = [qx, qy];
    }
  }
  return best;
}

/** Last frame's fit of each cloud's name, kept while the zoom is the same, so a pan tries it first. */
const fits = new Map<string, { k: number; scale: number; sub: boolean; n: number; ox: number; oy: number }>();

/** `marks`: boxes on the map, such as the numbered results' marks, that a cloud's name keeps off. */
export function placeLabels(specs: LabelSpec[], vw: number, vh: number, reserved: Box[], k = 1, marks: Box[] = [], limit = 160): Placed[] {
  const face = faces(vw < 700);
  const order = specs.slice().sort((a, b) => b.priority - a.priority);
  const placed: Placed[] = [];
  const boxes: Box[] = reserved.slice();
  const margin = 6;
  let names = 0;
  const free = (b: Box) => {
    if (b.x0 < margin || b.y0 < margin || b.x1 > vw - margin || b.y1 > vh - margin) return false;
    for (const o of boxes) if (b.x0 < o.x1 && b.x1 > o.x0 && b.y0 < o.y1 && b.y1 > o.y0) return false;
    return true;
  };
  for (const spec of order) {
    if (placed.length >= limit) break;
    // Lean names are the last thing named: few of them, with room around each.
    if (spec.tier === "m" && names >= 56) continue;
    const f = face[spec.tier];
    if (spec.fit) {
      const got = fitInside(spec, f, k, (b) => free(b) && !marks.some((o) => b.x0 < o.x1 && b.x1 > o.x0 && b.y0 < o.y1 && b.y1 > o.y0), vw, vh);
      if (got) {
        boxes.push(got.box);
        placed.push({ ...got.placed, box: got.box });
      }
      continue;
    }
    const maxW = spec.tier === "m" ? 400 : f.maxW;
    const main = spec.tier === "m" ? { n: 1, w: width(spec.text, font(f)) } : lines(spec.text, font(f), maxW);
    if (spec.tier === "p" && main.n > 2) continue; // a long title waits for a closer view
    const sub = spec.sub ? lines(spec.sub, subFont(f), maxW) : { n: 0, w: 0 };
    const w = Math.ceil(Math.max(main.w, sub.w)) + 2;
    const h = main.n * f.line + sub.n * f.subLine;
    const pad = spec.tier === "q" ? 8 : spec.tier === "m" ? 8 : spec.tier === "r" ? 7 : 4;
    // Where the name may go, in order of preference.
    const spots: [number, number][] = [];
    if (spec.kind === "stub") {
      const g = 5;
      if (spec.side === "left") spots.push([spec.x - w - g, spec.y - h / 2], [spec.x - w - g, spec.y - h - 2], [spec.x - w - g, spec.y + 2]);
      else if (spec.side === "above") spots.push([spec.x - w / 2, spec.y - h - g], [spec.x - w - g, spec.y - h - g], [spec.x + g, spec.y - h - g]);
      else if (spec.side === "below") spots.push([spec.x - w / 2, spec.y + g], [spec.x - w - g, spec.y + g], [spec.x + g, spec.y + g]);
      else spots.push([spec.x + g, spec.y - h / 2], [spec.x + g, spec.y - h - 2], [spec.x + g, spec.y + 2]);
    } else if (spec.anchor === "centre") {
      spots.push([spec.x - w / 2, spec.y - h / 2], [spec.x - w / 2, spec.y - h * 1.35], [spec.x - w / 2, spec.y + h * 0.35]);
    } else {
      const r = spec.r ?? 0;
      const px = spec.x - r - 4; // the point itself
      spots.push([spec.x, spec.y - f.line / 2], [px - r - 4 - w, spec.y - f.line / 2],
        [px - w / 2, spec.y - r - 4 - h], [px - w / 2, spec.y + r + 4]);
    }
    let box: Box | null = null, at: [number, number] | null = null;
    for (const [x, y] of spots) {
      const b = { x0: x - pad, y0: y - pad / 2, x1: x + w + pad, y1: y + h + pad / 2 };
      if (x < margin || y < margin || x + w > vw - margin || y + h > vh - margin) continue;
      if (free(b)) {
        box = b;
        at = [x, y];
        break;
      }
    }
    if (!box || !at) continue;
    if (spec.tier === "m") names++;
    boxes.push(box);
    placed.push({ spec, x: at[0], y: at[1], maxW: w + 1, scale: 1, sub: !!spec.sub, box });
  }
  return placed;
}

/** A cloud's name inside its cloud: the largest size, fewest lines and nearest spot to its anchor
 *  at which the whole name lies inside the outline and clear of names already placed; failing
 *  that, beside the cloud with a leader. */
function fitInside(spec: LabelSpec, f: Face, k: number, free: (b: Box) => boolean, vw: number, vh: number): { box: Box; placed: Placed } | null {
  const fit = spec.fit!;
  const poly = fit.poly;
  const sign = poly.length >= 6 ? orientation(poly) : 1;
  const inset = 5 - fit.grow; // the name keeps this far inside the drawn border
  let px0 = Infinity, py0 = Infinity, px1 = -Infinity, py1 = -Infinity;
  for (let q = 0; q < poly.length; q += 2) {
    px0 = Math.min(px0, poly[q]); px1 = Math.max(px1, poly[q]);
    py0 = Math.min(py0, poly[q + 1]); py1 = Math.max(py1, poly[q + 1]);
  }
  const g = fit.grow;
  px0 -= g; py0 -= g; px1 += g; py1 += g;
  // Spots to try, nearest the anchor first: the anchor, the middle of what is on screen, then a grid.
  const vx0 = Math.max(px0, 8), vy0 = Math.max(py0, 8), vx1 = Math.min(px1, vw - 8), vy1 = Math.min(py1, vh - 8);
  if (vx1 - vx0 < 30 || vy1 - vy0 < 14) return null;
  const cx = Math.min(vx1, Math.max(vx0, spec.x)), cy = Math.min(vy1, Math.max(vy0, spec.y));
  const centres: [number, number][] = [[cx, cy], [(vx0 + vx1) / 2, (vy0 + vy1) / 2]];
  const step = Math.max(14, Math.min(vx1 - vx0, vy1 - vy0) / 6);
  const grid: [number, number, number][] = [];
  for (let x = vx0 + step / 2; x < vx1; x += step) for (let y = vy0 + step / 2; y < vy1; y += step) {
    if (poly.length >= 6 && inside(poly, x, y, sign) < inset) continue;
    grid.push([x, y, (x - cx) ** 2 + (y - cy) ** 2]);
  }
  grid.sort((a, b) => a[2] - b[2]);
  for (const [x, y] of grid.slice(0, 28)) centres.push([x, y]);
  const pad = spec.tier === "a" ? 6 : 4;
  const ok = (x: number, y: number, w: number, h: number) => {
    if (poly.length < 6) return null;
    const b = { x0: x - pad, y0: y - 2, x1: x + w + pad, y1: y + h + 2 };
    if (!free(b)) return null;
    for (const [qx, qy] of [[x, y], [x + w, y], [x, y + h], [x + w, y + h]]) if (inside(poly, qx, qy, sign) < inset) return null;
    return b;
  };
  const subW = (w: number) => (spec.sub ? lines(spec.sub, subFont(f), Math.max(w, f.maxW * 0.8)) : { n: 0, w: 0 });
  const attempt = (scale: number, withSub: boolean, n: number, at?: [number, number]): { box: Box; placed: Placed } | null => {
    const ft = font(f, scale);
    const main = balanced(spec.text, ft, n, f.maxW * scale * 1.1);
    if (main.n !== n) return null;
    const sub = withSub ? subW(main.w) : { n: 0, w: 0 };
    if (withSub && sub.n > 2) return null;
    const w = Math.ceil(Math.max(main.w, sub.w)) + 2;
    const h = main.n * f.line * scale + sub.n * f.subLine;
    if (w > px1 - px0 || h > py1 - py0) return null;
    for (const [x0, y0] of at ? [at] : centres) {
      const x = x0 - w / 2, y = y0 - h / 2;
      const b = ok(x, y, w, h);
      if (b) {
        fits.set(spec.id, { k, scale, sub: withSub, n, ox: x0 - spec.x, oy: y0 - spec.y });
        return { box: b, placed: { spec, x, y, maxW: w + 1, scale, sub: withSub } };
      }
    }
    return null;
  };
  // Last frame's fit first, while the zoom has not changed.
  const last = fits.get(spec.id);
  if (last && Math.abs(last.k / k - 1) < 1e-6) {
    const got = attempt(last.scale, last.sub, last.n, [spec.x + last.ox, spec.y + last.oy]);
    if (got) return got;
  }
  const sizes: number[] = [];
  for (let s = 1; s >= fit.min - 1e-6; s -= 0.08) sizes.push(s);
  // A name a little smaller on one or two lines reads better than a large one stacked in three;
  // the second line goes before the size drops far.
  const subs = spec.sub && fit.sub === "keep" ? [true, false] : [false];
  for (const withSub of subs) {
    for (const s of sizes) {
      if (s < 0.76) break;
      if (withSub && s < 0.84) break;
      for (let n = 1; n <= 2; n++) {
        const got = attempt(s, withSub, n);
        if (got) return got;
      }
    }
  }
  for (const s of sizes) {
    for (let n = 1; n <= 3; n++) {
      const got = attempt(s, false, n);
      if (got) return got;
    }
  }
  if (!fit.callout || poly.length < 2) return null;
  // Beside the cloud, joined to it by a leader: above, below, right, left.
  const scale = Math.max(fit.min, 0.86);
  const ft = font(f, scale);
  const main = lines(spec.text, ft, f.maxW * 0.9);
  const w = Math.ceil(main.w) + 2, h = main.n * f.line * scale;
  const mx = (px0 + px1) / 2, my = (py0 + py1) / 2, gap = 14;
  const spots: [number, number][] = [
    [mx - w / 2, py0 - gap - h], [mx - w / 2, py1 + gap], [px1 + gap, my - h / 2], [px0 - gap - w, my - h / 2],
    [px1 + gap * 0.5, py0 - gap * 0.5 - h], [px0 - gap * 0.5 - w, py0 - gap * 0.5 - h], [px1 + gap * 0.5, py1 + gap * 0.5], [px0 - gap * 0.5 - w, py1 + gap * 0.5],
  ];
  // A spot over another cloud of the same level is taken only when no clear one is left.
  const over = (b: Box) => (fit.avoid ?? []).some((q) => {
    if (q.length < 6) return false;
    const sq = orientation(q);
    return [[b.x0, b.y0], [b.x1, b.y0], [b.x0, b.y1], [b.x1, b.y1], [(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2]].some(([qx, qy]) => inside(q, qx, qy, sq) > -6);
  });
  const ranked = spots.map(([x, y]) => ({ x, y, b: { x0: x - 4, y0: y - 2, x1: x + w + 4, y1: y + h + 2 } })).filter((s) => free(s.b));
  ranked.sort((p, q) => +over(p.b) - +over(q.b));
  for (const { x, y } of ranked) {
    const b = { x0: x - 4, y0: y - 2, x1: x + w + 4, y1: y + h + 2 };
    // From the near edge of the name to the nearest point of the cloud's border.
    const ex = Math.max(x, Math.min(x + w, mx)), ey = y + h < py0 ? y + h + 1 : y > py1 ? y - 1 : y + h / 2;
    const sx = x + w < px0 ? x + w + 2 : x > px1 ? x - 2 : ex;
    const [qx, qy] = nearestOn(poly, sx, ey);
    const dx = sx - qx, dy = ey - qy, len = Math.hypot(dx, dy) || 1;
    // A leader longer than this no longer reads as belonging to its cloud.
    if (len > g + 70) continue;
    const bx = qx + (dx / len) * Math.max(0, g - 1), by = qy + (dy / len) * Math.max(0, g - 1);
    return { box: b, placed: { spec, x, y, maxW: w + 1, scale, sub: false, leader: [sx, ey, bx, by] } };
  }
  return null;
}
