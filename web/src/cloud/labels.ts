// Which names the cloud shows at the current camera, and where. Each candidate is measured with
// the face it is set in, wrapped to its measure, and placed whole in order of importance; one that
// would overlap a placed name or the map's own controls is left out, never cut.
// After the Plectis atlas universe map's label pass (wcook04/plectis-atlas,
// site/assets/universe.js: balancedLines, fitLines and the overlap scoring of placeCard).

export interface LabelSpec {
  id: string;
  kind: "region" | "result" | "node";
  /** a: a family; b: a large sub-cloud; c: a small one; q: the focused cloud's own quiet name;
   *  r: a numbered result; p: a plain title; m: a Lean name */
  tier: "a" | "b" | "c" | "q" | "r" | "p" | "m";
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
}

export interface Placed {
  spec: LabelSpec;
  x: number;
  y: number;
  maxW: number;
}

interface Face { font: string; line: number; subFont: string; subLine: number; maxW: number }

const SERIF = '"STIX Two Text", "Iowan Old Style", Georgia, serif';
const SANS = '"Source Sans 3 Variable", "Source Sans 3", -apple-system, "Segoe UI", sans-serif';
const MONO = '"JetBrains Mono", ui-monospace, Menlo, monospace';

// Keep in step with cloud.css (.cl-tier-*).
export function faces(narrow: boolean): Record<LabelSpec["tier"], Face> {
  const s = narrow ? 0.86 : 1;
  return {
    a: { font: `500 ${Math.round(25 * s)}px ${SERIF}`, line: Math.round(29 * s), subFont: `400 13px ${SANS}`, subLine: 17, maxW: narrow ? 220 : 320 },
    b: { font: `500 ${Math.round(19 * s)}px ${SERIF}`, line: Math.round(23 * s), subFont: `400 12.5px ${SANS}`, subLine: 16, maxW: narrow ? 200 : 270 },
    c: { font: `600 ${Math.round(14 * s)}px ${SANS}`, line: Math.round(18 * s), subFont: `400 12px ${SANS}`, subLine: 15, maxW: narrow ? 180 : 230 },
    q: { font: `italic 400 ${Math.round(16 * s)}px ${SERIF}`, line: Math.round(20 * s), subFont: `400 12px ${SANS}`, subLine: 15, maxW: narrow ? 220 : 420 },
    r: { font: `500 15px ${SERIF}`, line: 18, subFont: `400 12.5px ${SANS}`, subLine: 16, maxW: narrow ? 170 : 230 },
    p: { font: `400 13px ${SANS}`, line: 16, subFont: `400 12px ${SANS}`, subLine: 15, maxW: narrow ? 150 : 210 },
    m: { font: `400 11.5px ${MONO}`, line: 15, subFont: `400 11px ${MONO}`, subLine: 14, maxW: 400 },
  };
}

let ctx: CanvasRenderingContext2D | null = null;
const widths = new Map<string, number>();

export function resetMeasures(): void {
  widths.clear();
}

function width(text: string, font: string): number {
  const k = font + "\u0000" + text;
  let w = widths.get(k);
  if (w === undefined) {
    if (!ctx) ctx = document.createElement("canvas").getContext("2d");
    ctx!.font = font;
    w = ctx!.measureText(text).width;
    // A face still loading measures as its fallback: ask for it, and keep no such width.
    const ready = !document.fonts || document.fonts.check(font, text);
    if (ready) widths.set(k, w);
    else void document.fonts.load(font, text);
  }
  return w;
}

/** Greedy lines within `maxW`; the width of the widest. A word longer than the measure stays whole. */
function lines(text: string, font: string, maxW: number): { n: number; w: number } {
  const words = text.split(/\s+/).filter(Boolean);
  const space = width(" ", font);
  let n = 1, line = 0, widest = 0;
  for (const word of words) {
    const w = width(word, font);
    if (line > 0 && line + space + w > maxW) {
      widest = Math.max(widest, line);
      n++;
      line = w;
    } else line += (line > 0 ? space : 0) + w;
  }
  widest = Math.max(widest, line);
  return { n, w: widest };
}

interface Box { x0: number; y0: number; x1: number; y1: number }

export function placeLabels(specs: LabelSpec[], vw: number, vh: number, reserved: Box[], limit = 150): Placed[] {
  const face = faces(vw < 700);
  const order = specs.slice().sort((a, b) => b.priority - a.priority);
  const placed: Placed[] = [];
  const boxes: Box[] = reserved.slice();
  const margin = 6;
  let names = 0;
  for (const spec of order) {
    if (placed.length >= limit) break;
    // Lean names are the last thing named: few of them, with room around each.
    if (spec.tier === "m" && names >= 48) continue;
    const f = face[spec.tier];
    const maxW = spec.tier === "m" ? 400 : f.maxW;
    const main = spec.tier === "m" ? { n: 1, w: width(spec.text, f.font) } : lines(spec.text, f.font, maxW);
    if (spec.tier === "p" && main.n > 2) continue; // a long title waits for a closer view
    const sub = spec.sub ? lines(spec.sub, f.subFont, maxW) : { n: 0, w: 0 };
    const w = Math.ceil(Math.max(main.w, sub.w)) + 2;
    const h = main.n * f.line + sub.n * f.subLine;
    const pad = spec.tier === "a" || spec.tier === "b" || spec.tier === "q" ? 8 : spec.tier === "m" ? 10 : spec.tier === "r" ? 7 : 4;
    // Where the name may go, in order of preference.
    const spots: [number, number][] = [];
    if (spec.anchor === "centre") {
      // A cloud's name: on its anchor, then a little above, below or to either side, so a name
      // that a numbered result's label sits on still finds room on its own cloud.
      spots.push([spec.x - w / 2, spec.y - h / 2], [spec.x - w / 2, spec.y - h * 1.35], [spec.x - w / 2, spec.y + h * 0.35],
        [spec.x - w / 2, spec.y - h * 2.1], [spec.x - w / 2, spec.y + h * 1.1], [spec.x - w * 0.95, spec.y - h / 2], [spec.x - w * 0.05, spec.y - h / 2]);
    } else {
      const r = spec.r ?? 0;
      const px = spec.x - r - 4; // the point itself
      spots.push([spec.x, spec.y - f.line / 2], [px - r - 4 - w, spec.y - f.line / 2],
        [px - w / 2, spec.y - r - 4 - h], [px - w / 2, spec.y + r + 4]);
    }
    let box: Box | null = null, at: [number, number] | null = null;
    for (const [x, y] of spots) {
      if (x < margin || y < margin || x + w > vw - margin || y + h > vh - margin) continue;
      const b = { x0: x - pad, y0: y - pad / 2, x1: x + w + pad, y1: y + h + pad / 2 };
      let clash = false;
      for (const o of boxes) {
        if (b.x0 < o.x1 && b.x1 > o.x0 && b.y0 < o.y1 && b.y1 > o.y0) {
          clash = true;
          break;
        }
      }
      if (!clash) {
        box = b;
        at = [x, y];
        break;
      }
    }
    if (!box || !at) continue;
    const [x, y] = at;
    if (spec.tier === "m") names++;
    boxes.push(box);
    placed.push({ spec, x, y, maxW: w + 1 });
  }
  return placed;
}
