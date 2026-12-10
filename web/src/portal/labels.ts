// Label placement at the current zoom. The builder ranks every label and gives it a level;
// here each visible label takes the first free spot around its mark, highest rank first,
// so no two labels overlap and no label sits on another label's mark. Numbered results, the
// open premise and the lit declaration move outward on a leader when no nearby spot is free;
// a label that finds no spot inside the canvas is hidden, never cut.

import type { PortalLabel } from "./data";

export interface Placed {
  index: number;
  x: number; // screen, top-left
  y: number;
  w: number;
  h: number;
  ax: number; // anchor on screen
  ay: number;
  leader: boolean;
}

export interface Measure {
  (label: PortalLabel, index: number): { w: number; h: number };
}

/** Zoom (relative to the fitted scale) from which each level is shown. */
export const LEVEL_ZOOM = [0, 1.7, 3.2, 7];

const PAD = 3;

function overlaps(a: { x: number; y: number; w: number; h: number }, b: { x: number; y: number; w: number; h: number }) {
  return a.x < b.x + b.w + PAD && b.x < a.x + a.w + PAD && a.y < b.y + b.h + PAD && b.y < a.y + a.h + PAD;
}

export function placeLabels(
  labels: PortalLabel[],
  screen: (node: number) => [number, number],
  measure: Measure,
  relZoom: number,
  width: number,
  height: number,
  markRadius: (node: number) => number,
  reserved: { x: number; y: number; w: number; h: number }[],
  first: number | null = null,
): Placed[] {
  const placed: Placed[] = [];
  const boxes: { x: number; y: number; w: number; h: number }[] = [];
  const cellSize = 64;
  const grid = new Map<string, number[]>();
  const keyRange = (b: { x: number; y: number; w: number; h: number }) => {
    const out: string[] = [];
    for (let i = Math.floor(b.x / cellSize); i <= Math.floor((b.x + b.w) / cellSize); i++)
      for (let j = Math.floor(b.y / cellSize); j <= Math.floor((b.y + b.h) / cellSize); j++) out.push(`${i},${j}`);
    return out;
  };
  const free = (b: { x: number; y: number; w: number; h: number }) => {
    if (b.x < 4 || b.y < 4 || b.x + b.w > width - 4 || b.y + b.h > height - 4) return false;
    for (const key of keyRange(b)) {
      for (const i of grid.get(key) ?? []) if (overlaps(b, boxes[i])) return false;
    }
    return true;
  };
  const take = (b: { x: number; y: number; w: number; h: number }) => {
    boxes.push(b);
    for (const key of keyRange(b)) {
      const list = grid.get(key);
      if (list) list.push(boxes.length - 1);
      else grid.set(key, [boxes.length - 1]);
    }
  };
  // Reserved boxes (the controls) go into the grid first.
  boxes.length = 0;
  for (const r of reserved) take(r);
  // Marks of the always-shown labels are kept clear of other text.
  for (const l of labels) {
    if (l.level !== 0) continue;
    const [ax, ay] = screen(l.node);
    const r = Math.max(4, markRadius(l.node));
    take({ x: ax - r, y: ay - r, w: 2 * r, h: 2 * r });
  }
  const order = first === null ? labels.map((_, i) => i) : [first, ...labels.map((_, i) => i).filter((i) => i !== first)];
  for (const index of order) {
    const l = labels[index];
    const lit = index === first;
    if (!lit && relZoom < LEVEL_ZOOM[l.level]) continue;
    const [ax, ay] = screen(l.node);
    if (ax < -40 || ay < -40 || ax > width + 40 || ay > height + 40) continue;
    const { w, h } = measure(l, index);
    const r = markRadius(l.node) + 4;
    const near: [number, number][] = [
      [ax + r, ay - h / 2],
      [ax - r - w, ay - h / 2],
      [ax - w / 2, ay - r - h],
      [ax - w / 2, ay + r],
      [ax + r * 0.7, ay - r * 0.7 - h],
      [ax - r * 0.7 - w, ay - r * 0.7 - h],
      [ax + r * 0.7, ay + r * 0.7],
      [ax - r * 0.7 - w, ay + r * 0.7],
    ];
    let spot: { x: number; y: number; w: number; h: number } | null = null;
    let leader = false;
    for (const [x, y] of near) {
      const b = { x, y, w, h };
      if (free(b)) {
        spot = b;
        break;
      }
    }
    if (!spot && (l.level === 0 || lit)) {
      // Move outward around the mark on a leader line.
      outer: for (let ring = 1; ring <= 9; ring++) {
        const dist = r + ring * 18;
        for (let s = 0; s < 16; s++) {
          const a = (s / 16) * Math.PI * 2 + ring * 0.37;
          const cx = ax + Math.cos(a) * dist;
          const cy = ay + Math.sin(a) * dist;
          const b = { x: Math.cos(a) >= 0 ? cx : cx - w, y: cy - h / 2, w, h };
          if (free(b)) {
            spot = b;
            leader = true;
            break outer;
          }
        }
      }
    }
    if (!spot) continue;
    take(spot);
    placed.push({ index, x: spot.x, y: spot.y, w, h, ax, ay, leader });
  }
  return placed;
}
