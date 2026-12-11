// Proof Reader: copied unchanged from Lean Exposition, site/src/map/canvas/overviewFill.ts at f0c349a9.
// The overview's tiles sized to the canvas they open in. A whole-paper map is drawn so that, at the
// scale it opens at, every tile shows its complete title at one shared size. The drawing's gaps and
// line lanes are world-sized while words are screen-sized (tree.css divides font sizes and strokes by
// the camera's scale), so the map opens at the smallest scale that keeps its gaps readable, and the
// tiles take everything else: the widest rank's tiles share the canvas's width, a rank of fewer tiles
// may widen them (the caller tries smaller stretches until the aligned drawing fits), every rank is
// only as tall as its own titles need, and what height is left opens the gaps between ranks. A word wider
// than its tile can only be cut; the size chosen cuts as few titles as possible. Only when even the
// smallest size cannot be read does the map fall back to colour chips (CHIP_W, CHIP_H in
// representation.ts).

import { DENSE_TITLE_SIZES, KICKER_LINE, KICKER_MIN_TITLE, wrapLines, type MeasuredTitle, type TileBox } from "./representation";

/** Screen widths a fitted overview's tiles stay between. */
export const FILL_W_MIN = 64;
export const FILL_W_MAX = 260;
/** The gaps a fitted overview keeps on screen: between tiles in a row, and on average between rows. */
const GAP_X = 4;
const GAP_Y = 10;
/** A row gap grows to at most this much (screen pixels); past that the drawing is centred instead. */
const GAP_MAX = 56;
/** The main result's plate on screen: its title and the "Main result" line. */
const PLATE_H = 64;

/** One rank of the trial layout: how many tiles it has, and their titles. */
export interface OverviewRank {
  tiles: number;
  titles: readonly MeasuredTitle[];
  /** Whether any tile in the rank shows a printed name above its title. */
  kicker: boolean;
}

/** How a dense layout's span responds to its tile size, from two trial layouts. */
export interface OverviewSpan {
  /** Trial tile size, in world pixels, and the plate's trial height. */
  w0: number;
  h0: number;
  rootH0: number;
  /** The drawing's width and height at the trial size, padding included. */
  W0: number;
  H0: number;
  /** World pixels of drawing width per pixel of tile width (about the widest row's tile count). */
  slopeW: number;
  /** The world gap between neighbouring tiles in a row. */
  sepX: number;
  /** The ranks under the main result, top to bottom. */
  ranks: readonly OverviewRank[];
}

export interface OverviewPlan {
  /** Each rank's tile size in world pixels, top to bottom under the plate, and the extra gap between ranks. */
  widths: number[];
  heights: number[];
  gap: number;
  /** The main result's plate, in world pixels. */
  rootW: number;
  rootH: number;
  /** The scale the fitted drawing opens at. */
  k: number;
  /** The shared title size on screen, and whether tiles show their result's printed name. */
  size: number;
  kickers: boolean;
}

/**
 * The size every title of one map takes: the largest in the table at which each title fits whole in
 * `width` and `room` (screen pixels). Null when no size fits them all.
 */
export function sharedTitleSize(titles: readonly MeasuredTitle[], width: number, room: number, table = DENSE_TITLE_SIZES.card): number | null {
  for (const size of table.sizes) {
    const max = Math.max(1, Math.floor((room + 0.5) / (size * table.lineH)));
    if (titles.every((t) => wrapLines(t, size, width) <= max)) return size;
  }
  return null;
}

/** The screen height a tile needs to show every title whole at `size`, or Infinity when a word is wider than the line. */
export function tileHeightFor(titles: readonly MeasuredTitle[], size: number, width: number, box: TileBox, reserve: number, lineH = DENSE_TITLE_SIZES.card.lineH): number {
  let lines = 1;
  for (const t of titles) lines = Math.max(lines, wrapLines(t, size, width));
  return 2 * box.border + box.padTop + box.padBottom + reserve + lines * size * lineH;
}

/**
 * Tile sizes, row gap, opening scale and title size for an overview opened in a canvas `vp` wide and
 * tall. `rail` is the coloured bar a toned tile's words start after. `widthScale` narrows every rank's
 * tiles, for a second pass when the laid-out drawing came out wider than planned.
 */
export function planOverview(span: OverviewSpan, vp: { width: number; height: number }, box: TileBox, rail: number, widthScale = 1, stretch = 1): OverviewPlan {
  const { w0, h0, rootH0, W0, H0, slopeW, sepX, ranks } = span;
  const table = DENSE_TITLE_SIZES.card;
  const n = ranks.length;
  const slope = Math.max(1, slopeW);
  // What of the drawing is not tiles, in world pixels: lanes, gaps and padding.
  const lanesW = Math.max(0, W0 - slope * w0);
  const lanesH = Math.max(0, H0 - n * h0 - rootH0);
  const rowGap = n > 0 ? lanesH / n : lanesH;
  const k = Math.min(1, Math.max(0.25, GAP_X / Math.max(1, sepX), n > 0 ? GAP_Y / Math.max(1, rowGap) : 0));
  // On screen: the widest rank's tiles share the width its gaps leave; a rank of fewer tiles widens
  // them by up to `stretch`, never past what the canvas holds for that rank.
  const unit = Math.max(FILL_W_MIN, Math.min(FILL_W_MAX, ((vp.width - k * lanesW) / slope) * widthScale));
  const most = Math.max(1, ...ranks.map((r) => r.tiles));
  const widths = ranks.map((r) => {
    const room = (vp.width - k * lanesW * (r.tiles / most)) / Math.max(1, r.tiles);
    return Math.max(unit, Math.min(FILL_W_MAX, room * 0.9, unit * Math.min(stretch, most / Math.max(1, r.tiles))));
  });
  const lines = widths.map((w) => w - 2 * box.border - 2 * box.padX - rail);
  const fixed = k * lanesH + PLATE_H;
  const pads = 2 * box.border + box.padTop + box.padBottom;
  /** Each rank's height at `size`, and how many titles would still be cut (a word wider than the line). */
  const heightsAt = (size: number, kick: boolean) => {
    let cut = 0;
    const hs = ranks.map((r, i) => {
      let most = 1;
      for (const t of r.titles) {
        const n = wrapLines(t, size, lines[i]);
        if (Number.isFinite(n)) most = Math.max(most, n);
        else cut++;
      }
      return pads + (kick && r.kicker ? KICKER_LINE : 0) + most * size * table.lineH;
    });
    return { hs, cut };
  };
  const total = (hs: number[]) => fixed + hs.reduce((a, b) => a + b, 0);
  // The largest size whose titles all fit; failing that, the size that cuts the fewest, and the largest of those.
  const best = (kick: boolean) => {
    let pick: { size: number; hs: number[]; cut: number } | null = null;
    for (const size of table.sizes) {
      const { hs, cut } = heightsAt(size, kick);
      if (total(hs) > vp.height) continue;
      if (!pick || cut < pick.cut) pick = { size, hs, cut };
      if (cut === 0) break;
    }
    return pick;
  };
  // Printed names stay while the titles beside them keep a reading size and lose nothing to them.
  let kick = ranks.some((r) => r.kicker);
  let pick = kick ? best(true) : null;
  const plain = best(false);
  if (!pick || pick.size < KICKER_MIN_TITLE || (plain && plain.cut < pick.cut)) {
    pick = plain;
    kick = false;
  }
  const smallest = table.sizes[table.sizes.length - 1];
  if (!pick) {
    // Not even one line each fits: share the height there is, and let the titles be cut.
    kick = false;
    const each = Math.max(pads + smallest * table.lineH, (vp.height - fixed) / Math.max(1, ranks.length));
    pick = { size: smallest, hs: ranks.map(() => each), cut: 0 };
  }
  const heights = pick.hs.map((h) => Math.ceil(h));
  const spare = vp.height - total(heights);
  const gap = n > 0 ? Math.max(0, Math.min(spare / n, GAP_MAX)) * 0.9 : 0;
  return {
    widths: widths.map((w) => w / k),
    heights: heights.map((h) => h / k),
    gap: gap / k,
    rootW: Math.max(240, Math.min(420, 2.4 * unit)) / k,
    rootH: PLATE_H / k,
    k,
    size: pick.size,
    kickers: kick,
  };
}
