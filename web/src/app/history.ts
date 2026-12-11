// One history entry holds everything needed to stand exactly where the reader
// stood: the paper's pixel, the pin, the tab, the map's camera and what lies open.
// The browser keeps it, so Back, Forward and reload all read the same record.
// Opening something pushes an entry. Following and pointing only rewrite the
// entry they are in.

import type { MapScene } from "../map/canvas/scene";

export type Copy = "reading" | "pdf";
export type Tab = "step" | "index" | "file";
/** The whole manuscript argument, or the authors' own labelled figure of their Lean. */
export type PaneView = "argument" | "portal";

/** What a click holds on the right page. */
export interface Pin {
  /** The sentence that holds it; a pin ends when this has left the paper's view. */
  passage: string | null;
  /** The declaration opened, when one was opened by name. */
  decl: string | null;
  /** With no sentence to watch: where the paper stood, so that reading on ends the pin. */
  at: number | null;
}

export interface Entry {
  id: string;
  paper: string;
  copy: Copy;
  tab: Tab;
  pin: Pin | null;
  /** The exact subject of a fresh address, until the reader moves on. */
  landing?: { passage?: string; decl?: string };
  /** Lean mode. A click goes to it; chosen on the toggle, the Lean follows the text. */
  lean: boolean;
  /** A view of the whole paper in place of Graph or Lean, where the edition has one. */
  view?: PaneView;
  /** How this entry was opened, so every way back lands where Back lands. */
  opened: { steps: number; fromGraph: boolean } | null;
  /**
   * A card inspected from the graph, the paper left where it stood: how many entries back the
   * reading was before the first such click, and how that place reads.
   */
  inspect?: { steps: number; origin: string };
  /** The toggle chose Lean here, so Back is the way out. */
  wentToLean: boolean;
  /** The paper's exact position and the width it was measured at. */
  top: number | null;
  width: number;
  /** The Lean page's scroll, and the map's camera. */
  leanTop: number;
  scene: MapScene | null;
  /** The map pauses following while the reader moves it. */
  mapPaused: boolean;
  /** References opened in place, which change where everything below them sits. */
  insets: string[];
  /** Where Back goes, in words, and which page the words belong on. */
  back: string | null;
  backSide: "paper" | "right" | null;
  /** The right page, on a screen where it opens on demand. */
  sheet: boolean;
  /** An address that named nothing, which the page says plainly. */
  bad: string | null;
}

export const blankEntry = (paper: string, copy: Copy): Entry => ({
  id: newEntryId(),
  paper,
  copy,
  tab: "step",
  pin: null,
  lean: false,
  opened: null,
  wentToLean: false,
  top: null,
  width: 0,
  leanTop: 0,
  scene: null,
  mapPaused: false,
  insets: [],
  back: null,
  backSide: null,
  sheet: false,
  bad: null,
});

export function newEntryId(): string {
  return `${Date.now().toString(36)}${Math.random().toString(36).slice(2, 7)}`;
}

const storeKey = () => `proof-reader-entry:${window.location.hash}`;

/** A second copy, because a browser may drop history.state on a reload. */
function keep(entry: Entry): void {
  try {
    sessionStorage.setItem(storeKey(), JSON.stringify(entry));
  } catch {
    /* storage unavailable: history.state alone carries the entry */
  }
}

/**
 * The entry the browser holds for this page, if it is one of ours for this paper. With
 * `kept`, an entry written earlier in this tab for this address also counts: on a reload
 * or a return, not on a fresh visit.
 */
export function readEntry(paper: string, kept = false): Entry | null {
  const state = window.history.state as Partial<Entry> | null;
  if (state && typeof state === "object" && state.id && state.paper === paper) return state as Entry;
  if (!kept) return null;
  try {
    const stored = JSON.parse(sessionStorage.getItem(storeKey()) ?? "null") as Entry | null;
    return stored?.paper === paper ? stored : null;
  } catch {
    return null;
  }
}

/** Whether this page load came from Reload, Back or Forward. */
export function returning(): boolean {
  const navigation = performance.getEntriesByType("navigation")[0] as PerformanceNavigationTiming | undefined;
  return navigation?.type === "reload" || navigation?.type === "back_forward";
}

export function replaceEntry(entry: Entry, href?: string): void {
  try {
    window.history.replaceState(entry, "", href);
    keep(entry);
  } catch {
    /* a sandboxed frame, or too many writes: the next write carries the same facts */
  }
}

export function pushEntry(entry: Entry, href: string): void {
  window.history.pushState(entry, "", href);
  keep(entry);
}
