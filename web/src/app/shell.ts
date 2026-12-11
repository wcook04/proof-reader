// Editions read in the calm shell: an Auto | Manual switch on the pane, one row of tabs, the
// credit in one line with the rest in an About sheet, a short guided tour, and, where the edition
// has one, a full-page Map of its whole Lean dependency graph beside the Reader. Named by slug,
// as web/src/app/portals.ts names the editions with an author's own figure.

export interface Shell {
  /** The quieter page: Auto | Manual, one level of tabs, one credit line and an About sheet. */
  calm: boolean;
  /** The "?" walkthrough, opened once on the first visit. */
  tour: boolean;
  /** A full-page Map (web/src/cloud) beside the Reader. */
  map: boolean;
}

const SHELLS: Readonly<Record<string, Shell>> = {
  "adriazola-arithmetic-criterion": { calm: true, tour: true, map: true },
};

const PLAIN: Shell = { calm: false, tour: false, map: false };

export const shellOf = (slug: string): Shell => SHELLS[slug] ?? PLAIN;

/** The address of an edition's Map, after the paper's slug. */
export const MAP_RECORD = "@map";
