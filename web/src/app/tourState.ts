// Whether the guided tour is running, and whether this browser has been through it. Ported from
// the Frontier Essay Reader (web/src/tourState.ts): the tour starts from the "?" in the bar, from
// the "?" key, and once by itself on a first visit, so its state is held here.

import { useSyncExternalStore } from "react";

const KEY = "proof-reader-tour-1";

const seen = (): boolean => {
  try {
    return localStorage.getItem(KEY) === "1";
  } catch {
    return false;
  }
};

let state = { running: false, done: seen() };
const listeners = new Set<() => void>();
const set = (next: typeof state) => {
  state = next;
  for (const listener of listeners) listener();
};

export const tour = {
  start() {
    if (!state.running) set({ ...state, running: true });
  },
  /** Ended by Done, by Skip or by Escape: in each case the reader has seen what it is. */
  end() {
    try {
      localStorage.setItem(KEY, "1");
    } catch {
      /* storage unavailable: the tour opens again on the next visit */
    }
    set({ running: false, done: true });
  },
  /** Whether this browser has been through it, read once at the start of a visit. */
  seen: () => state.done,
};

export function useTour(): { running: boolean; done: boolean } {
  return useSyncExternalStore(
    (listener) => {
      listeners.add(listener);
      return () => listeners.delete(listener);
    },
    () => state,
  );
}
