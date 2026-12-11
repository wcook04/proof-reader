// The right page has two modes, as Lean Exposition's has, with the same words. Clicking
// the mode you are in does nothing, so the toggle can never trap anyone. An edition with a
// whole-paper view (the manuscript's argument, or the authors' own figure of their Lean)
// adds it after these two.

import type { PaneView } from "../app/history";

export type PaneMode = "graph" | "lean" | PaneView;

export function ModeToggle({ mode, onMode, extra = [] }: { mode: PaneMode; onMode(mode: PaneMode): void; extra?: { mode: PaneView; label: string }[] }) {
  return (
    <div className="mode-toggle" role="group" aria-label="What the right pane shows">
      <button type="button" data-mode="graph" aria-pressed={mode === "graph"} onClick={() => onMode("graph")}>Graph</button>
      <button type="button" data-mode="lean" aria-pressed={mode === "lean"} onClick={() => onMode("lean")}>Lean</button>
      {extra.map((x) => <button key={x.mode} type="button" data-mode={x.mode} aria-pressed={mode === x.mode} onClick={() => onMode(x.mode)}>{x.label}</button>)}
    </div>
  );
}
