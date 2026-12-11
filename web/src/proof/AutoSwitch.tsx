// Auto | Manual: whether the pane follows the passage being read or stays on what was selected.
// Ported from Lean Exposition's ModeSwitch (site/src/reader/page/ModeSwitch.tsx), the switch the
// Euler and Navier–Stokes readers carry. Auto lets a selection go and follows the paper from where
// the reader is, without moving it; Manual keeps what the pane shows now. Selecting anything
// turns it to Manual, and Escape turns it back to Auto.

import { useEffect, useRef, useState } from "react";
import { sinceInput } from "../app/input";

export const AUTO_TITLE = "Auto: the pane follows the passage you are reading (Esc)";
export const MANUAL_TITLE = "Manual: the pane stays on what you selected";

interface Props {
  manual: boolean;
  /** Follow the paper again (Escape does the same). */
  onAuto?(): void;
  /** Keep what the pane shows now; absent when it shows nothing that can be kept. */
  onManual?(): void;
}

export function AutoSwitch({ manual, onAuto, onManual }: Props) {
  // One glow when the reader changes the mode; none on load, none for a change the page made itself.
  const [pulse, setPulse] = useState(0);
  const last = useRef(manual);
  useEffect(() => {
    if (last.current === manual) return;
    last.current = manual;
    if (sinceInput() < 1500) setPulse((n) => n + 1);
  }, [manual]);
  const side = (isManual: boolean) => {
    const on = manual === isManual;
    const act = isManual ? onManual : onAuto;
    return (
      <button
        type="button"
        className={`auto-switch__side${on ? " is-on" : ""}`}
        aria-pressed={on}
        title={isManual ? MANUAL_TITLE : AUTO_TITLE}
        aria-keyshortcuts={isManual ? undefined : "Escape"}
        disabled={!on && !act}
        onClick={on ? undefined : act}
      >
        {on && pulse > 0 && <span key={pulse} className="auto-switch__pulse" aria-hidden="true" />}
        {isManual ? "Manual" : "Auto"}
      </button>
    );
  };
  return (
    <div className="auto-switch" role="group" aria-label="What the pane shows">
      {side(false)}
      {side(true)}
    </div>
  );
}
