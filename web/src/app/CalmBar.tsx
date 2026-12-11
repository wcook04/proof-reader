// The calm shell's one line across the top, after the Frontier Essay Reader's TopBar
// (web/src/TopBar.tsx): the Reading library, the paper's title with its author (the one place the
// author is credited), Reader | Map, the "?" that starts the tour, the scheme, the menu and whose
// site it is. Everything else the old credit band said is in the About sheet.

import "./calm.css";
import type { ReactNode } from "react";
import { OwnerLink, ReaderHome, ReaderMenu } from "./Family";
import { setScheme, useScheme } from "./theme";
import { tour, useTour } from "./tourState";
import type { Edition } from "./edition";

interface Props {
  edition: Edition;
  view: "reader" | "map";
  /** Reader | Map; absent when the edition has no Map. */
  onReader?(): void;
  onMap?(): void;
  onAbout(): void;
  /** The tour's "?"; absent when the edition has no tour. */
  withTour?: boolean;
  /** Controls for the paper, in the middle of the bar. */
  middle?: ReactNode;
  menu: ReactNode;
  onMenu(): void;
  /** Where the pane opens on demand (under 1280px, or once closed): the button that opens it. */
  onPane?(): void;
}

export function CalmBar({ edition, view, onReader, onMap, onAbout, withTour, middle, menu, onMenu, onPane }: Props) {
  const scheme = useScheme();
  const { done } = useTour();
  const { paper } = edition;
  return (
    <header className="bar bar--reader bar--calm">
      <div className="bar__left">
        <ReaderHome />
        <p className="calm-title">
          <span className="calm-title__paper" title={paper.title}>
            <span className="calm-title__long">{paper.title}</span>
            <span className="calm-title__short">{paper.short_title}</span>
          </span>
          <span className="calm-title__by">{paper.authors.join(", ")}</span>
          <button type="button" className="calm-title__about" onClick={onAbout}>About</button>
        </p>
      </div>
      {middle && <div className="bar__middle">{middle}</div>}
      <div className="bar__right">
        {onPane && <button type="button" className="bar__open bar__pane" onClick={onPane}>Graph</button>}
        {onReader && onMap && (
          <nav className="reader-switch" aria-label="Reader or Map">
            {(["reader", "map"] as const).map((each) => (
              <button key={each} type="button" data-view={each} aria-current={view === each ? "page" : undefined}
                title={each === "reader" ? "The paper beside its Lean" : "The whole Lean dependency graph on one page"}
                onClick={view === each ? undefined : each === "reader" ? onReader : onMap}>
                {each === "reader" ? "Reader" : "Map"}
              </button>
            ))}
          </nav>
        )}
        {withTour && (
          <button type="button" className="bar__icon bar__tour" data-new={done ? undefined : ""} onClick={tour.start} aria-label="How to use this reader: a short tour" title="How to use this reader: a short tour (?)" aria-keyshortcuts="?">
            <svg width="20" height="20" viewBox="0 0 16 16" aria-hidden="true">
              <g fill="none" stroke="currentColor" strokeWidth="1.35" strokeLinecap="round" strokeLinejoin="round">
                <circle cx="8" cy="8" r="6.6" />
                <path d="M6.2 6.4a1.85 1.85 0 1 1 2.75 1.6c-.6.36-.95.72-.95 1.35" />
              </g>
              <circle cx="8" cy="11.45" r="0.8" fill="currentColor" />
            </svg>
          </button>
        )}
        <button type="button" className="bar__icon bar__scheme" onClick={() => setScheme(scheme === "dark" ? "light" : "dark")}
          aria-label={scheme === "dark" ? "Use the day theme" : "Use the night theme"} title={scheme === "dark" ? "Day theme" : "Night theme"}>
          <svg width="16" height="16" viewBox="0 0 16 16" aria-hidden="true">
            {scheme === "dark" ? (
              <g fill="none" stroke="currentColor" strokeWidth="1.4" strokeLinecap="round">
                <circle cx="8" cy="8" r="3" />
                <path d="M8 1.5v1.6M8 12.9v1.6M1.5 8h1.6M12.9 8h1.6M3.4 3.4l1.1 1.1M11.5 11.5l1.1 1.1M3.4 12.6l1.1-1.1M11.5 4.5l1.1-1.1" />
              </g>
            ) : (
              <path d="M13 9.6A5.6 5.6 0 0 1 6.4 3a5.6 5.6 0 1 0 6.6 6.6z" fill="none" stroke="currentColor" strokeWidth="1.4" strokeLinejoin="round" />
            )}
          </svg>
        </button>
        <ReaderMenu onOpen={onMenu}>
          {menu}
          {/* On a phone the scheme button gives its room to the rest of the bar and is here instead. */}
          <button type="button" className="reader-menu__scheme" onClick={() => setScheme(scheme === "dark" ? "light" : "dark")}>{scheme === "dark" ? "Use the day theme" : "Use the night theme"}</button>
        </ReaderMenu>
        <OwnerLink />
      </div>
    </header>
  );
}
