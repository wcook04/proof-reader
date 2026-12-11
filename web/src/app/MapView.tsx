// Map: the whole Lean dependency graph as one full page (web/src/cloud), beside the Reader, as the
// Frontier Essay Reader splits its reasoning map from its reader. Its own address is the paper's
// with "@map". Back, and Reader, return to the exact reading place: the reader's history entry
// holds the paper's pixel, the pin and the pane. A declaration or a passage opened here opens the
// Reader with that subject selected.

import { lazy, Suspense, useState } from "react";
import { AboutSheet } from "./AboutSheet";
import { CalmBar } from "./CalmBar";
import type { Edition } from "./edition";
import { routeHref } from "./router";
import { MAP_RECORD } from "./shell";
import { useScheme } from "./theme";

const CloudMap = lazy(() => import("../cloud/CloudMap").then((module) => ({ default: module.CloudMap })));

/** What the map's own history entry carries: that it was opened from the Reader, and its subject. */
export interface MapState {
  map: true;
  fromReader: boolean;
  focus?: string;
}

const go = (href: string, state: unknown = null) => {
  window.history.pushState(state, "", href);
  window.dispatchEvent(new PopStateEvent("popstate", { state }));
};

/** Open the Map from the Reader, one history entry, so Back returns to the reading place. */
export function openMap(slug: string, focus?: string) {
  const state: MapState = { map: true, fromReader: true, focus };
  go(routeHref({ paper: slug, record: MAP_RECORD }), state);
}

export function MapView({ edition }: { edition: Edition }) {
  const slug = edition.slug;
  const scheme = useScheme();
  const [about, setAbout] = useState(false);
  const state = window.history.state as Partial<MapState> | null;
  const toReader = () => {
    if (state?.fromReader) window.history.back();
    else go(routeHref({ paper: slug }));
  };
  return (
    <div className="page page--map" data-calm="">
      <CalmBar edition={edition} view="map" onReader={toReader} onMap={() => undefined} onAbout={() => setAbout(true)} onMenu={() => undefined}
        menu={<>
          <a href={routeHref({})}>All editions</a>
          <a href={edition.paper.url}>Published paper</a>
          <a href={edition.lean.source}>Lean artifact</a>
          <button type="button" onClick={() => setAbout(true)}>About this edition</button>
        </>} />
      <main className="mapfill" aria-label="Map of the whole Lean dependency graph">
        <Suspense fallback={<p className="status">Opening the map…</p>}>
          <CloudMap slug={slug} theme={scheme === "dark" ? "dark" : "light"} focus={state?.focus}
            onOpenDeclaration={(name) => go(routeHref({ paper: slug, record: name }))}
            onOpenPassage={(id) => go(routeHref({ paper: slug, record: `@${id}` }))}
            onBack={toReader} />
        </Suspense>
      </main>
      {about && <AboutSheet edition={edition} onClose={() => setAbout(false)}
        onIndex={() => go(routeHref({ paper: slug, record: "@declarations" }))}
        onFile={() => go(routeHref({ paper: slug, record: "@file" }))} />}
    </div>
  );
}
