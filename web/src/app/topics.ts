// A paper's topic colours as CSS, and lookups from a passage, declaration or section to its
// topic. The colours are computed once when the paper is built (tools/topic_colours.ts, Lean
// Exposition's palette) and stored in the edition; nothing is computed here.
// The CSS is adapted from Lean Exposition, site/src/reader/topicColours.ts at f0c349a9:
// `--tone-N` on the root in each theme, and `[data-tone="N"]` setting `--tone` for the passage
// mark, contents row, key swatch and map card that carry it.

import { useEffect } from "react";
import type { Edition, EditionTopics } from "./edition";

const STYLE_ID = "topic-colours";

export type Topic = EditionTopics["topics"][number];

/** The CSS for one paper's topics; empty when it has none. */
export function topicColourCss(topics: EditionTopics | undefined): string {
  const list = topics?.topics ?? [];
  if (!list.length) return "";
  const vars = (theme: "light" | "dark") => list.map((t) => `--tone-${t.index}: ${t[theme]};`).join(" ");
  return [
    `:root { ${vars("light")} }`,
    `:root[data-theme="dark"] { ${vars("dark")} }`,
    `@media (prefers-color-scheme: dark) { :root:not([data-theme="light"]) { ${vars("dark")} } }`,
    // The printed PDF page stays white in both themes, so its marks take the light theme's colour.
    ...list.map((t) => `[data-tone="${t.index}"] { --tone: var(--tone-${t.index}); --tone-paper: ${t.light}; }`),
  ].join("\n");
}

/** Install the paper's topic colours while it is read. */
export function useTopicColours(topics: EditionTopics | undefined): void {
  const css = topicColourCss(topics);
  useEffect(() => {
    if (typeof document === "undefined") return;
    let el = document.getElementById(STYLE_ID) as HTMLStyleElement | null;
    if (!css) {
      el?.remove();
      return;
    }
    if (!el) {
      el = document.createElement("style");
      el.id = STYLE_ID;
      document.head.appendChild(el);
    }
    if (el.textContent !== css) el.textContent = css;
  }, [css]);
}

export interface TopicLookup {
  byId: ReadonlyMap<string, Topic>;
  /** A declaration's topic. */
  ofDecl(id: string): Topic | undefined;
  /** A passage's topic. */
  ofPassage(id: string): Topic | undefined;
  /** The topic of a numbered section ("4.3" falls to "4"); undefined when several topics share it. */
  ofSection(section: string): Topic | undefined;
}

const lookups = new WeakMap<Edition, TopicLookup | null>();

/** Topic lookups for an edition; null when the edition records no topics. */
export function topicsOf(edition: Edition): TopicLookup | null {
  if (lookups.has(edition)) return lookups.get(edition)!;
  const topics = edition.topics;
  let out: TopicLookup | null = null;
  if (topics?.topics.length) {
    const byId = new Map(topics.topics.map((t) => [t.id, t]));
    const decl = new Map(edition.declarations.flatMap((d) => (d.topic && byId.has(d.topic) ? [[d.id, byId.get(d.topic)!] as const] : [])));
    const passage = new Map(edition.passages.flatMap((p) => (p.topic && byId.has(p.topic) ? [[p.id, byId.get(p.topic)!] as const] : [])));
    const section = new Map<string, Topic>();
    for (const t of topics.topics) for (const s of t.sections) section.set(s, t);
    out = {
      byId,
      ofDecl: (id) => decl.get(id),
      ofPassage: (id) => passage.get(id),
      ofSection: (s) => {
        const parts = s.split(".");
        for (let end = parts.length; end > 0; end--) {
          const t = section.get(parts.slice(0, end).join("."));
          if (t) return t;
        }
        return undefined;
      },
    };
  }
  lookups.set(edition, out);
  return out;
}

/** A topic's colour as CSS. */
export const toneVar = (t: Topic | undefined) => (t ? `var(--tone-${t.index})` : undefined);
