// The names an edition records as written in its Lean source, regrouped by file and line so
// that a line can be drawn with each name whole. The edition keys them by the declaration
// whose source holds them (source.json `references`); a line belongs to one file.

import type { Edition, LeanReference } from "../app/edition";

export type RefsAt = (file: string, line: number) => readonly LeanReference[] | undefined;

export function writtenRefs(edition: Pick<Edition, "declarations">, references: Record<string, LeanReference[]> | undefined): RefsAt | undefined {
  if (!references) return undefined;
  const fileOf = new Map(edition.declarations.map((d) => [d.id, d.file]));
  const byLine = new Map<string, LeanReference[]>();
  for (const [holder, refs] of Object.entries(references)) {
    const file = fileOf.get(holder);
    if (!file) continue;
    for (const ref of refs) {
      const key = `${file}\n${ref.line}`;
      const at = byLine.get(key);
      if (!at) byLine.set(key, [ref]);
      // The same occurrence can be listed under two holders: keep one.
      else if (!at.some((r) => r.start === ref.start && r.end === ref.end)) at.push(ref);
    }
  }
  for (const refs of byLine.values()) refs.sort((a, b) => a.start - b.start);
  return (file, line) => byLine.get(`${file}\n${line}`);
}
