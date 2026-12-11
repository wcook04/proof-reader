// What a cross-reference or a citation printed in the PDF opens in place, under the line that
// holds it, so the reading place stays where it was. A numbered item shows its printed name and
// title, the original page cropped at its number (the PDF is the source for its typeset
// mathematics) and the Lean it is tied to. A citation shows the bibliography entry as printed,
// with the links the entry carries. Adapted from RH Reader v2's references/RefInset.tsx and the
// citation details of this reader's Physlib map (api/PhyslibMap.tsx).

import type { Declaration, Edition, NumberedPdfItem, Passage, PdfBibliographyEntry } from "../app/edition";
import type { InsetTools, PdfLink } from "./PdfPane";

export interface RefActions {
  /** Go to the item on its page: one history entry. */
  go(item: { page: number; y: number; passage?: string }): void;
  /** Open the Lean tied to a passage, in the Lean view. */
  lean(passage: string): void;
  /** The authors' labelled drawing of their Lean, where the item is that figure. */
  figure?(item: NumberedPdfItem): (() => void) | null;
}

const EXTENT: Partial<Record<NumberedPdfItem["kind"], "line" | "display">> = {
  section: "line",
  subsection: "line",
  subsubsection: "line",
  equation: "display",
};

export function RefPreview({ link, tools, items, bibliography, passages, declarations, act }: {
  link: PdfLink;
  tools: InsetTools;
  items: ReadonlyMap<string, NumberedPdfItem>;
  bibliography: ReadonlyMap<string, PdfBibliographyEntry>;
  passages: ReadonlyMap<string, Passage>;
  declarations: ReadonlyMap<string, Declaration>;
  act: RefActions;
}) {
  const { Crop, close } = tools;
  if (link.kind === "cite") {
    const entry = bibliography.get(link.target);
    if (!entry) return <p className="pdfinset__none">This citation’s entry is not in the edition’s bibliography. <button type="button" onClick={close}>Close</button></p>;
    return (
      <>
        <p className="pdfinset__head"><b>{entry.label}</b> in the references, page {entry.page}</p>
        <p className="pdfinset__text">{entry.text.replace(/^\[\d+\]\s*/, "")}</p>
        <p className="pdfinset__actions">
          {entry.links.map((l) => <a key={l.url} href={l.url} target="_blank" rel="noopener noreferrer">{l.label}</a>)}
          <button type="button" onClick={() => act.go({ page: entry.page, y: entry.rects[0]?.[1] ?? 0 })}>Go to {entry.label}</button>
          <button type="button" className="pdfinset__close" onClick={close}>Close</button>
        </p>
      </>
    );
  }
  const item = items.get(link.target);
  if (!item) return <p className="pdfinset__none">This reference has no numbered item in the edition. <button type="button" onClick={close}>Close</button></p>;
  const tie = item.lean_link ? passages.get(item.lean_link.passage) : undefined;
  const decl = tie?.lean[0] ? declarations.get(tie.lean[0]) : undefined;
  const lines = tie?.lines ?? (decl ? [decl.line, decl.end_line] : null);
  const title = item.title.startsWith(item.label) ? item.title.slice(item.label.length).replace(/^\s*·\s*/, "") : item.title;
  const figure = act.figure?.(item) ?? null;
  return (
    <>
      <p className="pdfinset__head">
        <b>{item.label}</b> {title}
        {item.status === "open" && <span className="pdfinset__open">open hypothesis</span>}
      </p>
      <Crop page={item.page} anchor={item.label_rect} extent={EXTENT[item.kind] ?? "paragraph"} label={item.label} />
      {decl && tie && (
        <p className="pdfinset__lean">
          {item.lean_link!.relation === "direct" ? "Lean" : "Related Lean"}:{" "}
          <button type="button" onClick={() => act.lean(tie.id)}>
            {decl.plain} <code>{decl.id}</code>{lines ? `, lines ${lines[0]}${lines[1] !== lines[0] ? `–${lines[1]}` : ""}` : ""}
          </button>
        </p>
      )}
      <p className="pdfinset__actions">
        <button type="button" onClick={() => act.go({ page: item.page, y: item.label_rect[1], passage: item.lean_link?.relation === "direct" && tie?.page === item.page ? tie.id : undefined })}>Go to {item.label}, page {item.page}</button>
        {figure && <button type="button" onClick={figure}>Open {item.label} labelled</button>}
        <button type="button" className="pdfinset__close" onClick={close}>Close</button>
      </p>
    </>
  );
}

export function itemsOf(edition: Edition) {
  return {
    items: new Map((edition.numbered_index ?? []).map((n) => [n.id, n])),
    bibliography: new Map((edition.bibliography ?? []).map((b) => [b.id, b])),
  };
}
