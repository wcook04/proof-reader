// About this edition: the sources, how the links were made and what they establish, and the keys.
// Adapted from the Frontier Essay Reader's About sheet (web/src/AboutSheet.tsx). The author is named
// once, in the credit line under the bar; this sheet holds everything that line leaves out.

import { useEffect, useRef } from "react";
import { hasComparisons, leanOrigin, noun, paperFile, type Edition } from "./edition";

export function AboutSheet({ edition, onClose, onIndex, onFile }: { edition: Edition; onClose(): void; onIndex(): void; onFile(): void }) {
  const dialog = useRef<HTMLDialogElement>(null);
  useEffect(() => {
    dialog.current?.showModal();
  }, []);
  const { paper, lean, credit } = edition;
  const audit = lean.provenance?.author_audit;
  const additions = hasComparisons(edition) ? "links, plain titles, notes and comparisons" : "links, plain titles and notes";
  const pdf = paper.pdf_source ?? (paper.pdf ? paperFile(edition.slug, "paper.pdf") : paper.url);
  const run = (action: () => void) => () => {
    dialog.current?.close();
    action();
  };
  return (
    <dialog ref={dialog} className="about-sheet" onClose={onClose} onClick={(event) => event.target === dialog.current && dialog.current?.close()} aria-labelledby="about-title">
      <h2 id="about-title" className="about-sheet__title">About this edition</h2>
      <p>
        The {noun(edition)}’s PDF on the left, as published, and its Lean on the right.
        {" "}{lean.scope}
      </p>
      <ul className="about-sheet__sources">
        <li><a href={pdf}>{paper.title}</a><span>{paper.venue ?? "Paper"}, PDF{paper.licence ? `, ${paper.licence}` : ""}</span></li>
        {credit?.original_url && <li><a href={credit.original_url}>Its source</a><span>The TeX and figures at the pinned revision</span></li>}
        <li><a href={lean.source}>{lean.source_name ?? "Lean source"}</a><span>The Lean project at the pinned revision</span></li>
        {audit && <li><a href={audit.log_url}>The author’s audit report</a><span>A successful run reported by the author, not repeated here</span></li>}
      </ul>
      <h3 className="about-sheet__h">How the links were made</h3>
      <p>
        {lean.provenance?.kind === "source-read" ? <>The links are source-read. {lean.provenance.text} </> : null}
        {leanOrigin(edition)} Proof Reader added the {additions} with AI assistance. The author has not reviewed them.
        {" "}Each linked quotation was found in text extracted from the author’s PDF, which is shown with only its blank margins trimmed.
      </p>
      <p>
        The Graph draws uses read from the Lean source, directly or through unnumbered lemmas: a solid line for a use in a proof,
        a dashed line for a use in a statement. The Argument tab draws relations stated in the paper’s text; each passage hangs
        under one that uses it, and pointing at a card shows all of its relations. Figure 11 is the author’s own figure, drawn
        again with labels from his indexer and graph scripts.
      </p>
      <h3 className="about-sheet__h">Keys</h3>
      <dl className="about-sheet__keys">
        <div><dt><kbd>←</kbd> <kbd>→</kbd> or <kbd>j</kbd> <kbd>k</kbd></dt><dd>Previous or next linked passage</dd></div>
        <div><dt><kbd>Esc</kbd></dt><dd>Back to Auto; closes a preview first</dd></div>
        <div><dt><kbd>Enter</kbd></dt><dd>Select the passage at the reading line</dd></div>
        <div><dt><kbd>g</kbd></dt><dd>Switch between Graph and Lean</dd></div>
        <div><dt><kbd>[</kbd> <kbd>]</kbd></dt><dd>Back and Forward</dd></div>
        <div><dt><kbd>/</kbd></dt><dd>Search the paper and the Lean names</dd></div>
        <div><dt><kbd>?</kbd></dt><dd>The tour</dd></div>
      </dl>
      <p className="about-sheet__links">
        <button type="button" onClick={run(onIndex)}>Index of Lean declarations</button>
        <button type="button" onClick={run(onFile)}>Whole Lean file</button>
      </p>
      <form method="dialog" className="about-sheet__foot">
        <button className="about-sheet__close">Close</button>
      </form>
    </dialog>
  );
}
