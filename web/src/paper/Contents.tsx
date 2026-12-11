// The paper's sections down the left of the desk, with the one being read marked
// and each section's count of statements with Lean. Above them, a search of
// the paper's text and the Lean's names. The rail stays for the PDF as well, so
// the two views of the paper share one frame. Every result is a jump with a Back.

import { useEffect, useMemo, useRef, useState, type ReactNode } from "react";
import type { Declaration, OutlineEntry } from "../app/edition";

interface Props {
  outline: OutlineEntry[];
  current: string | null;
  /** On a narrow screen the list opens over the page. */
  open: boolean;
  declarations: Pick<Declaration, "id" | "plain" | "file" | "line" | "end_line">[];
  /** The Lean files, by name, so search reaches inside the proofs. */
  files: Record<string, string>;
  /** The reading copy, which search reads even while the PDF is showing. */
  html: string | null;
  copy: "reading" | "pdf";
  onJump(id: string): void;
  onTop(): void;
  onName(name: string): void;
  onPage(page: number): void;
  /** A block of the paper the search found. */
  onBlock(element: HTMLElement, page: number): void;
  /** The list of every declaration. */
  onIndex(): void;
  onClose(): void;
  /** A search is starting: it reads the Lean as well as the paper. */
  onSearch(): void;
  /** What the page calls the authors' text. */
  noun?: string;
  topLabel?: string;
  /** The keyboard hint under the list; false for none (the calm shell keeps it in its About sheet). */
  keys?: ReactNode | false;
  /** Optional marks after a section's title, keyed by section id. */
  marks?: Record<string, ReactNode>;
  /** A numbered section's topic colour number (`--tone-N`), for an edition with topics. */
  toneOf?: (number: string) => number | undefined;
  /** The key to the topic colours, under the list. */
  topicKey?: ReactNode;
}

interface Block {
  element: HTMLElement;
  text: string;
  section: string;
  page: number;
}

interface Found {
  block: Block;
  at: number;
}

const LIMIT = 24;
const BLOCKS = "p, li, pre, figcaption, aside, h2, h3, tr";

/** The paper's blocks, each with its section and PDF page. */
function readBlocks(outline: OutlineEntry[], html: string): Block[] {
  const root: ParentNode = document.querySelector(".sheet__text") ?? new DOMParser().parseFromString(html, "text/html");
  const label = new Map(outline.map((e) => [e.id, e.number ? `Section ${e.number}` : e.title]));
  const blocks: Block[] = [];
  let section = "Title and abstract";
  let page = 1;
  root.querySelectorAll<HTMLElement>(BLOCKS).forEach((element) => {
    if (element.closest(".inset")) return;
    if (/^H[23]$/.test(element.tagName)) section = label.get(element.id) ?? section;
    const mark = element.querySelector<HTMLElement>(".pg");
    if (mark) page = Number(mark.dataset.page);
    const clone = element.cloneNode(true) as HTMLElement;
    clone.querySelectorAll(".pg, .katex-html").forEach((part) => part.remove());
    const text = clone.textContent ?? "";
    if (text.trim()) blocks.push({ element, text: text.replace(/\s+/g, " "), section, page });
  });
  return blocks;
}

function Snippet({ text, at, length }: { text: string; at: number; length: number }) {
  const from = Math.max(0, text.lastIndexOf(" ", Math.max(0, at - 28)));
  const to = Math.min(text.length, at + length + 44);
  return (
    <>
      {from > 0 && "…"}
      {text.slice(from, at)}
      <mark>{text.slice(at, at + length)}</mark>
      {text.slice(at + length, to)}
      {to < text.length && "…"}
    </>
  );
}

export function Contents({ outline, current, open, declarations, files, html, copy, onJump, onTop, onName, onPage, onBlock, onIndex, onClose, onSearch, noun = "paper", topLabel = "Title and abstract", keys, marks, toneOf, topicKey }: Props) {
  const list = useRef<HTMLOListElement>(null);
  const input = useRef<HTMLInputElement>(null);
  const blocks = useRef<Block[]>([]);
  const readFrom = useRef(copy);
  const [query, setQuery] = useState("");
  const needle = query.trim().toLowerCase();

  // Keep the current entry in view inside the column, without moving the page.
  useEffect(() => {
    const el = list.current;
    const item = el?.querySelector<HTMLElement>('[aria-current="location"]');
    if (!el || !item) return;
    const top = item.offsetTop - el.offsetTop;
    if (top < el.scrollTop + 24 || top > el.scrollTop + el.clientHeight - 48) el.scrollTop = Math.max(0, top - el.clientHeight / 3);
  }, [current]);

  // Slash starts a search, as on most reading sites.
  useEffect(() => {
    const onKey = (event: KeyboardEvent) => {
      const typing = (event.target as HTMLElement).closest?.("input, textarea");
      if (event.key === "/" && !typing && !event.metaKey && !event.ctrlKey) {
        event.preventDefault();
        input.current?.focus();
      }
    };
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, []);

  const names = useMemo(() => (needle ? declarations.filter((d) => d.id.toLowerCase().includes(needle) || d.plain.toLowerCase().includes(needle)).slice(0, 6) : []), [declarations, needle]);

  // Lines of Lean that match, each opening the declaration it belongs to.
  const inLean = useMemo(() => {
    if (needle.length < 2) return [];
    const hits: { name: string; line: number; text: string; at: number }[] = [];
    for (const d of declarations) {
      const lines = files[d.file]?.split("\n") ?? [];
      for (let line = d.line; line <= d.end_line; line++) {
        const text = lines[line - 1]?.trim() ?? "";
        const at = text.toLowerCase().indexOf(needle);
        if (at >= 0 && d.id.toLowerCase() !== needle) hits.push({ name: d.id, line, text, at });
      }
    }
    return hits.slice(0, 8);
  }, [declarations, files, needle]);

  const found = useMemo(() => {
    if (needle.length < 2 || !html) return [];
    if (!blocks.current.length || readFrom.current !== copy) {
      blocks.current = readBlocks(outline, html);
      readFrom.current = copy;
    }
    const hits: Found[] = [];
    for (const block of blocks.current) {
      const at = block.text.toLowerCase().indexOf(needle);
      if (at >= 0) hits.push({ block, at });
      if (hits.length === LIMIT) break;
    }
    return hits;
  }, [copy, html, needle, outline]);

  const go = (block: Block) => {
    if (block.element.isConnected) onBlock(block.element, block.page);
    else onPage(block.page);
  };

  const openFirst = () => {
    if (found[0]) go(found[0].block);
    else if (names[0]) onName(names[0].id);
    else if (inLean[0]) onName(inLean[0].name);
  };

  return (
    <nav className={`rail${open ? " is-open" : ""}`} aria-label={`Sections of this ${noun}`}>
      <button type="button" className="rail__close" onClick={onClose}>Close</button>
      <div className="rail__search" role="search">
        <input
          ref={input}
          type="search"
          value={query}
          placeholder={`Search the ${noun}  ( / )`}
          aria-label={`Search the ${noun} and the Lean names`}
          onFocus={onSearch}
          onChange={(event) => setQuery(event.target.value)}
          onKeyDown={(event) => {
            if (event.key === "Enter") openFirst();
            if (event.key === "Escape") {
              setQuery("");
              event.stopPropagation();
              event.currentTarget.blur();
            }
          }}
        />
      </div>
      {needle ? (
        names.length + found.length + inLean.length === 0 ? (
          <p className="rail__none">Nothing in the {noun} or the Lean matches that search.</p>
        ) : (
          <ul className="rail__found">
            {found.map(({ block, at }) => (
              <li key={`${block.section}${at}${block.text.slice(0, 24)}`}>
                <button type="button" onClick={() => go(block)}>
                  <Snippet text={block.text} at={at} length={needle.length} />
                  <span className="rail__where">{block.section}</span>
                </button>
              </li>
            ))}
            {names.map((d) => (
              <li key={d.id}>
                <button type="button" onClick={() => onName(d.id)}>
                  {d.plain}
                  <span className="rail__where">Lean: <code>{d.id}</code></span>
                </button>
              </li>
            ))}
            {inLean.map((hit) => (
              <li key={`${hit.name}${hit.line}`}>
                <button type="button" onClick={() => onName(hit.name)}>
                  <code><Snippet text={hit.text} at={hit.at} length={needle.length} /></code>
                  <span className="rail__where">{hit.name}, line {hit.line}</span>
                </button>
              </li>
            ))}
          </ul>
        )
      ) : (
        <ol className="rail__list" ref={list}>
          <li>
            <button type="button" className="rail__item" aria-current={current === null ? "location" : undefined} onClick={onTop}>
              <span className="rail__title">{topLabel}</span>
            </button>
          </li>
          {outline.map((entry) => (
            <li key={entry.id} className={entry.level === 3 ? "rail__sub" : ""}>
              <button type="button" className="rail__item" data-tone={entry.number ? toneOf?.(entry.number) : undefined} aria-current={entry.id === current ? "location" : undefined} onClick={() => onJump(entry.id)}>
                {entry.number && <span className="rail__no">{entry.number}</span>}
                <span className="rail__title">{entry.title}</span>
                {marks?.[entry.id]}
                {entry.ties > 0 && <span className="rail__ties" title={`${entry.ties} statements with Lean`}>{entry.ties}</span>}
              </button>
            </li>
          ))}
          <li>
            <button type="button" className="rail__item" onClick={onIndex}>
              <span className="rail__title">Index of Lean declarations</span>
            </button>
          </li>
          {topicKey && <li className="rail__topics">{topicKey}</li>}
        </ol>
      )}
      {keys !== false && <p className="rail__key">{keys ?? <span>Each number counts a section’s statements with Lean. <kbd>j</kbd> and <kbd>k</kbd> step through them, <kbd>Enter</kbd> opens, <kbd>Esc</kbd> closes, <kbd>g</kbd> switches, <kbd>[</kbd> goes back.</span>}</p>}
    </nav>
  );
}
