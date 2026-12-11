// The "?" walkthrough. Ported from the Frontier Essay Reader (web/src/Tour.tsx): each step is a
// small card beside the thing it describes, with that thing ringed in amber, and most steps do the
// thing once so you see what it does before you try it. Between steps the ring travels from the
// last thing to the next and the card fades out and comes back beside it. Where a step clicks or
// points for you, a small ripple marks the place.
//
// The page under the card stays live, so every step can be tried there and then. It opens once by
// itself on a first visit, and again from the "?" in the bar or the "?" key. Next, Back, ← and →
// (while the card has focus), Skip and Escape move through it or leave it. It ends where it began:
// the same view in the pane and the same place in the paper. A step whose subject is not on this
// screen (a phone has no side pane) is passed over.

import "./tour.css";
import { useEffect, useLayoutEffect, useRef, useState, type ReactNode } from "react";
import { tour } from "./tourState";

type Side = "below" | "above" | "left" | "right";
type Box = { left: number; top: number; right: number; bottom: number; width: number; height: number };

interface Step {
  /** What the step describes: an element, or the box around several. */
  target(): HTMLElement | Box | null;
  sides: Side[];
  title: string;
  body: ReactNode;
  /** What to do yourself, in one line. */
  yours: ReactNode;
  /** Do the thing once, a moment after the step opens. What it returns undoes it when the step is left. */
  show?(): (() => void) | void;
}

const Key = ({ children }: { children: ReactNode }) => <kbd className="kbd">{children}</kbd>;
const first = (selector: string) => () => document.querySelector<HTMLElement>(selector);
const BAR = ".bar";

const visible = (el: Element | null): el is HTMLElement => {
  if (!(el instanceof HTMLElement)) return false;
  const rect = el.getBoundingClientRect();
  return rect.width > 0 && rect.height > 0;
};

const onScreen = (el: HTMLElement) => {
  const rect = el.getBoundingClientRect();
  const top = document.querySelector(BAR)?.getBoundingClientRect().bottom ?? 0;
  return rect.width > 0 && rect.height > 0 && rect.top >= top && rect.bottom <= window.innerHeight;
};

/** The box around every element a selector finds on screen. */
function around(selector: string): Box | null {
  const rects = [...document.querySelectorAll<HTMLElement>(selector)].filter(onScreen).map((el) => el.getBoundingClientRect());
  if (!rects.length) return null;
  const left = Math.min(...rects.map((r) => r.left));
  const top = Math.min(...rects.map((r) => r.top));
  const right = Math.max(...rects.map((r) => r.right));
  const bottom = Math.max(...rects.map((r) => r.bottom));
  return { left, top, right, bottom, width: right - left, height: bottom - top };
}

/** A ripple where the tour clicks or points for you, so the change that follows has a visible cause. */
function tap(el: HTMLElement | null | undefined) {
  if (!el) return;
  const rect = el.getBoundingClientRect();
  if (!rect.width || !rect.height) return;
  const mark = document.createElement("span");
  mark.className = "tour-tap";
  mark.setAttribute("aria-hidden", "true");
  mark.style.left = `${Math.round(rect.left + Math.min(rect.width / 2, 120))}px`;
  mark.style.top = `${Math.round(rect.top + rect.height / 2)}px`;
  document.body.append(mark);
  window.setTimeout(() => mark.remove(), 900);
}

/** The pane's view (Graph, Lean, Argument or the figure), by its tab. */
const tab = (mode: string) => document.querySelector<HTMLElement>(`.mode-toggle button[data-mode="${mode}"]`);
const tabNow = () => document.querySelector<HTMLElement>('.mode-toggle button[aria-pressed="true"]')?.dataset.mode ?? null;

/** Open a view of the pane for the step, and return to the one before when the step is left. */
function openView(mode: string) {
  const was = tabNow();
  const button = tab(mode);
  tap(button);
  if (button?.getAttribute("aria-pressed") !== "true") button?.click();
  return () => {
    if (was && was !== mode) tab(was)?.click();
  };
}

/** A reference printed in the PDF that is on screen, for the preview step. */
function aReference(): HTMLElement | null {
  const links = [...document.querySelectorAll<HTMLElement>(".pdf .pdflink")].filter(onScreen);
  return links.find((l) => l.classList.contains("pdflink--ref")) ?? links[0] ?? null;
}

/** The pointer resting on an element of the PDF page, as the page's own listeners see it. */
function rest(el: HTMLElement, on: boolean) {
  const page = el.closest<HTMLElement>(".pdf__page");
  if (!page) return;
  const rect = el.getBoundingClientRect();
  const x = on ? rect.left + rect.width / 2 : rect.left - 4000;
  const y = on ? rect.top + rect.height / 2 : rect.top - 4000;
  page.dispatchEvent(new MouseEvent("mousemove", { bubbles: true, clientX: x, clientY: y }));
  if (!on) page.dispatchEvent(new MouseEvent("mouseleave", { bubbles: false }));
}

const STEPS: Step[] = [
  {
    target: first(".auto-switch"),
    sides: ["below", "left"],
    title: "Read the PDF in Auto",
    body: <p>In Auto the pane beside the paper shows the Lean for the passage at your reading line, and changes as you scroll.</p>,
    yours: "Scroll the paper.",
  },
  {
    target: () => around(".pdf .mark.is-active") ?? document.querySelector<HTMLElement>(".paper-tools"),
    sides: ["right", "left", "below", "above"],
    title: "Step through linked passages",
    body: <p>Each press moves the paper to the next passage with Lean, selects it and shows its Lean.</p>,
    yours: (
      <>
        <span className="tour__keys"><Key>←</Key> <Key>→</Key></span> or <span className="tour__keys"><Key>j</Key> <Key>k</Key></span> after a click on the paper.
      </>
    ),
    show() {
      tap(document.querySelector<HTMLElement>(".paper-tools__next"));
      window.dispatchEvent(new KeyboardEvent("keydown", { key: "ArrowRight", bubbles: true }));
    },
  },
  {
    target: () => {
      const lean = document.querySelector<HTMLElement>(".proof__lean");
      return visible(lean) ? lean : null;
    },
    sides: ["left", "below", "above"],
    title: "The Lean beside the passage",
    body: <p>The declarations tied to the passage, quoted from JustRH-Lean. A dotted name in the Lean opens that declaration, and Back returns.</p>,
    yours: "Click a dotted name in the Lean.",
    show() {
      const names = [...document.querySelectorAll<HTMLElement>(".proof__lean a.source__ref")].filter(onScreen);
      tap(names[0]);
    },
  },
  {
    target: aReference,
    sides: ["right", "left", "below", "above"],
    title: "References open in place",
    body: <p>A numbered reference or a citation in the PDF opens a preview beside it, and your place in the paper stays where it was.</p>,
    yours: "Click a reference such as (6.2) or [4].",
    show() {
      const ref = aReference();
      if (!ref) return;
      tap(ref);
      rest(ref, true);
      return () => rest(ref, false);
    },
  },
  {
    target: () => tab("argument"),
    sides: ["below", "left"],
    title: "The argument",
    body: <p>Argument maps how the paper’s results use one another. Theorem 6.2 assumes Hypothesis 6.1, and Hypothesis 6.1 remains open.</p>,
    yours: "Click a card to go to its passage.",
    show: () => openView("argument"),
  },
  {
    target: () => tab("portal"),
    sides: ["below", "left"],
    title: "Figure 11, labelled",
    body: <p>Jimmie Adriazola’s Figure 11 draws the whole Lean proof as a dominator tree. This copy names its branches and numbered results.</p>,
    yours: "Scroll to zoom and drag to move.",
    show: () => openView("portal"),
  },
  {
    target: first('.reader-switch [data-view="map"]'),
    sides: ["below", "left"],
    title: "The Map",
    body: <p>Map shows the whole Lean dependency graph on one page. Back returns to this place in the paper.</p>,
    yours: (
      <>
        <Key>?</Key> opens this tour again.
      </>
    ),
  },
];

const EDGE = 12;
const GAP = 12;

export function Tour() {
  const [n, setN] = useState(0);
  const [box, setBox] = useState<Box | null>(null);
  // The step whose subject has been found. Until the step in hand is that one, the ring is still on
  // the last subject and the card is out of sight.
  const [found, setFound] = useState(-1);
  // True for the moment the ring is travelling to a new subject.
  const [travel, setTravel] = useState(false);
  // False from the moment a step is left until its successor's card may show.
  const [ready, setReady] = useState(false);
  const way = useRef<1 | -1>(1);
  const card = useRef<HTMLDivElement>(null);
  // Where the tour began: the pane's view and the paper's scroll, put back at the end.
  const began = useRef<{ view: string | null; top: number } | null>(null);
  if (!began.current) began.current = { view: tabNow(), top: document.querySelector<HTMLElement>(".pdf")?.scrollTop ?? 0 };
  const step = STEPS[n];

  const end = () => {
    tour.end();
    const at = began.current;
    if (!at) return;
    if (at.view && tabNow() !== at.view) tab(at.view)?.click();
    const pdf = document.querySelector<HTMLElement>(".pdf");
    if (pdf) pdf.scrollTop = at.top;
  };
  const move = (by: 1 | -1) => {
    way.current = by;
    if (n + by < 0) return;
    if (n + by >= STEPS.length) return end();
    setN(n + by);
  };

  // Find what the step describes and keep its box current while the page settles. Once it is
  // found, bring it into view if it is off screen and do the step's own action once.
  useEffect(() => {
    setReady(false);
    let waited = 0;
    let done = false;
    let undo: (() => void) | void;
    let showing = 0;
    let landing = 0;
    let reveal = 0;
    const look = () => {
      const got = step.target();
      const el = got instanceof HTMLElement ? got : null;
      const rect = el ? el.getBoundingClientRect() : (got as Box | null);
      if (rect && rect.width > 0 && rect.height > 0) {
        if (!done) {
          done = true;
          if (el && !onScreen(el) && rect.height < window.innerHeight * 0.6) el.scrollIntoView({ block: "center" });
          setFound(n);
          setTravel(true);
          landing = window.setTimeout(() => setTravel(false), 520);
          reveal = window.setTimeout(() => setReady(true), 240);
          if (step.show) showing = window.setTimeout(() => (undo = step.show!()), 780);
        }
        const now = el ? el.getBoundingClientRect() : (step.target() as Box | null) ?? rect;
        return setBox((was) => (was && was.left === now.left && was.top === now.top && was.width === now.width && was.height === now.height ? was : { left: now.left, top: now.top, right: now.right, bottom: now.bottom, width: now.width, height: now.height }));
      }
      waited += 1;
      // Not on this screen, or two seconds have gone without it: pass on in the direction of travel.
      if ((el && getComputedStyle(el).display === "none") || waited > 16) {
        const next = n + way.current;
        if (next < 0 || next >= STEPS.length) end();
        else setN(next);
      }
    };
    look();
    const timer = window.setInterval(look, 125);
    window.addEventListener("resize", look);
    window.addEventListener("scroll", look, true);
    return () => {
      window.clearInterval(timer);
      window.clearTimeout(showing);
      window.clearTimeout(landing);
      window.clearTimeout(reveal);
      window.removeEventListener("resize", look);
      window.removeEventListener("scroll", look, true);
      if (undo) undo();
    };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [n]);

  // The card goes on the first of the step's sides that has room, and stays inside the window.
  useLayoutEffect(() => {
    const node = card.current;
    if (!node || !box || !ready) return;
    const w = node.offsetWidth;
    const h = node.offsetHeight;
    const top = (document.querySelector(BAR)?.getBoundingClientRect().bottom ?? 0) + EDGE;
    const within = (value: number, low: number, high: number) => Math.max(low, Math.min(value, Math.max(low, high)));
    const x = within(box.left, EDGE, window.innerWidth - w - EDGE);
    const y = within(box.top, top, window.innerHeight - h - EDGE);
    const at: Record<Side, { left: number; top: number } | false> = {
      below: box.bottom + GAP + h <= window.innerHeight - EDGE && { left: x, top: box.bottom + GAP },
      above: box.top - GAP - h >= top && { left: x, top: box.top - GAP - h },
      left: box.left - GAP - w >= EDGE && { left: box.left - GAP - w, top: y },
      right: box.right + GAP + w <= window.innerWidth - EDGE && { left: box.right + GAP, top: y },
    };
    const side = step.sides.find((each) => at[each]);
    const where = (side && at[side]) || { left: x, top: within(box.bottom - h - GAP, top, window.innerHeight - h - EDGE) };
    node.style.left = `${Math.round(where.left)}px`;
    node.style.top = `${Math.round(where.top)}px`;
    node.dataset.side = side ?? "over";
  }, [box, n, ready, step.sides]);

  const shown = box !== null && found === n && ready;
  useEffect(() => {
    if (shown) card.current?.querySelector<HTMLElement>(".tour__next")?.focus({ preventScroll: true });
  }, [n, shown]);

  // Escape leaves the tour. ← and → move through it while the card has focus; elsewhere every key
  // is the page's own, so the arrows can be tried on the paper while the card is up.
  useEffect(() => {
    const key = (event: KeyboardEvent) => {
      if (event.metaKey || event.ctrlKey || event.altKey) return;
      if (event.key === "Escape") {
        end();
      } else if ((event.key === "ArrowRight" || event.key === "ArrowLeft") && card.current?.contains(document.activeElement) && event.target !== window) {
        move(event.key === "ArrowRight" ? 1 : -1);
      } else return;
      event.preventDefault();
      event.stopPropagation();
    };
    window.addEventListener("keydown", key, true);
    return () => window.removeEventListener("keydown", key, true);
  });

  if (!box) return null;
  return (
    <>
      <div className="tour-ring" aria-hidden="true" data-travel={travel ? "" : undefined} style={{ left: box.left - 5, top: box.top - 5, width: box.width + 10, height: box.height + 10 }}>
        <span key={found} className="tour-ring__pulse" />
      </div>
      {/* Not a dialog element: the page's keys stay live under it. */}
      <div ref={card} className="tour" role="dialog" aria-modal="false" aria-labelledby="tour-title" data-waiting={shown ? undefined : ""}>
        <p className="tour__dots" role="img" aria-label={`Step ${n + 1} of ${STEPS.length}`}>
          {STEPS.map((each, index) => (
            <span key={each.title} data-on={index === n ? "" : undefined} data-done={index < n ? "" : undefined} />
          ))}
        </p>
        <h2 id="tour-title" className="tour__title">{step.title}</h2>
        <div className="tour__body">{step.body}</div>
        <p className="tour__yours"><span className="tour__try">Try it</span> {step.yours}</p>
        <p className="tour__foot">
          <button type="button" className="tour__skip" onClick={end}>Skip</button>
          {n > 0 && <button type="button" className="tour__back" onClick={() => move(-1)}>Back</button>}
          <button type="button" className="tour__next" onClick={() => move(1)}>{n + 1 === STEPS.length ? "Done" : "Next"}</button>
        </p>
      </div>
    </>
  );
}
