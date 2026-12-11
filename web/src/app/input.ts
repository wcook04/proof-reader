// When the reader last pressed a key or a pointer, so a control can tell its own change from one
// the page made by itself (adapted from Lean Exposition's site/src/app/readerInput.ts).

let last = 0;
if (typeof window !== "undefined") {
  const mark = () => {
    last = performance.now();
  };
  window.addEventListener("pointerdown", mark, true);
  window.addEventListener("keydown", mark, true);
}

/** Milliseconds since the reader's last key or pointer press. */
export const sinceInput = (): number => performance.now() - last;
