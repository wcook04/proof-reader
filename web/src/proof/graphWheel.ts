/** Both graph canvases use the same wheel gestures; each keeps its own camera bounds. */
export function graphWheel(event: WheelEvent, canvas: HTMLElement): { zoom: number } | { panX: number } {
  // Firefox can expose different delta units depending on whether deltaMode was read first.
  const mode = event.deltaMode;
  const { deltaX, deltaY, shiftKey, ctrlKey, metaKey } = event;
  const pinch = ctrlKey || metaKey;
  if (deltaY && (pinch || (!shiftKey && Math.abs(deltaY) >= Math.abs(deltaX)))) {
    // One mouse detent (about 100 px) zooms by roughly 16%. Trackpad fractions accumulate smoothly.
    const gain = mode === 1 ? 0.05 : mode === 2 ? 1 : 0.0022;
    return { zoom: 2 ** (-deltaY * gain * (pinch ? 3.2 : 1)) };
  }
  const unit = mode === 1 ? 16 : mode === 2 ? canvas.clientWidth : 1;
  return { panX: -(deltaX || (shiftKey ? deltaY : 0)) * unit };
}

/**
 * A trackpad keeps sending wheel events for a second or two after the fingers lift (macOS momentum),
 * with sizes that fall away steadily. A map that zooms on the wheel would keep zooming through that
 * tail, long after the reader stopped. The gate lets the reader's own movement through and drops the
 * tail: once a fast gesture's events have fallen three times in a row to below 60% of its peak, the
 * rest of it is ignored, until a pause (150 ms) or a clear rise (fingers back on the pad).
 * Pinches (ctrlKey) have no momentum and always pass.
 */
export function wheelGate(): (event: WheelEvent) => boolean {
  let lastT = -Infinity, last = 0, peak = 0, falls = 0, tail = false;
  return (event) => {
    const unit = event.deltaMode === 1 ? 16 : event.deltaMode === 2 ? 400 : 1;
    const size = (Math.abs(event.deltaX) + Math.abs(event.deltaY)) * unit;
    const t = event.timeStamp || performance.now();
    const gap = t - lastT;
    lastT = t;
    if (event.ctrlKey || event.metaKey || gap > 150 || (tail && size > last * 1.3 + 2)) {
      peak = size; falls = 0; tail = false; last = size;
      return true;
    }
    if (tail) { last = size; return false; }
    falls = size <= last ? falls + 1 : 0;
    peak = Math.max(peak, size);
    last = size;
    if (falls >= 3 && peak >= 20 && size < peak * 0.6) { tail = true; return false; }
    return true;
  };
}
