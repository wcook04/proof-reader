#!/usr/bin/env python3
"""The whole-proof map must stop the instant wheel or trackpad input stops.

Opens the Map on a running reader and sends bursts of wheel events: a two-finger scroll, a
pinch (ctrlKey), a mouse wheel's notched steps, and a burst sent while the camera is flying
into a region. After each burst it reads the camera 60 ms and 600 ms after the last event; the
two must be equal, and the page itself must not scroll.

    cd web && npm run dev -- --port 5182 &
    python tests/cloud_wheel.py [--url http://localhost:5182/]

Needs Playwright for Python.
"""
from __future__ import annotations

import argparse
import sys

from playwright.sync_api import sync_playwright

CAMERA = "() => { const t = document.querySelector('.cloud').__zoom; return [t.x, t.y, t.k]; }"


def burst(page, dx: float, dy: float, ctrl: bool = False, n: int = 30) -> None:
    if ctrl:
        page.keyboard.down("Control")
    for _ in range(n):
        page.mouse.wheel(dx, dy)
        page.wait_for_timeout(8)
    if ctrl:
        page.keyboard.up("Control")


def settled(page, label: str) -> bool:
    page.wait_for_timeout(60)
    a = page.evaluate(CAMERA)
    page.wait_for_timeout(540)
    b = page.evaluate(CAMERA)
    still = all(abs(p - q) < 1e-6 for p, q in zip(a, b))
    print(f"{'ok  ' if still else 'FAIL'} {label}: {a} then {b}")
    return still


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--url", default="http://localhost:5182/")
    ap.add_argument("--slug", default="adriazola-arithmetic-criterion")
    args = ap.parse_args()
    ok = True
    with sync_playwright() as p:
        browser = p.chromium.launch()
        page = browser.new_page(viewport={"width": 1440, "height": 900})
        page.goto(f"{args.url}#/{args.slug}/@map", wait_until="networkidle")
        page.wait_for_selector(".cloud canvas")
        page.wait_for_timeout(1500)
        page.mouse.move(720, 450)
        start = page.evaluate(CAMERA)
        burst(page, 4, 9)
        moved = page.evaluate(CAMERA) != start
        print(f"{'ok  ' if moved else 'FAIL'} a two-finger scroll moves the camera")
        ok &= moved
        ok &= settled(page, "two-finger scroll")
        burst(page, 0, -6, ctrl=True)
        ok &= settled(page, "pinch")
        burst(page, 0, 100, n=6)
        ok &= settled(page, "mouse wheel")
        page.locator("button", has_text="Whole proof").last.click()
        page.wait_for_timeout(900)
        page.locator(".cl-label", has_text="The auxiliary field").first.click()
        page.wait_for_timeout(120)  # the flight is under way
        page.mouse.move(720, 450)
        burst(page, 0, 5, n=10)
        ok &= settled(page, "a burst during a flight stops the flight")
        scrolled = page.evaluate("() => [window.scrollY, document.scrollingElement.scrollTop]")
        print(f"{'ok  ' if scrolled == [0, 0] else 'FAIL'} the page does not scroll: {scrolled}")
        ok &= scrolled == [0, 0]
        browser.close()
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
