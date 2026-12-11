#!/usr/bin/env python3
"""No name on the whole-proof map may overlap another or be cut by the map's edge.

Opens the Map on a running reader and, for each view, counts the pairs of visible names whose
boxes overlap and the names that cross the edge of the map. The views: the whole proof; the Map
opened from the Reader on Lemma 2.1 (z >= 1), Theorem 6.2, Hypothesis 6.1 and a Mathlib lemma;
and each family entered from the whole proof. Each at 1440x900, 1920x1080 and 2560x1440, light
and dark. Every count must be 0.

    cd web && npx vite --port 5182 &
    python tests/cloud_labels.py [--url http://localhost:5182/]

Needs Playwright for Python.
"""
from __future__ import annotations

import argparse
import json
import sys

from playwright.sync_api import sync_playwright

SLUG = "adriazola-arithmetic-criterion"
FOCI = {
    "Lemma 2.1 (z ≥ 1)": "JustRH.exponential_tail_right",
    "Theorem 6.2": "JustRH.arithmetic_rh",
    "Hypothesis 6.1": "JustRH.OneShiftArithmetic",
    "a Mathlib lemma": "Real.exp_neg",
}
SIZES = [(1440, 900), (1920, 1080), (2560, 1440)]

COUNT = """() => {
  const map = document.querySelector('.cloud').getBoundingClientRect();
  const shown = [...document.querySelectorAll('.cl-label.is-on')]
    .filter((el) => parseFloat(getComputedStyle(el).opacity) > 0.01)
    .map((el) => ({ text: el.innerText.replace(/\\n/g, ' / '), b: el.getBoundingClientRect() }));
  const overlaps = [], cut = [];
  for (let i = 0; i < shown.length; i++) {
    const a = shown[i].b;
    if (a.left < map.left || a.top < map.top || a.right > map.right || a.bottom > map.bottom) cut.push(shown[i].text);
    for (let j = i + 1; j < shown.length; j++) {
      const b = shown[j].b;
      if (a.left < b.right && a.right > b.left && a.top < b.bottom && a.bottom > b.top) overlaps.push([shown[i].text, shown[j].text]);
    }
  }
  return { names: shown.length, overlaps, cut };
}"""

OPEN_ON = """(args) => {
  const state = { map: true, fromReader: true, focus: args.focus };
  history.pushState(state, '', '#/' + args.slug + '/@map');
  dispatchEvent(new PopStateEvent('popstate', { state }));
}"""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--url", default="http://localhost:5182/")
    args = ap.parse_args()
    bad = 0
    rows = []
    with sync_playwright() as p:
        browser = p.chromium.launch()
        for w, h in SIZES:
            for scheme in ("light", "dark"):
                page = browser.new_context(viewport={"width": w, "height": h}, color_scheme=scheme).new_page()

                def check(view: str) -> None:
                    nonlocal bad
                    page.mouse.move(w - 2, h // 2)
                    page.wait_for_timeout(450)  # names that arrive fade in over 160 ms
                    r = page.evaluate(COUNT)
                    n = len(r["overlaps"]) + len(r["cut"])
                    bad += n
                    rows.append((f"{w}x{h} {scheme}", view, r["names"], len(r["overlaps"]), len(r["cut"])))
                    if n:
                        print(f"  {w}x{h} {scheme} {view}: {json.dumps(r, ensure_ascii=False)}")

                def whole() -> None:
                    page.goto("about:blank")
                    page.goto(f"{args.url}#/{SLUG}/@map", wait_until="networkidle")
                    page.wait_for_selector(".cloud canvas")
                    page.wait_for_timeout(1500)

                whole()
                check("whole proof")
                families = page.evaluate("() => [...document.querySelectorAll('.cl-label--region.cl-tier-a.is-on .cl-label__t')].map((e) => e.textContent)")
                for fam in families:
                    whole()
                    page.locator(".cl-label--region.is-on", has_text=fam).first.click()
                    page.wait_for_timeout(1600)
                    check(f"entered {fam}")
                for label, name in FOCI.items():
                    page.goto("about:blank")
                    page.goto(f"{args.url}#/{SLUG}", wait_until="networkidle")
                    page.wait_for_timeout(800)
                    page.evaluate(OPEN_ON, {"focus": name, "slug": SLUG})
                    page.wait_for_selector(".cloud canvas")
                    page.wait_for_timeout(2600)
                    check(f"opened on {label}")
                page.context.close()
        browser.close()
    width = max(len(r[1]) for r in rows)
    print(f"{'viewport':<16} {'view':<{width}} names overlaps cut")
    for r in rows:
        print(f"{r[0]:<16} {r[1]:<{width}} {r[2]:>5} {r[3]:>8} {r[4]:>3}")
    print(f"{len(rows)} views; overlapping pairs and cut names in all: {bad}")
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
