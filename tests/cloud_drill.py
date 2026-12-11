#!/usr/bin/env python3
"""Going into the whole-proof cloud and back out again, level by level.

Opens the Map on a running reader and, at 1440x900 and 2560x1440, light and dark:

  1. clicks a cloud's hull (a point inside it, away from any name) at every level, from the
     whole proof down to a cloud with no sub-clouds, and checks the trail names exactly the
     clouds passed through;
  2. at that leaf, clicks a declaration and checks the card opens;
  3. presses Esc back to the whole proof, checking the trail loses one cloud per press;
  4. goes in two levels, then zooms out with the wheel, checking each level is left one at a
     time and only after the camera has gone out past the focused cloud;
  5. zooms in with the wheel over a family, checking it is entered;
  6. moves with the arrow keys and goes in with Enter;
  7. hovers a cloud, checking its name and size show and the hover repaint keeps to a frame;
  8. opens a declaration from the Reader and from the search, checking the trail ends at its leaf;
and at every step counts names that overlap each other or cross the map's edge (the rule of
tests/cloud_labels.py) and, wherever a declaration is selected, dashed arrows to other clouds
that run through a name. Every count must be 0. Shots of each step go to --shots.

    cd web && npx vite --port 5184 &
    python tests/cloud_drill.py [--url http://localhost:5184/] [--shots DIR]

Needs Playwright for Python.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from playwright.sync_api import Page, sync_playwright

SLUG = "adriazola-arithmetic-criterion"
SIZES = [(1440, 900), (2560, 1440)]

# The same overlap and edge count as tests/cloud_labels.py.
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

# Dashed arrows to other clouds (as the map drew them, in map pixels) that run through a name on
# the map other than the arrow's own count.
CROSS = """() => {
  const el = document.querySelector('.cloud');
  const box = el.getBoundingClientRect();
  const arrows = el.__arrows || [];
  const names = [...document.querySelectorAll('.cl-label.is-on')]
    .filter((e) => parseFloat(getComputedStyle(e).opacity) > 0.01)
    .map((e) => { const r = e.getBoundingClientRect(); return { text: e.innerText.replace(/\\n/g, ' '), x0: r.left - box.left, y0: r.top - box.top, x1: r.right - box.left, y1: r.bottom - box.top }; });
  const meets = (x0, y0, x1, y1, b) => {
    if (Math.max(x0, x1) < b.x0 || Math.min(x0, x1) > b.x1 || Math.max(y0, y1) < b.y0 || Math.min(y0, y1) > b.y1) return false;
    const ex = x1 - x0, ey = y1 - y0;
    const c = [[b.x0, b.y0], [b.x1, b.y0], [b.x0, b.y1], [b.x1, b.y1]].map(([x, y]) => ex * (y - y0) - ey * (x - x0));
    return !(c.every((v) => v > 0) || c.every((v) => v < 0));
  };
  const hits = [];
  for (const a of arrows) {
    for (const n of names) {
      if (n.text === a.text) continue;
      for (let q = 2; q < a.pts.length; q += 2) {
        if (meets(a.pts[q - 2], a.pts[q - 1], a.pts[q], a.pts[q + 1], n)) { hits.push([a.text, n.text]); break; }
      }
    }
  }
  return { arrows: arrows.length, hits };
}"""

# The region tree as the map reads it: quiet regions fold into their parent.
TREE = """async (slug) => {
  if (!window.__cloudTree) {
    // The same file the map loaded (read again if it is being rewritten at that moment).
    const url = performance.getEntriesByType('resource').map((e) => e.name).find((u) => u.includes(`/${slug}/cloud.json`))
      || new URL(`papers/${slug}/cloud.json`, location.href).href;
    let d = null;
    for (let tries = 0; !d && tries < 8; tries++) {
      try { d = await (await fetch(url, { cache: 'no-store' })).json(); } catch (e) { await new Promise((r) => setTimeout(r, 500)); }
    }
    const R = d.regions;
    const named = R.map((_, i) => { let q = i; while (q > 0 && R[q].quiet) q = R[q].parent; return Math.max(0, q); });
    const kids = R.map(() => []);
    R.forEach((r, i) => { if (r.parent >= 0 && !r.quiet && r.n > 0) kids[r.parent].push(i); });
    // As the map does: a cloud nearly all one sub-cloud is passed through, both ways.
    const through = (r) => {
      while (r !== 0 && kids[r].length === 1 && R[kids[r][0]].n >= 0.85 * R[r].n) r = kids[r][0];
      return r;
    };
    const parentOf = (r) => {
      let p = named[Math.max(0, R[r].parent)];
      while (p > 0 && through(p) !== p) p = named[Math.max(0, R[p].parent)];
      return p;
    };
    window.__cloudTree = { d, named, kids, through, parentOf };
  }
  return true;
}"""

STATE = """() => {
  const el = document.querySelector('.cloud');
  const shortTrail = [...document.querySelectorAll('.cloud__trail li')].map((li) => li.textContent.trim());
  return {
    shortTrail,
    level: +el.dataset.level,
    leaf: el.hasAttribute('data-leaf'),
    // A long trail is shortened to its ends; the "…" names the levels it hides.
    trail: [...document.querySelectorAll('.cloud__trail li')].flatMap((li) => {
      const more = li.querySelector('.cloud__trail-more');
      return more ? more.title.split(' › ') : [li.textContent.trim()];
    }),
    trailHeight: document.querySelector('.cloud__trail ol').getBoundingClientRect().height,
    card: !!document.querySelector('.cloud__card'),
    k: el.__zoom.k,
  };
}"""

# The labels of the regions from the whole proof down to r.
CHAIN = """(r) => {
  const { d, named } = window.__cloudTree;
  const out = [];
  for (let q = r; q >= 0; q = d.regions[q].parent) if (named[q] === q) out.unshift(d.regions[q].label);
  return out;
}"""

# A screen point on a sub-cloud of the focus, away from names, chrome and numbered results: the
# point of the largest sub-cloud nearest its middle whose spot on screen is open map.
POINT_IN = """([level, pick]) => {
  const { d, kids } = window.__cloudTree;
  const el = document.querySelector('.cloud');
  const box = el.getBoundingClientRect();
  const t = el.__zoom;
  const list = kids[level].slice().sort((a, b) => d.regions[b].n - d.regions[a].n);
  if (!list.length) return null;
  const c = pick === 'largest' ? list[0] : list[Math.min(list.length - 1, 1)];
  const chainHas = (g, r) => { for (let q = g; q >= 0; q = d.regions[q].parent) if (q === r) return true; return false; };
  const results = new Set(Object.keys(d.nodes.result).map(Number));
  const [bx0, by0, bx1, by1] = d.regions[c].box;
  const cx = (bx0 + bx1) / 2, cy = (by0 + by1) / 2;
  const cand = [];
  for (let i = 0; i < d.nodes.x.length; i++) {
    if (results.has(i) || !chainHas(d.nodes.group[i], c)) continue;
    cand.push([Math.hypot(d.nodes.x[i] - cx, d.nodes.y[i] - cy), i]);
  }
  cand.sort((a, b) => a[0] - b[0]);
  for (const [, i] of cand) {
    const x = box.left + d.nodes.x[i] * t.k + t.x + 3, y = box.top + d.nodes.y[i] * t.k + t.y + 3;
    if (x < box.left + 40 || x > box.right - 40 || y < box.top + 90 || y > box.bottom - 130) continue;
    const hit = document.elementFromPoint(x, y);
    if (!hit || hit.closest('.cl-label, [data-cl-chrome], .cl-tip')) continue;
    return { region: c, label: d.regions[c].label, x, y };
  }
  return null;
}"""

# A declaration at the focused leaf: the screen point of one whose name is not over it.
DECL_IN = """(level) => {
  const { d } = window.__cloudTree;
  const el = document.querySelector('.cloud');
  const box = el.getBoundingClientRect();
  const t = el.__zoom;
  for (let i = 0; i < d.nodes.x.length; i++) {
    let inside = false;
    for (let q = d.nodes.group[i]; q >= 0; q = d.regions[q].parent) if (q === level) inside = true;
    if (!inside) continue;
    const x = box.left + d.nodes.x[i] * t.k + t.x, y = box.top + d.nodes.y[i] * t.k + t.y;
    if (x < box.left + 40 || x > box.right - 420 || y < box.top + 90 || y > box.bottom - 130) continue;
    const hit = document.elementFromPoint(x, y);
    if (!hit || hit.closest('.cl-label, [data-cl-chrome], .cl-tip')) continue;
    return { x, y, name: d.nodes.name[i] };
  }
  return null;
}"""

OPEN_ON = """(args) => {
  const state = { map: true, fromReader: true, focus: args.focus };
  history.pushState(state, '', '#/' + args.slug + '/@map');
  dispatchEvent(new PopStateEvent('popstate', { state }));
}"""

LEAF_OF = """(name) => {
  const { d, named } = window.__cloudTree;
  const i = d.nodes.name.indexOf(name);
  const leaf = d.nodes.leaf ? d.nodes.leaf[i] : d.nodes.group[i];
  return named[leaf];
}"""

# Frame intervals while the pointer sweeps across the clouds.
FRAMES = """() => new Promise((done) => {
  const out = []; let last = performance.now(); let n = 0;
  const tick = (now) => { out.push(now - last); last = now; if (++n < 90) requestAnimationFrame(tick); else done(out); };
  requestAnimationFrame(tick);
})"""


class Run:
    def __init__(self, page: Page, url: str, w: int, h: int, scheme: str, shots: Path | None):
        self.page, self.url, self.w, self.h, self.scheme, self.shots = page, url, w, h, scheme, shots
        self.bad = 0
        self.rows: list[tuple[str, str, int, int, int]] = []
        self.n = 0

    def fail(self, what: str) -> None:
        self.bad += 1
        print(f"FAIL {self.w}x{self.h} {self.scheme}: {what}")

    def state(self) -> dict:
        return self.page.evaluate(STATE)

    def settle(self, ms: int = 1100) -> None:
        self.page.wait_for_timeout(ms)

    def park(self) -> None:
        # Over the search box: no cloud under the pointer.
        self.page.mouse.move(self.w - 60, 86)

    def check(self, view: str, shot: bool = True) -> dict:
        self.park()
        if self.state()["trailHeight"] > 40:
            self.fail(f"{view}: the trail wraps onto a second line")
        self.page.wait_for_timeout(450)  # names that arrive fade in over 160 ms
        r = self.page.evaluate(COUNT)
        x = self.page.evaluate(CROSS) if self.state()["card"] else {"arrows": 0, "hits": []}
        r["crossings"] = x["hits"]
        n = len(r["overlaps"]) + len(r["cut"]) + len(x["hits"])
        self.bad += n
        self.rows.append((f"{self.w}x{self.h} {self.scheme}", view, r["names"], len(r["overlaps"]), len(r["cut"]), x["arrows"], len(x["hits"])))
        if n:
            print(f"  {self.w}x{self.h} {self.scheme} {view}: {json.dumps(r, ensure_ascii=False)}")
        if shot and self.shots:
            self.n += 1
            slug = "".join(ch if ch.isalnum() else "-" for ch in view.lower()).strip("-")[:60]
            self.page.screenshot(path=str(self.shots / f"{self.w}x{self.h}-{self.scheme}-{self.n:02d}-{slug}.png"))
        return r

    def expect_trail(self, level: int, view: str) -> None:
        want = self.page.evaluate(CHAIN, level)
        s = self.state()
        if s["level"] != level or s["trail"] != want:
            self.fail(f"{view}: trail {s['trail']} at level {s['level']}, wanted {want} at {level}")

    def whole(self) -> None:
        self.page.goto("about:blank")
        self.page.goto(f"{self.url}#/{SLUG}/@map", wait_until="networkidle")
        self.page.wait_for_selector(".cloud canvas")
        self.page.wait_for_function("() => document.querySelector('.cloud')?.__zoom")
        self.page.evaluate(TREE, SLUG)
        self.settle(1500)

    def click_into(self, pick: str = "largest") -> dict | None:
        s = self.state()
        p = self.page.evaluate(POINT_IN, [s["level"], pick])
        if not p:
            return None
        self.page.mouse.click(p["x"], p["y"])
        self.settle()
        return p

    def drill(self) -> list[int]:
        """From the whole proof, click a sub-cloud's hull at every level down to a leaf."""
        levels = [0]
        self.expect_trail(0, "whole proof")
        self.check("whole proof")
        for _ in range(12):
            if self.state()["leaf"]:
                break
            p = self.click_into()
            if not p:
                self.fail(f"no open point on a sub-cloud at level {levels[-1]}")
                break
            s = self.state()
            want = self.page.evaluate("(r) => window.__cloudTree.through(r)", p["region"])
            if s["level"] != want:
                self.fail(f"clicked {p['label']}'s hull but the focus is {s['level']}, wanted {want}")
                break
            levels.append(s["level"])
            self.expect_trail(s["level"], f"into {p['label']}")
            self.check(f"into {p['label']}")
        if not self.state()["leaf"]:
            self.fail("never reached a cloud with no sub-clouds")
        return levels

    def run(self) -> None:
        page = self.page
        # 1-2. Down to a leaf, then a declaration there.
        self.whole()
        levels = self.drill()
        d = page.evaluate(DECL_IN, levels[-1])
        if d:
            page.mouse.click(d["x"], d["y"])
            self.settle(900)
            if not self.state()["card"]:
                self.fail(f"clicking {d['name']} at the leaf opened no card")
            self.check("a declaration selected at the leaf")
            page.keyboard.press("Escape")
            self.settle(400)
            if self.state()["card"] or self.state()["level"] != levels[-1]:
                self.fail("the first Esc should let go of the declaration and stay at the leaf")
        else:
            self.fail("no open declaration at the leaf")
        # 3. Esc back up, one level per press.
        for want in reversed(levels[:-1]):
            page.keyboard.press("Escape")
            self.settle()
            self.expect_trail(want, f"Esc up to level {want}")
            self.check(f"Esc up to {page.evaluate(CHAIN, want)[-1]}", shot=False)
        # 4. Two levels in, then the wheel out: each level is left alone, past its frame.
        self.click_into()
        self.click_into()
        s = self.state()
        if len(s["trail"]) < 3:
            self.fail(f"two clicks in should give a trail of three, got {s['trail']}")
        page.mouse.move(self.w / 2, self.h / 2)
        start_k, start_level = s["k"], s["level"]
        seen = [s["level"]]
        for _ in range(40):
            page.mouse.wheel(0, 100)
            page.wait_for_timeout(40)
            now = self.state()
            if now["level"] != seen[-1]:
                parent = page.evaluate(CHAIN, page.evaluate("(r) => window.__cloudTree.parentOf(r)", seen[-1]))
                if now["trail"] != parent:
                    self.fail(f"wheel out from {seen[-1]} gave trail {now['trail']}, wanted {parent}")
                if len(seen) == 1 and now["k"] > start_k * 0.75:
                    self.fail(f"left level {start_level} at k {now['k']:.3g}, before going out past its frame ({start_k:.3g})")
                seen.append(now["level"])
                if now["level"] == 0:
                    break
        ups = 0
        r = s["level"]
        while r != 0:
            r = page.evaluate("(r) => window.__cloudTree.parentOf(r)", r)
            ups += 1
        if seen[-1] != 0 or len(seen) != ups + 1:
            self.fail(f"wheel out passed levels {seen}, wanted one per level from a trail of {len(s['trail'])}")
        self.page.wait_for_timeout(300)
        self.check("after the wheel out", shot=True)
        # 5. The wheel in over a family enters it.
        self.whole()
        p = page.evaluate(POINT_IN, [0, "largest"])
        page.mouse.move(p["x"], p["y"])
        entered = None
        for _ in range(30):
            page.mouse.wheel(0, -100)
            page.wait_for_timeout(40)
            if self.state()["level"] != 0:
                entered = self.state()["level"]
                break
        if entered != page.evaluate("(r) => window.__cloudTree.through(r)", p["region"]):
            self.fail(f"the wheel in over {p['label']} entered {entered}")
        else:
            self.expect_trail(entered, "wheel in")
            self.settle(300)
            self.check(f"wheel in to {p['label']}")
        # 6. Arrows and Enter.
        self.whole()
        page.keyboard.press("ArrowRight")
        page.wait_for_timeout(200)
        page.keyboard.press("ArrowLeft")
        page.wait_for_timeout(200)
        hot = page.evaluate("() => document.querySelector('.cl-label.is-hot .cl-label__t')?.textContent || document.querySelector('.cl-tip--cloud.is-on .cl-tip__t')?.textContent || null")
        if not hot:
            self.fail("the arrow keys marked no cloud")
        page.keyboard.press("Enter")
        self.settle()
        s = self.state()
        if s["level"] == 0 or s["trail"][-1] != hot:
            self.fail(f"Enter on {hot} gave trail {s['trail']}")
        page.keyboard.press("0")
        self.settle()
        if self.state()["level"] != 0:
            self.fail("0 did not return to the whole proof")
        # 7. Hover: the cloud's name and size, and the repaint keeps to a frame.
        p = page.evaluate(POINT_IN, [0, "second"])
        page.mouse.move(p["x"], p["y"])
        page.wait_for_timeout(250)
        shown = page.evaluate("() => [document.querySelector('.cl-label.is-hot')?.innerText || '', document.querySelector('.cl-tip--cloud.is-on')?.innerText || '']")
        if p["label"] not in " ".join(shown):
            self.fail(f"hovering {p['label']} showed {shown}")
        frames = page.evaluate_handle(FRAMES)
        for q in range(90):
            page.mouse.move(self.w * (0.2 + 0.6 * q / 90), self.h * (0.35 + 0.3 * ((q * 7) % 13) / 13))
        frames = frames.json_value()
        frames.sort()
        p95 = frames[int(len(frames) * 0.95)]
        print(f"     {self.w}x{self.h} {self.scheme} hover sweep: median frame {frames[len(frames) // 2]:.1f} ms, p95 {p95:.1f} ms")
        if p95 > 34:
            self.fail(f"hover repaint p95 frame {p95:.1f} ms")
        # 8. From the Reader and from the search: the declaration's leaf, its ancestors in the trail.
        for name in ("JustRH.exponential_tail_right", "Real.exp_neg"):
            page.goto("about:blank")
            page.goto(f"{self.url}#/{SLUG}", wait_until="networkidle")
            page.wait_for_timeout(800)
            page.evaluate(OPEN_ON, {"focus": name, "slug": SLUG})
            page.wait_for_selector(".cloud canvas")
            page.evaluate(TREE, SLUG)
            self.settle(2600)
            leaf = page.evaluate(LEAF_OF, name)
            self.expect_trail(leaf, f"opened on {name}")
            if not self.state()["card"]:
                self.fail(f"opened on {name} without its card")
            self.check(f"opened on {name}")
        self.whole()
        page.keyboard.press("/")
        page.keyboard.type("exp_neg")
        page.wait_for_timeout(300)
        page.keyboard.press("Enter")
        self.settle(1400)
        s = self.state()
        if not s["card"] or not s["leaf"] or len(s["trail"]) < 2:
            self.fail(f"a search hit should open its leaf with the card, got {s}")
        self.check("search hit")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--url", default="http://localhost:5184/")
    ap.add_argument("--shots", default="")
    args = ap.parse_args()
    shots = Path(args.shots) if args.shots else None
    if shots:
        shots.mkdir(parents=True, exist_ok=True)
    bad = 0
    rows = []
    with sync_playwright() as p:
        browser = p.chromium.launch()
        for w, h in SIZES:
            for scheme in ("light", "dark"):
                page = browser.new_context(viewport={"width": w, "height": h}, color_scheme=scheme).new_page()
                run = Run(page, args.url, w, h, scheme, shots)
                run.run()
                bad += run.bad
                rows += run.rows
                page.context.close()
        browser.close()
    width = max(len(r[1]) for r in rows)
    print(f"{'viewport':<16} {'view':<{width}} names overlaps cut arrows crossings")
    for r in rows:
        print(f"{r[0]:<16} {r[1]:<{width}} {r[2]:>5} {r[3]:>8} {r[4]:>3} {r[5]:>6} {r[6]:>9}")
    crossings = sum(r[6] for r in rows)
    arrows = sum(r[5] for r in rows)
    print(f"{arrows} arrows to other clouds on selected-declaration views; arrow-to-name crossings: {crossings}")
    print(f"{len(rows)} views; failures, overlapping pairs, cut names and crossings in all: {bad}")
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
