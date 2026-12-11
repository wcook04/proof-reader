# Backend for An Arithmetic Criterion for the Riemann Hypothesis

This edition pairs Jimmie Adriazola’s 29-page preprint with selected declarations
from JustRH-Lean. The backend is a static build. It resolves locations and checks
links before writing JSON and copying the PDF. A separate reader can use those
files as its source of record.

## Source and build

| Stage | Files and responsibilities |
| --- | --- |
| Published sources | The [original PDF](paper.pdf) and [Lean project](lean/) are preserved byte for byte. [`paper.toml`](paper.toml) records the source URLs, attribution and Lean line-link template. |
| Source intake | [`prepare.py`](prepare.py) reads the PDF at paper revision `e6117e63` and Lean at `a2961ca2`. It checks the PDF hash and uses Lean Exposition’s source index to produce [`generated/lean.json`](generated/lean.json), including module hashes and the author’s audit record. |
| Reader annotations | [`links.json`](links.json) supplies exact PDF quotes, passage-to-Lean ties, short titles, statement comparisons, manuscript relationships and bibliography text. |
| Validation and output | [`tools/paper.py`](../../tools/paper.py) checks the quotes, PDF destinations, citation positions, Lean ranges and written name locations. It builds the files below in `web/public/papers/adriazola-arithmetic-criterion/`. A site build copies them into `web/dist/papers/`. |

With Python 3.11 or newer, Poppler and `pypdf` installed, run these commands
from the Proof Reader root using the prepared paper folder.

```sh
python3 tools/paper.py check adriazola-arithmetic-criterion
python3 tools/paper.py build adriazola-arithmetic-criterion
```

To reproduce the prepared inputs from Git, see the
[source-intake instructions](README.md#rebuild). The
[paper-folder reference](../../docs/paper-folder.md) covers the shared authoring
formats and the [TypeScript types](../../web/src/app/edition.ts) describe the
built data.

## Files a reader receives

| File | Data in this edition |
| --- | --- |
| `edition.json` | Source hash, page sizes, four claims, 97 anchored passages, 82 selected Lean declarations, and 15 statement comparisons. The manuscript argument has 34 nodes, 43 links and one open premise. The index has 88 numbered PDF items, 56 with a direct or related Lean passage. The bibliography has 15 entries with printed titles, text, page locations and the web links embedded in the entries. |
| `source.json` | The text of 24 selected Lean modules, printed Lean-name mentions, 280 written Lean references across 172 declaration-to-declaration links, 205 PDF cross-references to numbered items and 35 in-text bibliography citations. This payload can load when the reader needs the original source and occurrence locations. |
| `paper.pdf` | The pinned publication PDF. Page numbers in the JSON are one-based PDF page numbers. Coordinates are in PDF points from the top-left. A destination `point` locates a jump, a `label_rect` locates the printed number, and an occurrence `rect` locates the original link on the page where it is cited. |

### Joining the records

- A paper-to-Lean tie starts at `passages[].id`. It supplies the quote, page,
  rectangles and Lean declaration IDs, with an optional exact source range.
  A Lean declaration supplies its readable title, module path and source range.
  That path is the key in `source.json.files`.
- Each `pdf_references[].target` joins to `numbered_index[].id`. For example,
  `equation.6.2` opens Equation (6.2) and can continue through the
  `excess-inequality` passage to line 34 of `JustRH.MeshPoint`.
  `theorem.6.2` is a separate destination on the same PDF page and opens
  `JustRH.arithmetic_rh` at lines 309–310. Use the full destination ID as the
  key and the printed label for readers.
- Each `pdf_citations[].target` joins to `bibliography[].id`. For example,
  `cite.justrh-lean` opens reference [4], whose web links lead to the project
  and to its pinned revision. These occurrence lists come from links embedded
  in the PDF. The paper can also mention an item in unlinked text.
- The declaration containing a Lean reference is the key in
  `source.json.references`. A reference has a target declaration name,
  written spelling, one-based line and zero-based UTF-16 columns with an
  exclusive end. It records whether the name appeared in the statement or
  proof. In `JustRH.arithmetic_rh`, `OneShiftArithmetic` is named on line 309
  and two proof calls are named on line 310.

### What the evidence establishes

The manuscript links are editorial readings of the preprint. They run from
the passage using an ingredient to the passage supplying it. Each edge has
its own evidence passage and explanation. `supports` records a proof step,
`assumes` records a premise, and `cites` records a citation or proposed route.
For example, the theorem assumes Hypothesis 6.1, which the edition marks open.
The accounting section is cited for a proposed route to the required bound.

The Lean declaration links record selected names written in the pinned
source. Statement and proof uses have separate fields. The edition’s
`lean.provenance.kind` is `source-read`. Its
`lean.provenance.author_audit` records the author’s reported successful run
and names the 15 declarations in the audit checker. The comparison on each
declaration is an editorial judgment about the corresponding paper
statement. The current edition has an empty `checks` list and a
`null` Comparator record.
[Author’s audit report](https://github.com/jimjamzola/JustRH-Lean/blob/26e78e0b038dcfb125c465336bfe5c510957d160/reproducibility/REPRODUCIBILITY.md)

Figure 11 is Adriazola’s own dominator-tree illustration. The backend’s
`figure.11` record links its caption to the `figure-portal` passage and
`JustRH.OneShiftArithmetic`. That is the premise marked by the portal. The
manuscript argument and selected Lean names have their own data and scope.
[Original Figure 11](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/blob/e6117e63b2b08c14dfad9c31aa9a39a539aeaa68/Paper_1_Arithmetic_Criterion/figures/lean_graph.png)

## Existing reader assets that fit

The same backend can serve a reader with its own visual identity. The matches
below describe what a component already does and how much data translation it
would take to use it with this edition.

| Existing asset | What it does | Fit for this edition |
| --- | --- | --- |
| **Proof Reader PDF pane and Lean pane** | Renders the original PDF, follows passage rectangles and opens the corresponding Lean range. | Direct fit for the current PDF, passages and declarations. The PDF coordinate handling also fits the new reference locations. Exposing those references would involve handing the pane their target records. [PDF pane](../../web/src/paper/PdfPane.tsx) · [Lean pane](../../web/src/proof/LeanPage.tsx) |
| **Proof Reader focus graph and Lean Exposition map** | The focus graph draws neighbors of a selected declaration. The wider map supports following prerequisites through more of the project. | The selected Lean graph already has the right forward and reverse links. A manuscript graph can use the same rendering ideas with passage IDs and its own edge relations. The existing whole-map adapter assigns ordinary declarations `kernel_checked`, so reuse that renderer with an adapter that preserves this edition’s `source-read` evidence. [Focus graph](../../web/src/proof/FocusGraph.tsx) · [Local adapter](../../web/src/model/fromEdition.ts) · [Lean Exposition map](https://github.com/wcook04/lean-exposition/blob/main/site/src/map/canvas/SimplifiedMap.tsx) |
| **RH Reader v2 source viewer** | Makes written Lean identifiers clickable and opens their declarations while retaining the cited range. | Its line and column renderer is a close fit. Adriazola’s occurrences are grouped by declaration, so an adapter would group them by module and line for a viewer that consumes whole files. Keep the recorded statement/proof part and pinned location. [Source viewer](https://raw.githubusercontent.com/wcook04/riemann-hypothesis-reader-v2/7de3486482bde82d4877951e55cb8d8ebf005016/web/src/lean/LeanSource.tsx) · [Data lineage](https://github.com/wcook04/riemann-hypothesis-reader-v2/blob/7de3486482bde82d4877951e55cb8d8ebf005016/docs/backend-lineage.md) |
| **RH Reader v2 reference inset and Physlib citation details** | RH v2 opens a numbered target in place. Physlib opens what a citation refers to while retaining the surrounding paragraph. | The bibliography can supply a title, printed entry and links for a small preview. Numbered results can supply their title, PDF destination and Lean tie where present. The inset code expects HTML targets from its own reading edition. For mathematical displays here, the original PDF is the source for the typeset target. [RH reference inset](https://github.com/wcook04/riemann-hypothesis-reader-v2/blob/7de3486482bde82d4877951e55cb8d8ebf005016/web/src/references/RefInset.tsx) · [Physlib citations](../../web/src/api/PhyslibMap.tsx) |
| **Proof Reader statement sheets and the Quantum reader’s comparisons** | Bring the paper statement, corresponding Lean and the comparison together. | The four statement sheets and existing declaration comparisons support this pattern. Use the audit link for the author’s reported run and the comparison text for what the two statements say. [Statement sheet](../../web/src/paper/StatementSheet.tsx) · [Quantum reader](https://wcook04.github.io/library/quantum-programs/) |

An initial integration can be tested on one chain through the data. Follow
Theorem 6.2 to its Lean declaration, open the premise from the written
`OneShiftArithmetic` token and return to Hypothesis 6.1 in the PDF. Then open
reference [4] from an in-text citation. This exercises passage anchors,
the exact Lean token, the open premise and an original citation.

## Labelled Lean graph

`portal.json` is Figure 11 with names: the whole JustRH-Lean proof drawn as
its dominator tree, built for `web/src/portal/PortalGraph.tsx`. It is written
by `python3 tools/paper.py build adriazola-arithmetic-criterion` beside
`edition.json`, from two committed inputs in [`portal/`](portal/):

| File | What it holds |
| --- | --- |
| [`portal/graph.json`](portal/graph.json) | Every declaration of the author's 41 modules and of the 294 modules rebuilt from the Alpöge–Claude archive, the Mathlib theorems and lemmas they name, and the uses between them. Written by [`portal/extract.py`](portal/extract.py). |
| [`portal/labels.json`](portal/labels.json) | Plain names for 16 major branches, 14 module titles and 3 split results, each with the paper passage, module header or archive module its words come from, and the paper's own counts. |

**Root.** [`tools/portal_graph.py`](../../tools/portal_graph.py) joins
`graph.json` to the edition. The 13 numbered results the paper checks in Lean
are proved by 15 declarations, the ones `numbered_index` links directly:
Lemma 2.1 has one declaration for z ≤ 1 and one for z ≥ 1, and the last
sentence of Lemma 2.3, that r/(σ − 1) tends to 1, has its own. Those 15
declarations, Theorem 6.2 (`JustRH.arithmetic_rh`) among them, hang from one
added root that is not a Lean declaration, as in the paper's description of
Figure 11 ("from the numbered results"). Theorem 6.2 alone reaches fewer
declarations. Hypothesis 6.1, `JustRH.OneShiftArithmetic`, is the open premise
and is drawn as the ring. The printed labels carry the split as a suffix, for
example "Lemma 2.1 (z ≤ 1)"; the build fails if two declarations would carry
the same printed label, or if a label carries TeX, a Lean identifier or a
reference to the author's longer manuscript.

`portal_graph.py` computes immediate dominators by the Cooper–Harvey–Kennedy
iteration, lays out the tree radially and places it so the heaviest branch
points up and to the right, as in the figure. Every use that is not a tree
edge is bundled along the tree path between its ends in the browser. The
labels have levels: numbered results and branch names at the overview, then
module headers, plain titles from the edition, and finally Lean names.

**Counts.** The extractor runs the author's own declaration indexer and name
resolver, `index_decls.py` and `build_graph.py` from
[RH-Alpoge-Reconstruction](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/tree/e6117e63b2b08c14dfad9c31aa9a39a539aeaa68/audit/closure_reports/Final_Internal_Cleanup/scripts)
at `e6117e63`, unchanged except for the path of their privacy list, over one
source tree holding the author's modules, the rebuilt modules and Mathlib. It
keeps the exact edges and leaves out the resolver's dot-notation guesses.
From the 15 declarations the drawing reaches 517 declarations in the author's
modules and 1,550 in the rebuilt modules, 2,067 in all, the paper's counts
exactly, and 1,618 Mathlib theorems and lemmas, where the paper says 1,615.
The same scripts at the same revisions give 1,618; the three extra names have
not been traced, and the page's caption says so. The drawing has 16,269 uses
(2,046 tree edges and 14,223 bundled uses). An earlier extractor built on Lean
Exposition's source index gave 520, 1,455 and 1,636 and was replaced, because
counts that disagree with the paper without a reason would mislead its readers.

**Provenance.** The uses are `source-read`. They come from the names written
in the pinned Lean source. Lean was not run. Names reached through notation,
tactics such as `simp` or elaboration are absent, and a shadowed name can
appear as a use. Mathlib's definitions are left out, as in the figure (306
Mathlib definitions named by the proof). `graph.json.provenance` records the
pins below, the scripts' SHA-256 hashes and the resolver's own report.

To regenerate `graph.json`, fill `.cache/` (ignored by Git) and run the
extractor with Python 3.11 or newer and numpy.

```sh
cd papers/adriazola-arithmetic-criterion
mkdir -p .cache/justrh/scripts .cache/adriazola-scripts-e6117e63
for f in prepare_upstream.py upstream.json SmoothWeightGeneral.lean.in; do
  gh api "repos/jimjamzola/JustRH-Lean/contents/scripts/$f?ref=a2961ca27047a5af607afc42a85296b28f3496ce" \
    --jq .content | base64 -d > .cache/justrh/scripts/$f
done
for f in index_decls.py build_graph.py; do
  gh api "repos/jimjamzola/RH-Alpoge-Reconstruction/contents/audit/closure_reports/Final_Internal_Cleanup/scripts/$f?ref=e6117e63b2b08c14dfad9c31aa9a39a539aeaa68" \
    --jq .content | base64 -d > .cache/adriazola-scripts-e6117e63/$f
done
python3 .cache/justrh/scripts/prepare_upstream.py   # fetches riemann-hypothesis@40e56bab, checks every hash
mkdir -p .cache/mathlib-0c200c9b && git -C /path/to/mathlib4 archive \
  0c200c9b54fe785fbaeea52be8f47c60245788bc Mathlib Mathlib.lean | tar -x -C .cache/mathlib-0c200c9b
python3 portal/extract.py
```

The rebuilt modules are checked against `upstream.json` (SHA-256
`fc4e0a8e…`) and the two scripts against pinned hashes. The Mathlib tree at
`0c200c9b`, the `lake-manifest.json` revision, has 8,744 files, and its
content hash is recorded. `tests/test_portal_graph.py` recomputes the counts,
citations and subtree sizes from `graph.json`, samples the dominator property,
checks that each colour class matches its module's source, that the project
counts are the paper's and any other difference is stated in the caption, and
that every printed label is unique and free of source markup.

## The whole-proof map

The Map view (`web/src/cloud/`) draws every declaration of `portal.json` as
one point: 517 in the author's modules, 1,550 rebuilt from the Alpöge–Claude
archive and 1,618 Mathlib results, 3,685 in all, with all 16,269 uses that
`portal/graph.json` records among them. `tools/cloud_map.py` builds
`cloud.json` beside `portal.json` in the same `paper.py build`; the browser
lays out nothing.

**Regions.** A point belongs to the numbered result whose dominator-tree
branch holds it, so a coloured point is reached from the numbered results
only through that result; a grey point is reached through several and sits
in "Shared by several results". Below the results, points are grouped by
author module, by the curated archive branches of `portal/labels.json`, by
archive folder and by top-level Mathlib folder. `cloud/regions.json` holds
the plain names of the archive folders, the Mathlib folders and the two
author modules whose header gives no title. Chains of single parts are
collapsed. Each region is drawn as a soft field (the convex hull of its
points with a wide round border), named by zoom level.

**Layout.** Nested disc packing by region, then a global compaction of the
discs toward a landscape centre, then a force pass on the points with grid
collision, springs along uses and a soft wall around each group. It is
deterministic and stdlib-only, and takes about three seconds.

**Chains.** For each point, `toward` is its next step on a shortest chain of
uses from Theorem 6.2 (`JustRH.arithmetic_rh`), found by breadth-first search
from Theorem 6.2 and then from the other numbered results. By the
source-read uses, Theorem 6.2 reaches 1,571 of the 3,685 points: it uses
`sparse_sampling`, `arithmetic_rh_of_sparse_sampling` and
`OneShiftArithmetic` (Hypothesis 6.1, which Lean takes as a hypothesis and
nothing on the map proves). The rest are reached from other numbered
results (Proposition 4.2 reaches most of them), and the card says which.
These uses are read from the source by Adriazola's indexer; Lean does not
check them.

**Drawing.** No graph library. The points are drawn on one Canvas 2D layer,
batched by colour and mark (author filled, archive ringed, Mathlib small and
pale), with an HTML layer for labels placed greedily without overlap; a label
is shown whole or not at all. The camera uses d3-zoom, d3-selection and
d3-transition (ISC), already used by the Reader's map. sigma.js with
graphology (MIT) and cosmos (MIT) were considered; 3,685 points draw well
within a frame on Canvas 2D, and our own label layer keeps the labels whole,
so neither was added. Wheel and trackpad input move the camera once per
event, with no momentum of our own; a pinch zooms; any input stops a flight.

**Borrowed.** The chrome follows the Reader's map and the Plectis atlas
universe (trail, search with `/`, docked card, colour mixed in Oklab from the
edition's topic tones), without their radial layouts.

**Checks.** `tests/test_cloud_map.py` checks the point counts against
`portal.json`, recomputes every drawn use from `graph.json`, checks that
every numbered result and Hypothesis 6.1 is present, that the regions form
one tree whose counts and boxes hold their points, that colour follows the
dominator branch, that sampled chains are made of uses and end at Theorem
6.2 exactly for the points it reaches, and that `cloud.json` is under 2 MB
gzipped. `tests/cloud_wheel.py` checks on a running reader that the camera
is still 60 ms after a burst of wheel events stops, and that the page does
not scroll.
