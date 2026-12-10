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
