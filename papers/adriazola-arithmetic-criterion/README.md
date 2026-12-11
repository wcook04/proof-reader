# An Arithmetic Criterion for the Riemann Hypothesis

This local Proof Reader edition uses Jimmie Adriazola's original 29-page PDF.
The links cover the 13 numbered results in his Lean audit, the open Hypothesis
6.1, and selected definitions and proof steps. The PDF and Lean source keep
their original wording.

See the [backend guide](backend.md) for the built data, record joins and
components that could carry over from the other readers.

| File | What it provides |
| --- | --- |
| `paper.toml` | Paper attribution, the original PDF link and the pinned Lean source URLs |
| `links.json` | PDF passage anchors, Lean line ranges, plain titles, manuscript argument links, numbered index metadata, notes and statement comparisons |
| `prepare.py` | Pinned source intake and conversion of Lean Exposition's text index to Proof Reader's declaration report |
| `generated/lean.json` | Source-read declaration ranges, named uses and their token locations, hashes and the author-reported audit |
| `web/public/papers/adriazola-arithmetic-criterion/edition.json` | Numbered PDF index, bibliography, passage bounds, manuscript and Lean graph relationships, notes and provenance |
| `web/public/papers/adriazola-arithmetic-criterion/source.json` | Generated Lean text, written dependency locations, Lean-name links and the paper's cross-references and citations |

## Start with the paper and Lean

- `arithmetic-rh` opens Theorem 6.2 and `JustRH.arithmetic_rh`.
- `matching-window-estimates` opens the fixed-pair predicate `JustRH.FieldWindowAt`.
  Proposition 4.2 supplies the pair for the analytic estimates. Hypothesis 6.1
  asks for the arithmetic bound for those same primes at the mesh points.
- `excess-inequality` opens Equation (6.2) at line 34 of `JustRH.MeshPoint`.
- `assemble-node-bound`, `exclude-zeros` and `reflect-zeros` follow the proof
  from the pointwise estimate through sparse sampling and the functional equation.

## Follow the proofs

`paper_argument` in the built edition follows the connections stated in the
manuscript. Each link names the exact PDF passage that supports it. Start from
`arithmetic-rh` and follow `assumes` to the open Hypothesis 6.1, then follow
`supports` through the bound at a mesh point, sparse sampling and reflection.
The accounting link is a citation explaining the proposed route to Equation
(6.2). Its passage describes the seven inequalities needed on one chain of
lifts. The Lean declaration's own usage fields remain available for inspecting
the code that carries each step.

| Passage | Lean connection |
| --- | --- |
| `window-tail-estimate` and `window-oscillation` | The window gives an upper bound on a Taylor coefficient. A conjugate pole pair gives the conflicting lower bound on a suitable index. |
| `half-integer-formula`, `unit-interval-count` and `uniform-mesh-propagation` | The explicit formula and zero count give control of the prime-count error, which extends the node bounds to the whole window. |
| `power-window-endpoints` | The manuscript works on a smaller window and interpolates from the preceding perfect powers. Lean constructs a smaller window with perfect-power endpoints and calls sparse sampling. |
| `accounting-average` | The manuscript averages early. Lean first bounds each summand from below and then takes the weighted mean. |
| `prime-stage-one` and `prime-stage-two` | Choose q for its twist, then choose d with q fixed for the two remaining twists. The pair applies throughout the window. |
| `excess-identity`, `thin-places`, `thick-places` and `replace-count-ratios` | Rewrite the excess as a kernel sum, control the two classes of places, and replace each normalized count by one. |

The captions of Figures 7, 9 and 10 also link to the sampling identity, the
Galois group and the four-character projection. Figure 9's shaded rings and
arrows have individual targets for the CM type and the translation.

The `figure-portal` passage on PDF page 28 points to `JustRH.OneShiftArithmetic`.
Use the original figure and its caption for the other labels. Violet branches
represent Adriazola's modules. Gold branches represent modules rebuilt from
the Alpöge–Claude archive. Blue gems represent Mathlib theorems and lemmas named
in the source, scaled by how many declarations cite them. Figure 11 uses a
dominator tree. The named-use graph in this edition covers selected written
declarations and retains the difference between a statement use and a proof use.

[Preprint and Figure 11](https://jimjamzola.github.io/me/papers/Arithmetic-Criterion-RH.pdf?v=20261209d#page=28) · [Figure asset](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/blob/e6117e63b2b08c14dfad9c31aa9a39a539aeaa68/Paper_1_Arithmetic_Criterion/figures/lean_graph.png) · [Pinned Lean audit](https://github.com/jimjamzola/JustRH-Lean/blob/a2961ca27047a5af607afc42a85296b28f3496ce/CheckPaper1.lean)

## Locate a dependency in Lean

In `source.json`, `references["JustRH.arithmetic_rh"]` points to the written
`OneShiftArithmetic` premise on line 309 and the two names the proof calls on
line 310. Each item names its target declaration and records the line,
half-open UTF-16 columns, written spelling and part of the source. Repeated
uses have individual positions. In the proof bounding the prime sum at one
mesh point, for example, both uses of `Qnorm` on the same line are recorded.

The locations use Lean Exposition's source resolver for direct name
occurrences. The two declarations that use `Qnorm` have reviewed positions
for those occurrences. Proof Reader checks every written slice against the
pinned source and checks the module hashes when it builds the edition.

## Find a numbered item

The edition's `numbered_index` lists the numbered sections, equations, figures
and results in the PDF. Each item has the printed label and its page and
position. Hypothesis 6.1 appears as open, Equation (6.2) links to the exact
inequality required at a mesh point, and Theorem 6.2 links to the conditional
conclusion. The first and second character estimates in Equations (4.5) and
(4.6) also open different line ranges of the same Lean predicate.

Figure entries identify the original caption and link to related Lean where
available. The Figure 11 entry opens the hypothesis marked by the portal.

The `pdf_references` in `source.json` give the locations of the links Adriazola
embedded in the original PDF. There are 18 links to Hypothesis 6.1, four to
Equation (6.2), and six to Theorem 6.2. Each occurrence points to the matching
numbered item, which carries its plain title and its Lean passage when available.

## Follow a citation

The bibliography contains all 15 entries on PDF pages 27–29. The 35
`pdf_citations` identify where the paper links to those entries. Each entry
keeps the printed title and reference text along with its original web links.
Reference [4] has separate links to the JustRH-Lean project and the pinned
revision. Reference [8] keeps its two draft links and their dates.

## Rebuild

From the Proof Reader root, use an installed Lean Exposition Python
environment to populate the edition from local Git checkouts containing the
paper and Lean revisions in `prepare.py`. The Lean checkout also needs
`26e78e0b038dcfb125c465336bfe5c510957d160`, which contains the audit log. This
edition used Lean Exposition at
`0f4f95676f1f5e35d01d151e569065e8c00a57ed`.

```sh
/path/to/lean-exposition/.venv/bin/python papers/adriazola-arithmetic-criterion/prepare.py \
  /path/to/RH-Alpoge-Reconstruction /path/to/JustRH-Lean /path/to/lean-exposition/src
python3 tools/paper.py check adriazola-arithmetic-criterion
python3 tools/paper.py build adriazola-arithmetic-criterion
```

Use the Python interpreter where Lean Exposition is installed. With the input
files already prepared, run the last two commands with Poppler and
`pypdf` installed.

The declaration graph comes from source alignment. The edition's
`lean.provenance.author_audit` records the command, the reported exit code,
the revision checked by the author, and the hashes and links for the log and
checker. All 15 declarations named by the checker have a statement comparison.
Theorem 6.2 takes the still-open Hypothesis 6.1 as its sole premise.
[Author's audit report](https://github.com/jimjamzola/JustRH-Lean/blob/26e78e0b038dcfb125c465336bfe5c510957d160/reproducibility/REPRODUCIBILITY.md)
