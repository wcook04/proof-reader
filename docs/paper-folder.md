# The paper folder

Each page on the site is built from one folder under `papers/`. A new paper changes only
its own folder; the code does not know about any one paper. The
[add-paper guide](../skills/add-paper/SKILL.md) gives the full procedure, step by step,
for a person or an AI assistant. This page is the reference for what goes in the folder.

```
papers/<slug>/
  paper.pdf      the authors' PDF, unchanged, for a PDF source
  paper.md       a reading copy of the PDF, or the supplied Markdown source
  paper.toml     title, authors, licences and the Lean modules to read
  lean/          the authors' Lean project, unchanged
  links.json     which passage goes with which declaration, plain titles, notes and comparisons
  checks/        optional Lean files of ours that test a statement against the authors' Lean
  comparator/    optional files of a Comparator run: challenge, solution, configuration, receipt
  generated/     recorded declaration data and its provenance, plus any compiled checks
```

[`paper.toml.example`](paper.toml.example) is the template that `paper.py new` copies.
Hosting a PDF needs an open licence such as CC BY, or the authors' permission, and
`paper.toml` names the licence of the paper and of the Lean.

## Commands for a PDF paper

```sh
python3 tools/paper.py new my-paper       # then add the PDF, Lean and paper.toml
python3 tools/paper.py extract my-paper   # build the Lean, list its declarations, compile checks/
python3 tools/transcribe.py my-paper      # draft paper.md from the PDF's structure
# define a result under claims in links.json, with its passage and Lean declaration
python3 tools/paper.py check my-paper     # compare the text and test the links
python3 tools/paper.py build              # write the data the site reads
```

`extract` needs [elan](https://github.com/leanprover/elan), the Lean installer, and uses
the Lean version named in the authors' project. It runs the authors' build on your
machine, so read a project you do not trust before extracting it. `check` and `build`
need Python 3.11 and Poppler and, for a paper with a `paper.md`, Node with `npm ci` run
in `web/`. PDF reference indexes and `transcribe.py` also need `pypdf`
(`python -m pip install 'pypdf>=6,<7'`).

## Markdown papers

For a paper written in Markdown, set `[paper] markdown` in `paper.toml` to the file name.
There is no PDF and no transcription step. In `links.json`, each linked passage is an exact
quotation that appears once in the source, identified by its heading and block.
A page's declaration data can come from Lean's report on the compiled project, or be read
from the source files by hand; `generated/` records which, and data read by hand is
labelled as source-read.

The `[reading.companions]` table maps relative Markdown paths to other pages on the site,
for example `"../companion/paper.md" = "companion"`. A link in the text to that path opens
the other page, and a heading fragment opens the matching section.

For an explanatory reconstruction, set `[credit] original_url` to the original
paper or project it explains. The header lists that source alongside the Lean
artifact and the credit in `[credit] text`.

### Figures

Put the image in the paper's folder, or a folder inside it, and refer to it with a
relative Markdown image such as `![A proof map](proof-map.png)`. `paper.py check` stops
on a missing image or a path that leads out of the paper's folder. `paper.py build`
copies each referenced image into `web/public/papers/<slug>/` beside the reading HTML and
records its SHA-256 in `edition.json` under `source.images`. Rebuild the paper and then
the website after changing an image. An editable SVG can stay beside the PNG that the
Markdown uses.

## Comparisons and held pages

`links.json` can give each stated result a comparison with its Lean: the Lean says the
same as the paper, more, less, or something different. When a page has comparisons,
`check` stops if a stated result or a relevant author axiom has none. Setting
`fidelity_held` keeps the comparisons in the file and leaves them off the page.
[What the checks show](what-the-checks-show.md) says what these comparisons are based on.

## Manuscript arguments

An optional `paper_argument` in `links.json` records relationships the manuscript
states. Each edge points from a passage using an ingredient to the passage
supplying it. Use `supports` for a proof ingredient, `assumes` for a premise,
and `cites` for a reference or a proposed route. Give each edge a `because`
passage where a reader can see the connection and a short explanation in `why`.

```json
{
  "paper_argument": {
    "open": ["arith-premise"],
    "edges": [
      {
        "from": "theorem",
        "to": "arith-premise",
        "kind": "assumes",
        "because": "theorem-statement",
        "why": "The theorem takes the arithmetic premise as its input."
      }
    ]
  }
}
```

All three passage IDs must resolve during `paper.py check`. An ID in `open` must
be the target of an `assumes` edge. The passage `title` supplies the display
label, with the first linked declaration's plain title as a default. Use a
passage title when several steps share one Lean declaration. Keep titles to 40
characters.

The built `edition.json` adds `paper_argument` with `roots` from the edition's
claims, titled `nodes`, and the checked `edges`. Passage IDs lead to the paper
positions and their exact Lean links in the existing `passages` table. The
usage fields on each declaration supply the Lean dependency graph.

## Numbered PDF index

An optional `numbered_index` object in `links.json` enables an index of numbered
sections, equations, figures and results in a PDF. Its keys are named
destinations from `pdfinfo -dests`. Each value can give the item a short
`title` and a `lean_link` with a `passage` ID and a `relation` of `direct` or
`related`. A direct link explains the numbered statement or equation in
Lean. A related link gives context, such as the Lean behind a figure caption.
Items without Lean links still get PDF destinations.

The index uses the printed kind and number in the PDF. For instance, a
Hyperref destination named `theorem.6.1` can display as Hypothesis 6.1.
The full destination ID distinguishes Equation (6.2) from Theorem 6.2.
The build rejects an unknown destination, missing or ambiguous printed label,
or unresolved Lean passage. A direct link to an open manuscript premise
inherits its status.

The built `edition.json` stores the index in PDF reading order. Each entry
has a one-based `page`, a destination `point`, and a printed `label_rect`
in PDF points measured from the top-left of the page.

For an indexed PDF, the build reads its internal link annotations into
`source.json` as `pdf_references`. Each record gives the referring `page`,
its link `rect` as `[left, top, right, bottom]` to the nearest tenth of a PDF
point, and a `target` ID in the numbered index. This supports jumps from a
printed citation and lists of where a numbered item is cited. It covers links
whose destinations are in the index. A paper can also mention an item without
embedding a link.

## PDF bibliography

`links.json` can include a `bibliography` object keyed by the PDF's `cite.*`
destinations. Give each entry its printed `text` (including the reference
number) and the work's `title` as it appears in that text. The build checks
the text against the destination and adds the entry's page, line rectangles,
and original web links with their printed labels to `edition.json`.
`source.json` adds `pdf_citations` in the same format as `pdf_references`.
Their targets are bibliography entry IDs.

## Notes on the Lean and the whole library

A note normally rests on passages of the paper (`because`). A reading note on the Lean itself
sets `"on": "lean"`, rests on the declaration's own source, and may carry a longer `summary`
title beside the short plain title. Its `$…$` formulas and `` `…` `` code are typeset when the
page is built. `"show_also"` in `links.json` lists declarations the page shows although no
passage names them, such as lemmas used only inside proofs, so that the index and the names
inside a proof can open them. A project whose declaration report is too large to keep can
commit `generated/lean.json.gz` in place of `generated/lean.json`.

### Written dependency locations

A declaration in the report can supply a `references` list for its written
dependencies. Each record gives the target declaration `name`, its written
`text`, a one-based `line`, and zero-based UTF-16 columns `start` and `end`.
The end column is exclusive. The containing declaration supplies the module
path. Set `part` to `statement` or `proof`, and `basis` to `source-index`
for source-resolver output or `reviewed-source` for a location checked directly
in the source. One dependency can occur in both parts. A definition's body
counts as part of its statement.

The build validates the written slice, declaration bounds, target dependency
and overlap. If the report records a module hash in `provenance.modules_sha256`,
the build also checks that hash before publishing locations from the module.
The lazy `source.json` holds a `references` map keyed by the declaration
containing the uses. An empty list is an explicit record for that declaration.
Each location records a written use whose source the reader can inspect.

### What the reader does with these fields

- A printed cross-reference or citation in the PDF (`pdf_references`, `pdf_citations`)
  opens a small preview under the link, and the page stays where it was. A numbered
  item shows its title, a crop of the PDF at its destination and its Lean link. A
  citation shows its bibliography entry and the entry's web links. Back closes the
  preview and returns to the same place.
- Each written dependency in `references` is a link in the Lean source. Following one
  opens that declaration; Back returns.
- With a `numbered_index` and no reading copy, the numbered sections form the
  contents rail.
- `paper_argument` is drawn in the Argument tab. Proof steps (`supports`) are solid
  lines, premises (`assumes`) dashed and citations (`cites`) dotted. An open premise
  has a dashed outline. Clicking a line shows its sentence and goes to its evidence
  passage.
- `lean.provenance.author_audit` adds a link to the author's audit report to the
  credit line.

## Comparator runs

A page can show a [Comparator](https://github.com/leanprover/comparator) run. Name the
folder holding the run's files under `[comparator] evidence` in `paper.toml`. Pages that
show the same Lean can name one shared folder, such as `"../pcp-full-argument/comparator"`.
The folder contains `Challenge.lean`, `Solution.lean`, the configuration, a control that
Comparator rejected, and a `receipt.json` recording the run.

## API maps

`api-maps/` holds pages that are not papers. [Physlib](https://github.com/leanprover-community/physlib)
keeps an API map for each area of physics: a Markdown page listing the Lean definitions
and results that cover the area. `api-maps/physlib-gauge-theory/` contains the Gauge
theory map, the Lean files it cites and the pinned index entry, all copied from fixed
commits by `python3 tools/physlib_map.py --refresh`. Our own files beside them are
`glossary.json`, a plain title for each Lean name, and `maths.json`, the typeset form of
each formula in the map. `paper.py build` writes its page under `web/public/api-maps/`.
