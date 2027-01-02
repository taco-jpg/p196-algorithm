# Asynchronous chambers and independent reserves

This maintained guide connects exact original sources from the frozen interval `d044830bb7f2f13ccb4d6e7464d893defe43b9ec` through `c5618937904040b9c93fa60519789bd2e1f90ee3`. Every original body keeps its bytes, original path/version record and author/committer metadata. The original claims and reported computations retain their individual scope.

## Mathematical scope

The contact scan, one-parameter affine audit and independent-reserve audit are separate finite studies.

**Hypotheses.** The contact scan selects first repeated signatures; the affine and independent-reserve routines abort when their exact uniform-safety or arithmetic checks fail. The fixed 360-clock bounds are part of the original evidence.

**Limit.** A contact statistic is not a certified wall collision or all-time exchange. Preserve the old independent-reserve discrepancy report beside the corrected report; neither is a new computation performed by this migration.

### Finite literal-contact scan

[overview--295cc4f9cc0c.md](reports/overview--295cc4f9cc0c.md)

The original scan covers 144 nested-contact parameter selections and records the first repeated signature. It does not enumerate every later repeated pair or certify all wall collisions.

Original finite computation; not rerun.

### One-parameter affine audit

[affine-length-audit--6fe3f9747e2b.md](reports/affine-length-audit--6fe3f9747e2b.md)

The source treats nonnegative affine length parameter m through a fixed 360-clock chamber, with explicit crossing/degeneracy refusal and selected integer controls. First-signature storage is not an exhaustive repeat search.

Finite all-parameter chamber claim as reported, without all-time renewal.

### Earlier discrepancy-bearing independent-reserve report

[independent-reserves--65839e20c692.md](reports/independent-reserves--65839e20c692.md)

The preserved report records 22 completed families, 7,920 steps, zero integer controls and two integer-discrepancy failures. Its paired checker used shallow reversal of shared vectors.

Historical failed/discrepant evidence; not a valid replacement for the later corrected report.

### Later corrected independent-reserve report

[independent-reserves--3f3a117ae977.md](reports/independent-reserves--3f3a117ae977.md)

The report explicitly records the deep-copy correction and reports 24 completed families, 8,640 steps, 40 integer controls and no aborts.

Original corrected reported result; no current rerun or broader recurrence credit.

## Preserved sources and versions

| Exact source | Role | Original version and lifetime |
| --- | --- | --- |
| [overview--295cc4f9cc0c.md](reports/overview--295cc4f9cc0c.md) | Paper argument and limitations | 6793 (edge 261–663) |
| [contact--2d4a95e03082.js](reproduction/contact--2d4a95e03082.js) | Original finite program | 6795 (edge 260–663) |
| [independent--374dcc33f746.js](reproduction/independent--374dcc33f746.js) | Earlier discrepancy-bearing checker | 6796 (edge 269–270) |
| [independent-reserves--3f3a117ae977.md](reports/independent-reserves--3f3a117ae977.md) | Corrected original report | 6791 (edge 272–663) |
| [independent-reserves--65839e20c692.md](reports/independent-reserves--65839e20c692.md) | Earlier discrepancy-bearing report | 6792 (edge 270–271) |
| [affine-length-audit--6fe3f9747e2b.md](reports/affine-length-audit--6fe3f9747e2b.md) | Paper argument and limitations | 6790 (edge 267–663) |
| [independent--9cd0807d3f8a.js](reproduction/independent--9cd0807d3f8a.js) | Corrected checker | 6797 (edge 271–663) |
| [affine--d3fb5743af75.js](reproduction/affine--d3fb5743af75.js) | Original finite program | 6794 (edge 266–663) |

The complete tuple and source identities, original spellings, every retained lifetime and native author/committer header are in [PROVENANCE.json](../../../../../docs/audit/subject-preservation/original-d044-c561/stock-contact/PROVENANCE.json). These records preserve source history; they confer no new mathematical or current kernel acceptance.

## The retained correction boundary

The [earlier checker](reproduction/independent--374dcc33f746.js) exists at edges 269–270. Its [discrepancy-bearing report](reports/independent-reserves--65839e20c692.md) exists at edges 270–271 and reports 22 completed families, 7,920 steps, zero integer controls and two integer discrepancies. The [corrected checker](reproduction/independent--9cd0807d3f8a.js) begins at edge 271; the [corrected report](reports/independent-reserves--3f3a117ae977.md) begins at edge 272 and reports 24 completed families, 8,640 steps, 40 integer controls and no aborts.

The exact code change deep-copies each coefficient vector before reversing the mirrored half. It is the preserved historical 20-byte change from `r.slice().reverse()` to `r.map(([x,v])=>[x,v.slice()]).reverse()`. The original before/after pair and complete inverse are recorded in [REFERENCES.json](../../../../../docs/audit/subject-preservation/original-d044-c561/stock-contact/REFERENCES.json). The corrected code briefly coexisted with the older report at edge 271; that overlap does not rewrite the earlier report or assign it the later successful counts. Both original programs remain unexecuted by this migration.

## Prepared current reproduction commands

Run from the repository root with Node.js (BigInt support) or Python 3, as listed. Each selected program reads embedded finite data and uses only its recorded standard-library dependencies; no repository-local import, external data file, environment input or command-line parameter is used. Node sources were parsed by V8 function construction without invocation. Python sources were read completely, without a Python parser or execution. Original random sampling, when present, remains unchanged.

These are working source-path and import bindings prepared for later bounded execution. No command below was run by this migration, and no original count is promoted to a new result. Any runtime limits remain a separate caller responsibility.

### contact--2d4a95e03082.js

[Exact original source](reproduction/contact--2d4a95e03082.js)

Dependencies: none beyond the language runtime.

Prepared syntax-only command:

```sh
node --check research/digit-carry/stock-renewal/asynchronous-chambers/independent-reserves/reproduction/contact--2d4a95e03082.js
```

Prepared original finite computation:

```sh
node research/digit-carry/stock-renewal/asynchronous-chambers/independent-reserves/reproduction/contact--2d4a95e03082.js
```

### independent--374dcc33f746.js

[Exact original source](reproduction/independent--374dcc33f746.js)

**Historical discrepancy reproduction only.** Use the separately preserved corrected checker for the maintained independent-reserve audit. This command retains the failed original implementation for provenance.

Dependencies: none beyond the language runtime.

Prepared syntax-only command:

```sh
node --check research/digit-carry/stock-renewal/asynchronous-chambers/independent-reserves/reproduction/independent--374dcc33f746.js
```

Prepared original finite computation:

```sh
node research/digit-carry/stock-renewal/asynchronous-chambers/independent-reserves/reproduction/independent--374dcc33f746.js
```

### independent--9cd0807d3f8a.js

[Exact original source](reproduction/independent--9cd0807d3f8a.js)

Dependencies: none beyond the language runtime.

Prepared syntax-only command:

```sh
node --check research/digit-carry/stock-renewal/asynchronous-chambers/independent-reserves/reproduction/independent--9cd0807d3f8a.js
```

Prepared original finite computation:

```sh
node research/digit-carry/stock-renewal/asynchronous-chambers/independent-reserves/reproduction/independent--9cd0807d3f8a.js
```

### affine--d3fb5743af75.js

[Exact original source](reproduction/affine--d3fb5743af75.js)

Dependencies: none beyond the language runtime.

Prepared syntax-only command:

```sh
node --check research/digit-carry/stock-renewal/asynchronous-chambers/independent-reserves/reproduction/affine--d3fb5743af75.js
```

Prepared original finite computation:

```sh
node research/digit-carry/stock-renewal/asynchronous-chambers/independent-reserves/reproduction/affine--d3fb5743af75.js
```

## Original references and current counterparts

Original paper text keeps its historical spellings. The table below supplies current links without changing that text or inventing a source-time relation.

| Citing source | Original literal | Current counterpart and qualification |
| --- | --- | --- |
| [overview--295cc4f9cc0c.md](reports/overview--295cc4f9cc0c.md) | `contact.js` | [contact--2d4a95e03082.js](reproduction/contact--2d4a95e03082.js) — exact at source introduction |
| [independent-reserves--3f3a117ae977.md](reports/independent-reserves--3f3a117ae977.md) | `independent.js` | [independent--374dcc33f746.js](reproduction/independent--374dcc33f746.js) — current navigation; introduction-time equivalence not asserted; [independent--9cd0807d3f8a.js](reproduction/independent--9cd0807d3f8a.js) — exact at source introduction |
| [independent-reserves--65839e20c692.md](reports/independent-reserves--65839e20c692.md) | `independent.js` | [independent--374dcc33f746.js](reproduction/independent--374dcc33f746.js) — exact at source introduction; [independent--9cd0807d3f8a.js](reproduction/independent--9cd0807d3f8a.js) — current navigation; introduction-time equivalence not asserted |
| [affine-length-audit--6fe3f9747e2b.md](reports/affine-length-audit--6fe3f9747e2b.md) | `affine.js` | [affine--d3fb5743af75.js](reproduction/affine--d3fb5743af75.js) — exact at source introduction |
| [overview--295cc4f9cc0c.md](reports/overview--295cc4f9cc0c.md) | `5f6a530a2880ea9b1a6bc16c4232ec08734e496c` | [original commit metadata](../../../../../docs/audit/subject-preservation/original-d044-c561/stock-contact/PROVENANCE.json); commit identity, not a source blob or acceptance statement |
| [overview--295cc4f9cc0c.md](reports/overview--295cc4f9cc0c.md) | `fafe89772e93786b77f7faf94142b621755fdbbe` | [readme--fafe89772e93.md](../../../affine-run-arithmetic/affine-contact-and-helical-cap/historical-notes/readme--fafe89772e93.md); exact whole cited body |

[REFERENCES.json](../../../../../docs/audit/subject-preservation/original-d044-c561/stock-contact/REFERENCES.json) records every exact UTF-8/UTF-16 occurrence, current typed target, original introduction and version-overlap qualification. A current link alone is never used to infer original contemporaneous availability.

## Related subjects

- [Centered complement-stock mergers](../../../stock-birth/centered-complement-mergers/README.md)
- [Centered literal stock contact](../../../stock-birth/centered-literal-contact/README.md)
- [Opposite-nine migrating packets](../../../stock-birth/opposite-nine-migrating-packets/README.md)
- [Stock/contact reading guide](../../../stock-birth/README.md)
- [Authoritative open problems](../../../../../docs/OPEN_PROBLEMS.md)

This placement supplies preservation and maintained navigation only. It leaves current native acceptance, historical Lean dependency admission, any original-owner profile and the earlier repunit family's 81 replay obligations separate.
