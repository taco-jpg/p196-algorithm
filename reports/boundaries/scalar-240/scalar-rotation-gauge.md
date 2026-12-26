# Verified W20 scalar-rotation gauge at arbitrary width

## Established statement

The complete physical cap model with scalar start 8 has a solution at some positive width exactly when the same model with scalar start 16 has a solution at some positive width. Every actual normalization exit, coefficient bound, physical window equation 和 the literal 239-to-0 closing edge is retained. Both explicit maps increase width from W to W+1.

```lean
theorem W20ScalarGauge.exists_rotation_zero_iff_one :
    (∃ width rows, capsR 0 width rows = true) ↔
    (∃ width rows, capsR 1 width rows = true)
```

`capsR` contains all 240 independent rows. The checked `capsR_zero` identifies rotation zero with the original `W20ScalarT240.capsB`. No shorter cap-word temporal period is assumed.

Accepted source: **55b9d8fc7e086d7cabd8287911ec65f597b9e675**. Lean 4.19 compilation 和 unchanged official replay passed in [run 51529832744](https://github.com/taco-jpg/p196-algorithm/actions/runs/51529832744), job 159253271124. Exact source, object, checker 和 log hashes are in research/W20ScalarGauge/isolated-run.json 和 research/W20ScalarGauge/isolated-verification.json.

## Exact construction

Let complement J = J.map (18 - ·), let a_t be the actual W20 coefficient at the cut, 和 let s_t be [8,16,14,10,2,4] repeated. `gaugeRow R t J` prepends a_t to complement J when t modulo 4 is 0 or 3; at the other phases it appends s_(t+R).

The forward trace uses the old row at (t+142)%240 和 target scalar rotation 1. The reverse uses the old row at (t+62)%240 和 target rotation 0. Both output 240 rows of width W+1. Generic endpoints `forward_physical : EdgeTransport 142 1` 和 `reverse_physical : EdgeTransport 62 5` quantify over every r : Fin 6 和 arbitrary accepted actual source/successor words. `forward_cycles` 和 `reverse_cycles` retain the full trace.

| New phase modulo 4 | Old phase modulo 4 | Added coefficient across the edge | Crop |
| --- | --- | --- | --- |
| 0 | 2 | Left, then right | Stationary becomes moving |
| 1 | 3 | Right, then right | Both stationary, no clock overflow |
| 2 | 0 | Right, then left | Moving becomes stationary |
| 3 | 1 | Left, then left | Both stationary, no clock overflow |

Both actual outgoing carries are proved in every case. No free carry witness, unproved even scalar-tail carry equality or unconditional tail removal is used. Wrapping t+142 modulo 240 changes the cut by 60; the proof uses real wrapped ports 和 their modulo-20 spatial positions. It never applies the unwrapped cut equality literally after wrap. The cycle proof establishes ((t+1)%240+shift)%240 = (((t+shift)%240)+1)%240, including the final edge.

## Existing foundations 和 reusable interfaces

The coefficient complement/glide was already present in K1Twist/Agent14ParityFlip. The proof directly imports PaperCarryCentralizer.norm_complement 和 existing normalization lemmas. It does not reprove those foundations.

`W20ScalarGauge.rawR_window` is the exact full normalized-window representation; `edge_raw_eq` gives the whole accepted window. They are shared with the separately assigned mass adapter. GaugeLists source SHA256 is 26b9de32491579e513472d4f2825954cf32676394b04bad56fbd78a6116487ce; object SHA256 is 704cb84aade970975682aa6a8f4c18221973eb1b4e7ee4368db46fbaef4a0c7f.

`W20ScalarGauge.frame_checked` 和 `scalar_checked` check the finite port tables for both shifts, all 240 phases 和 all six scalar rotations with zero axioms. GaugePhysical combines these facts with normalization complement. GaugeCycle proves actual trace closure 和 the existential equivalence. Their audited dependencies use only propext, Classical.choice 和 Quot.sound. No sorry, admit, custom axiom or native_decide is used.

Canonical [GaugeDraft](../../../lean/P196/W20ScalarT240/GaugeDraft.lean) records the same definitions. Its introductory comments now identify the completed proofs. Mathematical statements 和 proof bodies are preserved under import migration.

## Verification 和 recovery

[Artifact 17745257727](https://github.com/taco-jpg/p196-algorithm/actions/runs/51529832744/artifacts/17745257727) contains verified source/object files, the pinned dependency closure, receipts 和 verified/MANIFEST.json. Archive SHA256: dcf149c29fd4e6573126da7e906fbe8a82c1ebfdc181e1c7a5c92396e328a172; size 1,405,906 bytes.

The fresh gate compiled dependencies, Spec, Draft, the audit 和 all four new mathematical modules. GaugeLists, GaugeFrame, GaugePhysical 和 GaugeCycle each passed official replay. The unchanged checker SHA256 is 4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9.

Earlier failed sources/logs remain preserved. Corrections concerned a trailing-LF hash mismatch, list-index simplification, reversed-list lemma spelling, local abbreviation folding 和 final numeral conversion. All declaration signatures match the independently reviewed source at 01842779; exact diffs are in research/W20ScalarGauge/review-reconciliation.json. Local stalled runs were explicitly interrupted before remote verification. This gauge lane invoked no solver or cap search.

## Scope 和 outstanding construction

The result removes a distinct unrestricted-width scalar-start existence question. It does not provide same-width equivalence, an inverse map, an actual cap, an ordinary return or a P196 decision. A complete cap satisfying the physical predicate remains missing. The active W23, T72, inner-column 和 mass work remain independently coordinated in issue 481.

Canonical modules are [GaugeLists](../../../lean/P196/W20ScalarT240/GaugeLists.lean), [GaugeFrame](../../../lean/P196/W20ScalarT240/GaugeFrame.lean), [GaugePhysical](../../../lean/P196/W20ScalarT240/GaugePhysical.lean) 和 [GaugeCycle](../../../lean/P196/W20ScalarT240/GaugeCycle.lean). They import the existing canonical Spec, whose exact bytes match the isolated specification. The separate canonical changed-source gate, 20 registered endpoint audits 和 automatic catalog/reference checks passed at source `eba64e897dfb1bfb0e63c1fc039566e5d51a4da3` in [run51531146677](https://github.com/taco-jpg/p196-algorithm/actions/runs/51531146677); its [canonical receipt](scalar-rotation-gauge/evidence/verification.json) remains separate from the isolated receipt. This is changed-only verification, not a full-repository build claim. The source map is [source-migration.json](scalar-rotation-gauge/evidence/source-migration.json).
