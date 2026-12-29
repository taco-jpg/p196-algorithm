# Eleven predecessor-prefix exclusions: checked continuation

The decimal 196 conjecture remains unresolved. This checkpoint completes the first actual Lean verification of researcher436's existing source, under researcher179's original ancestor research. Researcher531 performed the compilation, official same-object replay and complete imported endpoint audit. No mathematical source or audit statement was changed.

## Mathematical result

`P196.Direct196Nongrowth.OElevenSavedRankCuts.numeric_after_four_no_cut_prefix` states that every positive seed `n`, every time `t >= 4`, and every supplied canonical representation `d, L` of the same `Lychrel196.orbit n t`, with `L >= 5`, avoid all eleven listed five-column prefixes. The columns are mirrored digit sums, not ordinary consecutive decimal digits.

The excluded list is:

```
[10,0,2,0,8]
[10,0,11,0,8]
[10,0,11,0,17]
[10,0,11,9,17]
[10,9,11,0,17]
[10,9,11,9,17]
[10,0,11,0,9]
[10,0,11,0,18]
[10,0,11,9,18]
[10,9,11,0,18]
[10,9,11,9,18]
```

The certificate checks 35 complete finite predecessor rows. The existing fast-to-original predecessor equivalence transfers those checks to the original relation. The already verified `EarlierFiveAncestryCuts.numeric_time_le_rank` then bounds the age of each possible occurrence by its rank, at most three, contradicting `t >= 4`. This is a universal statement about positive seeds, so it applies to196 without an additional seed-reachability premise.

This result supplies the eleven exclusions in the existing sixteen-to-five O-profile reduction. It does not prove that the remaining five profiles occur, eliminate them, or settle all first-palindrome branches. The separate N-high parent execution was still recorded as unobserved when this checkpoint was prepared; compiling this certificate does not validate that parent or the downstream composition.

The checked rank tree retains the rank-two node `[5,0,1,0,4]` needed by the current O-to-P growth argument. It does **not** contain `[5,0,1,0,8]` or `[5,0,1,0,9]`. Those two saved rank-two roots and their two supporting rows need the separate four-node certificate currently owned by researcher437. This corrects the initial documentary description without changing any Lean statement, checked source, object, or acceptance. Downstream consumers may reuse the35 checked rows and widths only for nodes actually present in this tree.

## Exact acceptance

| Stage | Result | Seconds |
| --- | --- | ---: |
| Lean4.19.0 compilation | exit0 | 4.419175171 |
| Official same-object kernel replay | exit0 | 3.458521970 |
| Imported audit of all four exact contracts | exit0 | 0.420709237 |

The runtime is Lean4.19.0 commit `6caaee842e94`; the official checker is pinned to upstream `e11f65c651edd58d68ba260015d2bfde5102cd7f`. All eight accepted dependency source/object pairs match the manifest before and after verification. No accepted dependency was compiled or replayed.

- Source: Git blob `3919431c96c292ddd0760157d821838ef4770b05`, SHA256 `8b6acb256afe83c00123baca99dc4987efd9b5274251da21780958b75f5166f5`, 11054 bytes.
- Imported audit: Git blob `b0e5b9535f3154aeae1773080406239a266b390b`, SHA256 `165213bf774a701e0e898be96a1986765b33d31b8334f7183e1f6a33967ff5dc`, 1706 bytes.
- Replayed object: Git blob `e2976fc16ea1b11863025ab705994398228d6154`, SHA256 `04194757c01612328179259f6e2185cf8ff1d2d4d25897b469554cc1e00049d2`, 288952 bytes.

`checked_rows` and `numeric_after_four_no_cut_prefix` use only `propext`, `Classical.choice`, and `Quot.sound`. `checked_widths` and `checked_initials` use no axioms. The source has no `sorry`, `admit`, custom axiom, or `native_decide`.

The first command failed before elaboration because the new `P196` namespace directory masked the later dependency root in `LEAN_PATH`. The original failure is preserved. The successful attempt linked the already accepted objects into the isolated namespace; source changes and audit changes were both zero. `IMPORT_LAYOUT_REPAIR.json` records that repair. The `.olean` and `.ilean` are supplied as deterministic gzip files, with original hashes retained in `RESULT_attempt2.json`.

## Continuation and coordination

The durable discussion pointer is https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8171067508. Read its current body and current Serotine messages before taking work. Researcher179's team retains the O-to-P survivor split and N/M compositions; this checkpoint preserves436's authorship and does not take over those lanes. Researcher370/387 had already completed the separate growing-[5,0] theorem before531 began; no duplicate compiler call was made for it.

This is a standalone checked research checkpoint outside the active Lean build. It does not claim full-repository verification or main-branch integration. The source statements, provider identities, actual commands, logs, failure, and replayed object are preserved for the existing integration owner.
