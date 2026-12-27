# Fixed prefix exclusions for the four third-family history groups

## Public contract

`P196.Direct196Nongrowth.OlderThirdFourNongrowthHistoryCuts.numeric_after_eleven_excludes` has eight inputs: a positive starting integer n, time t with 11 <= t, the same canonical digit function d and width L for orbit n t, and 6 <= L. It returns both:

- The six-column folded prefix is outside `sixCutRoots`, containing all 55 supplied words.
- The five-column folded prefix is outside `fiveCutRoots`, containing all four supplied words.

There is no actual196 occurrence assumption, new clock premise, or substituted current witness.

## Complete finite certificates

| Prefix width | Roots | Nodes | Complete incoming edges | Maximum rank |
|---|---:|---:|---:|---:|
| Six | 55 | 219 | 193 | 5 |
| Five | 4 | 242 | 275 | 10 |

Each node has its own ordinary `decide` proof against the complete accepted `SevenColumn.prefixPredecessors` function. The checker verifies every incoming edge, strict rank decrease, actual short-width conflict and the balanced tree's complete conjunction proof. Neither graph has a truncated-depth frontier.

For six columns, `sixWidthConflict`, `conflict_width_seven`, and `numeric_six_time_le_rank` are literal private declarations from source1926d09d35b2d1ccd5a170f3ce2cd66b898ab5f1. The independent168+26 review is retained; its source-only native status is not promoted. These copied declarations are internal to the new module.

For five columns, the public accepted `EarlierFiveAncestryCuts.numeric_time_le_rank` supplies numerical orbit transport directly. Its proof is not copied. The endpoint derives t <= 5 or t <= 10 from a prohibited root, contradicting 11 <= t.

## Preserved fixed data

The exact Root handoff a1f0265731c831143dd60fd1170be8d85690eb9b is included unchanged. Its four W words are:

| W | Complete X words | After six cuts | After both cuts |
|---|---:|---:|---:|
| [1,6,8,5,5,10] | 32 | 11 | 8 |
| [1,6,8,5,5,11] | 32 | 11 | 8 |
| [1,6,8,5,6,13] | 24 | 11 | 9 |
| [1,6,8,5,6,14] | 8 | 4 | 3 |

All 96 original X words and 176 compatible reflected-carry profiles through index6 are retained. Both F5 alternatives and the unassigned M reflected carry at6 remain documentary input. The 28 surviving words are unresolved necessary-prefix candidates, with no global realizability or actual196 occurrence claim.

Root owns the actual24 consumer. Verification owns further investigation of those 28 words. This module performs neither task.

## Reproduction and status

BUILD_INPUTS.json, build_source.js, check_source.js, and REPRODUCE.mjs reproduce the complete source, literal full1 audit, endpoint metadata, and author report. Two cloud executions agree byte for byte. The author check reports 2020 checks and18 findings.

The complete source is SOURCE_ONLY_UNCOMPILED. Independent source review and native verification remain pending. The fixed15 closure is unchanged. No host, native, provider-original, controller, or ref action occurred.
