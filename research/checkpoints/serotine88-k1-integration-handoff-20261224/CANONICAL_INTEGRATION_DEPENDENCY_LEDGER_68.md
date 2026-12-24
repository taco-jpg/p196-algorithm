# Canonical integration dependency ledger — 68 audited theorems

**Integration owner: 28. Status: accepted artifact handoff; canonical integration pending. Original decimal196: UNDECIDED.**

CANONICAL_INTEGRATION_HANDOFF_68.json maps all 68 full theorem names, source/object SHA-256 values, actual artifact members, original stage receipts, imported audit sources, 和 observed axiom lists. Six primitive input modules are separate from the eight producer modules 和 68 producer theorems.

## Producer dependency graph

Module names below use P196.K1WindowRetention. The abbreviation Mask. uses P196.K1MaskNormalization.

| Producer | Theorems | Direct project imports | Producer run | Final audit run |
|---|---:|---|---:|---:|
| Scans | 4 | Mask.Norm | 51663476753 | 51664678232 |
| Step | 5 | Scans, Mask.PairSum | 51664678232 | 51664678232 |
| Horizon | 3 | Step | 51664678232 | 51664678232 |
| Support | 11 | Horizon, Mask.Bounds | 51667777737 | 51675599017 |
| WordScans | 9 | Support, Mask.Word64 | 51667777737 | 51675599017 |
| WordStep | 11 | WordScans, Mask.PairSumWord64 | 51667777737 | 51675599017 |
| WordHorizon | 9 | WordStep | 51667777737 | 51675599017 |
| DFS | 16 | Horizon | 51677622413 | 51677622413 |

## Producer identities

| Module | Source SHA-256 | Object SHA-256 |
|---|---|---|
| P196.K1WindowRetention.Scans | 49968977cb9a0cf1d771ceb1940e81ab640c1520b39a419945e2996456b4388d | e5f25d37f7f05e01587047ad2621f1912957796f02013ef58650444475859463 |
| P196.K1WindowRetention.Step | 5925e3fa838658b5a252370743ec3649666b9c1945b897e409cd385b2517ddc7 | 0773cddd8caeed3994d6bcad2deea6633f5b6e1bf7074cc762a001ea84548f4c |
| P196.K1WindowRetention.Horizon | 2d1e6939a0db6dd975f671e35b12c90dfac78fa22916b377768d5efd0f777ce8 | b1476bb86315a102d33fbfa735446e4833a2f44ec38616c379118924982afca8 |
| P196.K1WindowRetention.Support | e64776dabcc69795e052045aa1422905882371ba006f2023d1878acce404cb2c | e4edca5b4d31f8efdc6060a6552c77e1c0f3ed467c0e890732be780492b6fc15 |
| P196.K1WindowRetention.WordScans | 1a039e9dafd3262bbf75fec438670c8da2e275bcffc134b6234a4a323e14e871 | 6455158865d2158c765a13f74d7a5c893676050a864c54fa733381cedce3815c |
| P196.K1WindowRetention.WordStep | 04f8318cdc3f89fdf9656e7f8bf3c49a336192cdb3a1ebdf1a0b6c87ac49e8e8 | 86d733cb1f90021cf5347abe606d0056eb4663972f38f2bab48e0335feb99a17 |
| P196.K1WindowRetention.WordHorizon | df712b5036ed549ac571aaf9f36a7ef43e8ed576744a32d15cac834b33e0708e | 3418587b01e63146766a8afb1c2c5175b5318d7fe93906463114ad62ffcaae65 |
| P196.K1WindowRetention.DFS | 257dc991750bd04db067085e4c3039b94b02c8a8a3339d34e2255a884f1b9b21 | 14d9d0e4257f7aefe02de79bc4324ef0da7b5fc879f4eb9b845d163a6f45915d |

## Accepted primitive inputs

| Module | Source SHA-256 | Object SHA-256 |
|---|---|---|
| P196.K1MaskNormalization.Norm | befc00439816df4c99b1746717caa0704ea0063312b7c3fd5221eff188c5f025 | c5fe9415c8252fca26554f52ff37e76d9c5eb5c1394a862aa8906b2bbb501e55 |
| P196.K1MaskNormalization.Bounds | 99808ccb588268633e2f8092f2b3c02b811bbcc1dbe7772fa183ed5e233a1c1c | 90fc112bbd40b1b9caccc171ffb9fbfd246153a5b42f7b6484c2c0422133e10a |
| P196.K1MaskNormalization.Word64 | 813a524571bd98cc2677e5c5d33248dbc340b69ea7f9a2464737a60263c40d7a | 37e7c2ae2e4baa169853b5d6ff810759f4a1915095220006779317e1e9ddca56 |
| P196.K1MaskNormalization.ClearBit | 1d95d8fc8cf3f332e00e12e5912f2a3f60a9ef70db79ea77fb0751da8916e04c | beab9ea32d25ba0cda27c91d06a76f7cf01bb9b53d673e5396516e0dc906ebed |
| P196.K1MaskNormalization.PairSum | 058e7e022d132e55f5f9dde63b8fc82e0d83679de20148ed5ca94b892feec479 | d6a96c9725beb552413f0124cd746c497ac1af2f3937e32e7899b20947a3cea9 |
| P196.K1MaskNormalization.PairSumWord64 | 022199556c5a1e95cc7cb9c080361ca78f4c8293bb1b4212a5711c3ea9c0c3de | b65faadc81956accb2af6f4d1a93c2c889925360b0ad1117bfae8576423af509 |

## Acceptance history

- **Nat12:** Scans passed its original three stages in run 51663476753/artifact 17800415047. That run then failed Step compilation. Run 51664678232/artifact 17800477645 reused Scans unchanged, accepted Step 和 Horizon through six new stages, 和 passed the final 12 audit. That audit uses twelve complete #check displays 和 axiom queries; explicit expected-type examples are not claimed.
- **Word40:** run 51667777737/artifact 17801671683 passed twelve producer stages across Support, WordScans, WordStep, 和 WordHorizon; its final intended-type audit failed. Run 51675599017/artifact 17805210148 reused the same objects 和 passed one corrected audit containing 40 expected-type examples,40 original #check commands, 和 40 axiom queries. The continuation compiled/replayed no producer.
- **DFS16:** first run 51676115262 failed strict compilation; replay 和 imported audit did not start. The accepted repair adds ite_true to one simplification 和 three rfl steps. All 16 complete theorem headers, the audit, 和 the original contract ledger remain unchanged. Run 51677622413/artifact 17804753805 accepted repaired source 257dc991 through strict compilation, official same-object replay, 和 16 expected-type examples/axiom queries. Full-type #check displays are not claimed.
- **Primitive lineage:** Norm, Bounds, 和 Word64 retain provider 7 checkpointffbe1ade06e1180f9224126783320072bd4fb139. ClearBit originated in run 51659046443/artifact 17797572177. PairSum originated in run 51659757464/artifact 17798471161, which reused ClearBit. Both were reused in run 51660737673/artifact 17799041000, which accepted PairSumWord64. The earlier runs failed only after their accepted prefixes. Norm’s original compile omitted warningAsError; the historical replay 和 imported audit remain explicit.
- **Permanent DFS evidence:** commit ea360d086bf8641f1d5549949b218065ed67cfa6, path research/checkpoints/serotine77-dfs16/accepted/51677622413, retains actual source commit 333b, original ZIP 22321408, 和 accepted run 51677622413. Parent supplied this publication identity from event4498. The handoff also binds root 148-check review 39a4f189; it does not claim another remote readback.

## Concrete integration

Owner28 can use integration_plan.files as the exact copy map 和 integration_plan.topological_order as the closed 14-module dependency order. Copy archival .lean.txt source bytes unchanged to their listed canonical .lean paths. Preserve original artifacts, failures, final audits, 和 same-object receipts in the integration record.

Accepted .olean objects are tied to the pinned Lean 4.19.0 compiler 和 official checker. They do not supply Lake .trace or .ilean companions; none are fabricated. Canonical commit/build acceptance requires a separate owner28 record. This handoff performs no main mutation, native work, or duplicated proof.

## Mathematical boundary

These are conditional finite-window retention, bounded UInt64 refinement, 和 DFS count/exclusion results under their complete original hypotheses. DFS16 counts with the Nat feasibility guard; WordDFS guard transport is separate. Actual decimal196 instantiation, physical/canonical carry transport, 和 required no-wrap/coverage premises remain open. Loaded11’s frozen gate is untouched.

## Metadata verification

619 actual metadata checks passed. All 14 source/object pairs were hashed against artifact bytes. All 68 theorem names were matched to producer declarations 和 actual imported axiom reports. Process 和 network spawning were forbidden.

Handoff SHA-256: 6b287cc2a0a4c0c39ef539762530ca6c2ccb21fd9dbf3529773ec4a153d165f0.
