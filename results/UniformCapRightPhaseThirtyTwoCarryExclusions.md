# Actual phase32 carry-one and phase36 prefix exclusions

Status: inactive changed-source retry after original run 51863277678 reached the unchanged whole-verifier wall limit. All three targets remain unaccepted. Only the reviewed six local clear insertions in Phase36 change selected source bytes.

## Scope

The finite-list latch rules out simultaneous actual phase32 and phase33 reverse-suffix carries equal to one under the exact phase32 prefix `[17,3,9]`. It retains the original source and target boundary digits and allows each phase width independently to be at least three. The phase36 module separately excludes the original prefixes `[2,0,3]` and `[2,0,4]`. OneCut uses that latch and the same physical row projections to exclude the phase32 carry-one configuration. It does not settle the remaining phase32 carry-zero configuration or the entire phase30 coefficient-fourteen branch.

## Exact selected sources

| Module | Git blob | SHA256 | Bytes |
|---|---|---|---:|
| `P196.UniformCapGluing.RightPhaseThirtySixPrefix204` | `d4297e928846f3d795000c6538f7648619f1efe5` | `622bdb1b0c7b53a373cdce00da42d7de6b21cd438604bda34c4434f33c08d34b` | 15272 |
| `P196.UniformCapGluing.RightPhaseThirtyTwoOneCut` | `bc29309f6c479e578406f0645ade2cdc323c16e4` | `305d70a5564213c4410690d51568cb9ed44c6eaf2f61abbfd14012593b1237ff` | 13917 |
| `P196.UniformCapGluing.RightPhaseThirtyTwoZeroLatch` | `0bb9ca7d94ae8023d9c125fe900117d5738d8b12` | `be5a3192ac8385c92cc801e22951c05c1f3f0fa98856281aeba55bd78a415ab1` | 6905 |

## Endpoint inventories

- `N76RightPhaseThirtySixPrefix204.prefix_orbit_phase38_ne_four_eight_nine`
- `N76RightPhaseThirtySixPrefix204.right228_phase36_prefix204_impossible`
- `N76RightPhaseThirtySixPrefix204.right228_phase36_prefix203_impossible`
- `N76RightPhaseThirtyTwoOneCut.right228_phase32_prefix1739_one_impossible`
- `N76RightPhaseThirtyTwoZeroLatch.small_boundary_dual_nine_latch_impossible`
- `N76RightPhaseThirtyTwoZeroLatch.right228_phase32_prefix1739_no_double_one`

## Acceptance boundary

All 103 imported source hashes match the complete accepted four-module report at `6bd959bc1bfcd8361ba59c171a45d868b4b8fdc4`. The union has 106 reachable modules and no missing project import or version conflict. The two formerly pending OneCut supports are explicit new targets here; no source is restored as an accepted result. All three targets require their own fresh official kernel replay and all six endpoint inventories under the unchanged resource limits. Copied support declarations and genuine dependency-cache fills receive zero new mathematical credit. The separate Phase30 and phase12 bundles, and the blocked publication cache policy, remain unchanged. Original run 51863277678 ended with native return code -9 after 1200.067971601 seconds. Its original receipt samples 1197.57 CPU seconds in the Phase36 module, with incomplete sampling and no declaration-level attribution. The original report is incomplete and contains no compiler diagnostic; no selected object, trace, replay or endpoint inventory was exported. The selected repair adds only six explicit local clear commands for unused second-coordinate equalities. It changes no statement, hypothesis, option or budget, and no speedup is claimed. The original ZIP, full job log, native report and receipt remain retained as failure evidence. No compiler, helper, replay, solver or ref action accompanies this inactive preparation.
