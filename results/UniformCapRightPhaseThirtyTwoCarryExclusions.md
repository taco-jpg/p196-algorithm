# Actual phase32 carry-one and phase36 prefix exclusions

Status: source-only proposal. The three selected targets have no native compilation or official replay acceptance. This packet keeps every selected source byte from its reviewed handoff.

## Scope

The finite-list latch rules out simultaneous actual phase32 and phase33 reverse-suffix carries equal to one under the exact phase32 prefix `[17,3,9]`. It retains the original source and target boundary digits and allows each phase width independently to be at least three. The phase36 module separately excludes the original prefixes `[2,0,3]` and `[2,0,4]`. OneCut uses that latch and the same physical row projections to exclude the phase32 carry-one configuration. It does not settle the remaining phase32 carry-zero configuration or the entire phase30 coefficient-fourteen branch.

## Exact selected sources

| Module | Git blob | SHA256 | Bytes |
|---|---|---|---:|
| `P196.UniformCapGluing.RightPhaseThirtySixPrefix204` | `c92ca3ca09860fc1cb043f1c6b3f51fd2154a27d` | `a83b7c6e25a89bcb4cf33325ff4d3ec2810d5445149a7cf746bcaa83a97d07b6` | 15188 |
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

All 103 imported source hashes match the complete accepted four-module report at `6bd959bc1bfcd8361ba59c171a45d868b4b8fdc4`. The union has 106 reachable modules and no missing project import or version conflict. The two formerly pending OneCut supports are explicit new targets here; no source is restored as an accepted result. All three targets require their own fresh official kernel replay and all six endpoint inventories under the unchanged resource limits. Copied support declarations and genuine dependency-cache fills receive zero new mathematical credit. The separate Phase30 and phase12 bundles, and the blocked publication cache policy, remain unchanged. No compiler, helper, replay, solver or ref action accompanies this source preparation.
