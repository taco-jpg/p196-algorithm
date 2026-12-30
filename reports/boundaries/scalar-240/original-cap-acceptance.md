# Original W20 T240 cap acceptance composition

Status: LEAN-VERIFIED by [the exact changed-source receipt](original-cap-acceptance/evidence/verification.json).

Evidence map: [canonical Lean source](../../../lean/P196/Boundaries/Scalar240/Assembly/Acceptance.lean), [registered endpoints](../../../lean/registry.d/boundaries/scalar240/assembly/Scalar240ScalarT240Acceptance.json) and [current canonical receipt](original-cap-acceptance/evidence/verification.json). The [original isolated verification](original-cap-acceptance/evidence/original-6cca3861-verification.json) remains historical evidence with its own source identity.

The existing candidate emitter uses one monolithic closed capsB decision. This module lets that SAME emitter split the closed computation into twelve consecutive20-edge checks and reuse capsB_of_twenty_edge_blocks. Exact rows.length=240 is a separate premise. Every block evaluates the original edgeB at its actual index; final time239 uses destination0. Both normalization exits, all coefficient/length/width guards and complete window crops remain in edgeB without substitution.

This is an acceptance engineering lemma, not a cap construction or new exclusion. There is no candidate in this source. A future candidate must be checked against canonical verified main and then reuse the existing Assembly.caps_lychrel_min_reserve. No second emitter or numerical query was created.

Prior-art lookup found Assembly.caps_edge (elimination), but no W20 capsB introduction/block API. The single constructor owner confirmed this gap in its immutable7a7360e emitter. The gate retains the original pinned toolchain, verifier,8GiB memory and official replay/standard-axiom policy.

## Canonical proof map

All three endpoints are defined in [Acceptance.lean](../../../lean/P196/Boundaries/Scalar240/Assembly/Acceptance.lean) and registered in [W20ScalarT240Acceptance](../../../lean/registry.d/boundaries/scalar240/assembly/Scalar240ScalarT240Acceptance.json).

| Endpoint | Exact scope |
| --- | --- |
| `W20ScalarT240.capsB_of_edges` | Exact `rows.length = 240` and acceptance of each original edge at `t : Fin 240` imply `capsB width rows = true`. |
| `W20ScalarT240.edgeBlockB_at` | A successful `edgeBlockB width rows start count` implies its original edge check at every local index `i < count`. This helper allows arbitrary natural start/count; it imposes no extra global period. |
| `W20ScalarT240.capsB_of_twenty_edge_blocks` | Twelve blocks indexed by `b : Fin 12`, each starting at `20*b` and containing 20 edges, together with exact 240-row length imply the original complete cap predicate. |

The block assembly assumes no separate minimum width: every original width/length/coefficient condition remains inside `edgeB`. The twelve blocks partition the 240 actual time indices; the last checks the original 239-to-0 transition. The block API does not supply any accepted rows or certify a particular emitter's output.

The receipt at `92b132fd24e822fe66b126212211f4af77851e6e` checks one module and three endpoints against base `4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13`, with one matching accepted replay key and zero fresh replays. [The original 6cca3861 receipt](original-cap-acceptance/evidence/original-6cca3861-verification.json) preserves the earlier fresh official replay against its own base. [Current whole-tree verification](../../../docs/VERIFICATION.md#current-active-verification) binds the overall repository separately.

[The existing assembly source](../../../lean/P196/Boundaries/Scalar240/Assembly/Assembly.lean) contains `W20ScalarT240.Assembly.caps_edge`, which extracts an edge from an accepted cap. This package supplies the converse composition interface. Once actual rows satisfy its premises, [`W20ScalarT240.Assembly.caps_lychrel_min_reserve`](../../../lean/P196/Boundaries/Scalar240/Assembly/AssemblySafety.lean) gives the already-proved ordinary Lychrel implication at reserve 1. The accepted-row witness remains missing; no new construction, search result or conclusion about 196 is supplied.
