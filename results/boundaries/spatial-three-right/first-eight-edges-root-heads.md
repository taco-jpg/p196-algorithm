# Original684 RIGHT root heads through eight physical edges

## Current formal scope

The active [RightRootEight.lean](../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/RightRootEight.lean) is registered by [PeriodicCapRightRootEight.json](../../../lean/registry.d/boundaries/periodic-caps/periodic-cap-return/PeriodicCapRightRootEight.json). The original successful [canonical receipt](../../../reports/boundaries/periodic-caps/right-root-8/evidence/verification.json) checks the repaired source. Its changed-base execution covered 26 modules, four groups and 21 endpoint entries; this packet contributes one new module and four endpoints. The [current composed evidence](../../../docs/audit/lean_ci_verification.json) records whole-repository acceptance separately.

All four endpoints use a cut `s : Fin 3`. In a complete original684-row RIGHT cap, the root is explicitly nonempty: `R 0 = x :: T`. Free width can be any positive value; the original683→0 closing edge and all independent rows remain hypotheses. These are necessary constraints on the first free coefficient next to the bulk.

| Cut | Allowed phase-zero first free coefficient | Phase7 first free coefficient | Phase7 actual remaining-tail reverse carry |
| --- | --- | --- | --- |
| 0 | 6, 15 | 10 | 1 |
| 1 | 4, 6, 8, 9, 13, 15, 17 | 14 | 1 |
| 2 | 2, 3, 4, 6, 7, 9, 11, 12, 13, 15, 16, 18 | 12 | 1 |

The public endpoints are in namespace `PeriodicCapReturn.RightRootEight`.

| Endpoint | Exact premises and conclusion |
| --- | --- |
| `phase7_source_head` | One complete phase7 `Accept` edge with source free word `x :: T`; pins `x` and `exitCarry T.reverse` at that edge's actual inlet. |
| `head_of_eight_edges` | Eight complete opening edges share their actual successive rows. Gives the root-head domain, phase7 head and actual phase7 tail carry. |
| `returning_right_root_head684` | Complete `RightCaps 684` and explicit nonempty root; derives the same constraints while retaining the full return premise. |
| `checked_right_root_head684` | Complete paired `capsB 684 = true` and explicit nonempty first RIGHT row; obtains the RIGHT consequence from the existing checker soundness theorem. |

The accepted phases0–3 prefix facts, coefficient bounds and width/nonemptiness results are reused. New checks cover phases4–7 and the joint scalar implication. The older [RIGHT exterior restrictions](exterior-suffix-restrictions.md) concern terminal suffix coefficients; this result concerns the first free coefficient near the bulk.

## Historical failure and remaining work

The [original packet](../../../research/boundaries/spatial-three684/right-root-eight-edges-20261224/README.md) and [complete failed run](../../../research/boundaries/spatial-three684/right-root-eight-edges-20261224/actual51604626425_1/manifest.json) remain unchanged as evidence. Source `573d02423cf1c9c2251ba9a0f7eccc6af87414f267bad4878250502c5ecd7b82` failed three hygienic tactic quotations. Compiler-recovered downstream declarations printed `sorryAx`; that attempt did not establish the four endpoints. The [repair](../../../research/boundaries/spatial-three684/right-root-eight-edge-repair-20261224/REPAIR.json) changes exactly three local-binder references to explicit antiquotations. Reversing those substitutions recovers the failed source byte for byte; theorem statements, finite checks and physical premises are unchanged.

The saved JavaScript diagnostic has no Lean program/data-equivalence certificate; its 32/104/152 surviving scalar traces are not counts of physical caps. The separate [gluing inspection](../../../research/boundaries/spatial-three684/right-root-eight-edges-20261224/GLUING_CHECK.md) retains a paper calculation needing an exact Lean correspondence. No cap witness, arbitrary-width impossibility, exhaustive cap census, native filter activation or P196 verdict follows. P196 remains UNDECIDED.

## Original publication text

The following text is preserved from the original source publication. Its pending-gate statements describe that earlier stage; current acceptance is documented above.

# Original684 RIGHT root heads through eight physical edges

The canonical source is [RightRootEight.lean](../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/RightRootEight.lean). Its four public endpoints are owned by [PeriodicCapRightRootEight.json](../../../lean/registry.d/boundaries/periodic-caps/periodic-cap-return/PeriodicCapRightRootEight.json).

The original684-row RIGHT cap premise, its genuine closing edge and arbitrary nonempty free width remain intact. The first eight physical edges constrain the phase-zero head to [6,15], [4,6,8,9,13,15,17], or [2,3,4,6,7,9,11,12,13,15,16,18], for spatial cuts0,1,2. The phase7 source head is respectively10,14,12 with actual remaining-tail reverse carry1. Accepted phases0–3 are referenced unchanged; only phases4–7 and their joint scalar implication are new.

The [source checkpoint](../../../research/boundaries/spatial-three684/right-root-eight-edges-20261224/source_manifest.json) preserves the original uncompiled draft, its exact scope and finite diagnostic. Publication requires actual Lean4.19 compilation, official kernel replay and allowed-axiom checks. The archived source status remains historical. No complete cap witness or arbitrary-width exclusion follows. P196 remains UNDECIDED.

## Actual compiler repair

The first canonical attempt failed in three tactic quotations that gave local binders fresh inaccessible scopes. The [complete failed run](../../../research/boundaries/spatial-three684/right-root-eight-edges-20261224/actual51604626425_1/manifest.json) is retained. The [minimal repair](../../../research/boundaries/spatial-three684/right-root-eight-edge-repair-20261224/REPAIR.json) antiquotes the existing binder names. All theorem statements, five finite checks, physical rows and carries are unchanged. The failed endpoints are unaccepted; the repaired source requires a fresh complete canonical gate.
