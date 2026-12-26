# Current formalization map for the sixteen-edge RIGHT root pair

[Core.lean](../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/RightRootSixteen/Core.lean), [Data.lean](../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/RightRootSixteen/Data.lean) and the three cut certificates form the five-module [registered package](../../../lean/registry.d/boundaries/periodic-caps/periodic-cap-return/PeriodicCapRightRootSixteen.json). The original successful [canonical receipt](../../../reports/boundaries/periodic-caps/right-root-16/evidence/verification.json) is from run `51606293223` / job `159507119155`, final source `2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df`. This package's five modules and seven endpoints belong to that full changed-base execution; it is not asserted to be a five-module-only run. [Current exact-source coverage](../../../docs/VERIFICATION.md#current-active-verification) is bound separately.

The complete-return theorem assumes a canonical cut `s : Fin 3`, a root `R 0 = x :: y :: T` and the original complete `RightCaps 684` predicate. Width is at least two with no upper bound; all later widths follow from accepted width preservation. Independent rows and the genuine 683→0 edge remain hypotheses. The first 16 physical edges force membership in the literal root-pair domains: 27 pairs at cut0, 62 at cut1 and four at cut2. At cut2 these are exactly `[4,6]`, `[4,15]`, `[13,6]` and `[13,15]`.

| Registered endpoint | Exact premise and conclusion |
| --- | --- |
| `cut0_checked`, `cut1_checked`, `cut2_checked` | Each covers every `t : Fin 16` for its cut. The finite `Backward` implication maps a locally admissible bounded prefix/carry into its literal candidate table. |
| `root_pair_of_sixteen_edges` | Requires width at least two for rows0..16 and every coherent actual edge0..15; concludes that `(R 0).take 2` lies in the corresponding root-pair table. |
| `returning_right_root_pair684` | Derives the needed widths and opening edges from complete original684 acceptance and the displayed two-cell root. |
| `returning_cut2_root_pair684` | Under the same full-cap premise at cut2, derives `x = 4 ∨ x = 13` and `y = 6 ∨ y = 15`. |
| `checked_right_root_pair684` | Requires the unchanged complete paired `capsB 684 = true` and an explicit two-cell first RIGHT row. |

All endpoints are in `PeriodicCapReturn.RightRootSixteen`. The actual prefix transport uses the same physical row's `exitCarry` of its reversed remaining suffix. Inspected width is two through phase7, one through phase15 and zero at phase16. The finite proof checks 18,240 local prefix cases across 48 phase/cut certificates and 48 target-geometry cases; these are not a full-cap census or a converse realization theorem.

The [earlier root-eight theorem](first-eight-edges-root-heads.md) is now accepted at its own exact source. Its “pending” label in the original text below is historical. This package does not import it: the existing [RightRootDomain](../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/RightRootDomain.lean) dependency supplies the shared physical setting. The two results have different width premises and inspected prefixes, so neither is counted as a duplicate proof of the other.

The [checkpoint](../../../research/boundaries/spatial-three684/right-root-sixteen-edges-20261224/README.md) retains exact saved-source aliases and the external JavaScript diagnostic. The diagnostic's literal tables agree with Data.lean, but there is no Lean program/data-equivalence certificate or assertion that every table entry extends to a physical cap. No cap, all-width impossibility, native-query activation or P196 conclusion follows.

## Original publication text

The original preparation-stage gate requirements and pending-root-eight label below are historical; current correspondence is documented above.

# Original684 RIGHT root pairs through sixteen physical edges

The [five canonical modules](../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/RightRootSixteen/) and [seven registered endpoints](../../../lean/registry.d/boundaries/periodic-caps/periodic-cap-return/PeriodicCapRightRootSixteen.json) derive necessary conditions from the original independently indexed 684-row RIGHT cap predicate.

For a root `x::y::T`, all later required width bounds follow from accepted width preservation. The actual first sixteen edges constrain the first pair to 27,62,4 possibilities for spatial cuts0,1,2 respectively. At cut2, `x` belongs to `[4,13]` and `y` belongs to `[6,15]`. Every transported suffix carry comes from that same physical row. The remaining coefficients stay arbitrary; the genuine683-to0 edge remains in the complete cap premise.

The [source checkpoint](../../../research/boundaries/spatial-three684/right-root-sixteen-edges-20261224/MANIFEST.json) retains all exact source, table, diagnostic and dependency bytes. Its independent source review is [retained here](../../../research/boundaries/spatial-three684/right-root-sixteen-edges-20261224/INDEPENDENT_SOURCE_REVIEW.json). The 18,240 local prefix cases and 48 geometry cases require actual Lean4.19 compilation, fresh official kernel replay and allowed-axiom checks before acceptance. Historical draft status is preserved in the source packet.

The pending eight-edge head lemma is not a dependency. No complete native cap census is repeated or retroactively filtered. These necessary domains do not supply a cap witness or a P196 conclusion. P196 remains UNDECIDED.
