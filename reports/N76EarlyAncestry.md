# Original early-phase entry limits

**LEAN-VERIFIED:** 11 new modules /34 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

## Result

No four consecutive original checker edges at phases 2, 3, 4, and 5 can reach a seam word ending in `[10,13]`. Its three-edge precursor excludes every phase2,3,4 target ending in `[15,6]`. The theorem quantifies over all source, intermediate, and target words and every width. Its only premises are the four original `mwedgeOK 10 (localEdge ...) = true` statements. Source bounds, normalization carries, equal widths, and the discarded border coefficients are derived from those statements.

The package also retains three positive phase3 constructions and the intermediate phase2 and phase3 inverse results. A valid isolated edge does not supply an earlier edge. The positive witnesses and their ancestry exclusions are therefore consistent.

## Positive original phase3 witnesses

All three sources begin `[10,10,14,0] ++ R`; their targets begin `[2,2,9,1]` followed by the indicated actual normalized middle.

| Source suffix after `R` | Target suffix after its normalized middle | Actual middle ports | Lean module |
|---|---|---|---|
| `[4,13,11,3,7,14,12,0]` | `[10,7,3,7,15,9,5,1]` | `norm(R,0).exit = 1`, `norm(reverse R,0).exit = 0` | `PhaseThreeEntry` |
| `[4,13,11,3,7,9,12,0]` | `[10,7,3,7,15,9,4,1]` | The same two ports | `PhaseThreeNine` |
| `[14,13,1,3,17,14,2,5]` | `[10,7,3,7,15,9,5,10]` | `norm(R,0).exit = 1`, `norm(reverse R,1).exit = 0` | `PhaseThreeLastTen` |

Here `norm` is the imported base10 normalization, and all coefficients of `R` are at most18. The first two use the published `pairMiddle` definition; the third uses the published `mixed` definition. The complete original phase3 window includes discarded4 and satisfies the actual physical guards.

The first and third constructions specialize the already published `resetMiddle T`. Their exported width theorem takes `T.length = 3` and obtains both seam widths18. The middle reset, its established bounds, and its earlier normalization facts are reused. The terminal9 source perturbation is retained as a verified isolated phase3 edge; no downstream repair or ancestry result is asserted for it.

## Inverse chain

| Original accepted edge or path | Necessary consequence or exclusion | Lean endpoint |
|---|---|---|
| Phase2 target `A ++ [s,12,0]` | `s ≤ 12` | `PhaseTwoEntryLimit.phase2_target_s120_le_twelve` |
| Phase2 target `A ++ [s,5]` | `3 ≤ s` | `PhaseTwoPairLimit.phase2_previous_of_last_five_ge_three` |
| Phase3 target `A ++ [5,10]` | Source ends `[2,5]` | `PhaseThreeAncestry.phase3_last_five_ten_source_tail` |
| Phases2 then3, target `A ++ [5,10]` | Impossible | `PhaseThreeAncestry.no_two_edges_to_last_five_ten` |
| Phase3 target `A ++ [9,5,1]` | Source ends `[14,12,0]` | `PhaseThreeOldTailAncestry.phase3_last_nine_five_one_source_tail` |
| Phases2 then3, target `A ++ [9,5,1]` | Impossible | `PhaseThreeOldTailAncestry.no_two_edges_to_nine_five_one` |
| Phase4 target `A ++ [15,6]` | Source ends `[9,5,1]` or `[9,5,10]` | `PhaseFourAncestry.phase4_source_tail` |
| Phases2,3,4, target `A ++ [15,6]` | Impossible | `PhaseFourAncestry.no_three_edges_to_fifteen_six` |
| Phase5 target `A ++ [10,13]` | Source ends `[15,6]` | `PhaseFiveAncestry.phase5_source_tail` |
| Phases2,3,4,5, target `A ++ [10,13]` | Impossible | `PhaseFiveAncestry.no_four_edges_to_ten_thirteen` |

Endpoint names in the table are relative to namespace `N76FlexibleCaps`. The intermediate projections retain the full normalized prefix, source bounds, exact width relation, and the actual suffix rows. They do not assume independently chosen low or high carries.

The original phase4 window has low inlet0, high inlet0, low border `4 + lo`, high prefix `1 + hi`, and discarded5. Its last three equations force the final coefficient to1 or10. They then force the preceding pair to9,5 and its actual entering low carry to1. The target with empty `A` is handled separately: its first coefficient would be15, while the actual first-window sum is at most11. Thus the theorem has no concealed minimum-width premise.

The phase5 extension imports the phase3 `prefixPair` and `lastRows` definitions unchanged. Its new physical adapter retains actual discarded10, low inlet1, high inlet0, low border `5 + lo`, and high suffix5. The border equality forces `lo = 0`; only then is the shared algebraic `lastRows` expression rewritten with its final constant4. That algebraic reuse does not identify the physical phase5 discarded coefficient with4. The other two rows force source suffix `[15,6]` and its actual entering low carry0.

## Verification and provenance

The consolidated source set contains eleven modules and thirty-four printed endpoints. Every frozen source compiled with Lean4.19.0 and passed the official `lean4checker` replay. Twenty-two successful check receipts and seven unsuccessful build receipts are retained with their exact source snapshots. Checks use one pinned CPU, an8GiB memory limit, and1200-second CPU and wall limits. Only `propext`, `Classical.choice`, and `Quot.sound` occur in successful endpoint audits; per-endpoint attribution is recorded in the freezes.

The scalar arithmetic, actual-window adapters, source-tail implications, and final path exclusions are the new mathematical steps. The list decomposition and equal-length `zipWith` splitting follow existing adapter patterns. The published normalized middle definitions and reset-port facts are credited and imported. The phase4 suffix classification originated as a hand argument from the root worker; its formalization also supplies the short-target case. No numerical query, frozen-input change, or public repository edit was performed by this worker.

Independent semantic source review of all eleven modules is complete, with separate immutable receipts for the initial phase3 module, the seven subsequent phase2/3 modules, and the three inverse4/5 modules. Import-only relocation, candidate review, and the unchanged repository gate have now passed; the exact gate receipt is recorded below.

## Scope

These results concern specific original checker phases and terminal coefficient patterns. They do not exclude every early-phase path, establish an accepted cycle, connect a constructed family to the integer196 orbit, or prove or disprove the ordinary196 conjecture. The separate forward phase4 constructions remain valid as one-directional constructions even when an earlier path into their prescribed tail is impossible.

## Original repository gate

`python3 tools/verify.py --changed 2b6b9e90d0172343f11fbcccf5ff850c681c9ca5` passed: 11 builds/11 fresh official kernel replays/34 audits;82.954620seconds wall,81.856133seconds CPU,543816KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.
