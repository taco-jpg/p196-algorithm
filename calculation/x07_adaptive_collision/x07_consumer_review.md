# X07 consumer audit after the regular-predecessor result

Status: source-level review. No new theorem or completed decimal recurrence is claimed.
Reviewed canonical source tree: `/workspace/scratch/f86b97150128/publication_checkout`.
Reviewed active coordination issue: `taco-jpg/p196-algorithm#481`, through 241 comments.
The only new X07 obligations found are the existing adaptive-gap, weighted-prefix,
actual-predecessor, and full inverse-word lanes. No competing consumer claim was found.
The active predecessor claim is comment 8023672919; downstream claim 8023675406.

## Finding

The new predecessor positivity removes the precise predecessor-gap hypothesis in
`X07AdaptiveZeros.regular_return_of_predecessor_gap_empty`. That consumer is already
implemented by root in `PredecessorCharge.lean` as
`regular_predecessor_gap_empty` and `integer_return_predecessor_charge`.
No additional currently unresolved hypothesis in the inspected existing X07 theorem
families is discharged by positivity or the proposed quantitative 6/5 return growth.

Verification boundary: the combined candidate gate at 76730e0 failed only at the
RegularPredecessor index normalization because `0<L` had not been extracted from
the bundled admissibility hypothesis. Root owns that final fix and the next gate.
The new 6*r+13<=5*s endpoint remains pending the corrected combined gate.

## Actual declarations inspected and their surviving obligations

| Source and declaration | What the new APIs can supply | What remains independent |
| --- | --- | --- |
| `PaperX07Rigidity/Main.lean`, `three_addition_classification`, `shortest_return_classification` | Once the actual target is the regular landing, its last predecessor has positive paired columns. | The actual source guard, first exit, nonpalindromic first sum, and three-addition orbit equation. Positivity is a terminal necessary condition; it supplies none of these source premises. |
| `PaperX07NextExit/Main.lean`, `next_exit_at_every_width`, `no_consecutive_three_returns` | A hypothetical later regular landing must obey the new target-growth inequality after the known first landing. | These existing next-exit exclusions are already unconditional within their stated actual-return premises. The missing indirect return has no supplied orbit equation. |
| `PaperX07Predecessors/Main.lean`, `preceding_doubling_return_bound`, `constructed_returns_do_not_restart` | No direct substitution for a generic returned quotient or the quotient 17039. | The orbit starts from a general guarded source or an eleven-addition source, not N_r. A later arbitrary guarded quotient is not necessarily the regular target. |
| `PaperX07PalindromicSources/Main.lean`, `realization_nonrestart`, `palindromic_source_nonrestart` | Same limitation as the preceding row. | Full signed-word source realizations and next-exit exclusions are already formalized. The remaining indirect composition requires a new actual bridge. |
| `X07FiveReturn/Basic.lean`, `return_all_h`; `X07FiveReturnGauge/Basic.lean`, `return_all_h`, `same_orbit_all_h` | Their common five-step target is N_(h-1), so every later regular-family return inherits the new inequality by orbit composition. | This is a thin corollary, not removal of an unproved hypothesis. No later safe bridge or renewed entrance is supplied. |
| `PaperRegularNoReturn/Main.lean`, `no_unbounded_fixed_return` | The adaptive package gives the stronger variable-time fixed-shift obstruction. | This exact consequence is already formalized in the adaptive package. Repeating it would duplicate current work. |

The precise remaining constructions in `docs/RESEARCH_GUIDE.md` section 5,
`docs/FORMALIZATION_BACKLOG.md`, `reports/AgentX07FourStepBridges.md` section 6,
and `reports/X07GaugeReturnClosure.md` are an all-parameter actual bridge,
compatible endpoint-induced entrance, phasewise nonpalindromicity, and indefinite
composition. A necessary lower bound on the target parameter cannot instantiate
those existential or closure obligations. The two four-step source families have
different endpoint quotients, so they cannot be silently identified with N_s.

## Exact inverse-word uniqueness: useful scope, remaining gap

`PaperX07ShortReturns/Rows.lean` already normalizes
`rowWord 2 (s-2)` to N_s. Its raw paired-coefficient word is

```
[10] ++ 9^(s-1) ++ [8,18,8] ++ 9^(s-1) ++ [10].
```

The sibling `repo_survey` owns the thin inverse uniqueness adapter using the
existing `ReverseAddInverse.symmetric_value_injective` theorem, the known raw
value, and the new exact predecessor width. Do not duplicate this proof.

That adapter would strengthen one-step inverse folded-state classification. It
does not identify the predecessor integer: many decimal digit splits have the
same symmetric column sums. In particular, it supplies no guarded quotient or
the previous ordinary step. A later regular return would be reduced to hitting
this exact folded target; whether the phase-16 trajectory ever hits it remains
the physical reachability problem. The currently inspected two-step inverse
prefix branches are owned by repo_survey and remain unverified until their gate.

No additional constant refinement, new scan, duplicate decoder, or independent
inverse-shape proof was started during this audit.
