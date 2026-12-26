# Incoming20: nine observed private elaboration failures

This source-only repair addresses the nine errors in the immutable compiler diagnostic from run 51883796027. All twenty public theorem statements, all twenty complete public proof bodies, the four imports, every option, every public axiom-print command, 和 the complete 13,441-byte imported audit remain unchanged. The repaired source has not been compiled.

## Evidence 和 exact scope

The root-owned original record reports a failed compiler attempt of 23.683 seconds, no memory panic, no object, 和 no accepted target. The twenty axiom-print outputs containing `sorryAx` arose from failed elaboration. They are not acceptance evidence. The original terminal was collected once by root. This repair used only the already published `compiler-diagnostic.txt` at afc27851b4b6817f6a1413e0014532c812f9d275.

SOURCE_DELTA.json records twelve complete before/after substitutions with sequential-current UTF-16 offsets. The executed forward reconstruction produces the paired 171,270-byte repaired source; the inverse recovers the exact 169,418-byte dcb2 source. The audit reuses its original Git blob. Historical genuine source/API review 8f012d8d32d29079e0b873887f127d82779f81e5 remains attributed to the original source. A fresh independent repair review is pending.

## Four unused private binders

The unused `hx` binders in `zero_after_high_one`, `nongrowing_four_upper_one`, 和 `nongrowing_thirteen_upper_one` are renamed `_hx`. The unused `hb` in `incoming_seventh_zero_cuts` becomes `_hb`. Hypothesis types, argument order, conclusions, 和 proof bodies at those sites are unchanged. No linter option is disabled.

## Two successor-width transports

Both predecessor proofs already contain `hw : nextWidth p L = L + 1` 和 the required lower bound `hW` on the actual successor width. The failed term attempted a dependent cast inside `Nat.le_of_succ_le_succ`; the compiler explicitly reported that its expected successor inequality was absent from both sides of `hw`.

The repair copies `hW` to `hW'`, rewrites only that local fact with `hw`, 和 then applies `Nat.le_of_succ_le_succ`. The resulting fact is `5 ≤ L`. This exposes the existing width equality to elaboration without adding a width premise.

## Growing five to fourteen

The unchanged hypotheses are `x≤18`, `b≤1`, `c≤1`, `(x+c)/10=b`, 和 `14=x%10+(5+b)%10`. The unchanged conclusion is `(x=9 ∧ b=0 ∧ c=0) ∨ (x=18 ∧ b=1)`.

The proof now splits the actual bit `b`.

- For `b=0`, the high-cut equation forces `x<10`. Rewriting the remainder makes the emission `14=x+5`, hence `x=9`; the same cut equation then forces `c=0`.
- For `b=1`, the literal remainder becomes six, yielding `x%10=8`. The cut equation 和 `c≤1` imply `x≥9`. A value below ten would contradict that remainder, so `x≥10`. The bound `x≤18` then fixes `x/10=1`. The quotient/remainder identity `Nat.mod_add_div` yields `x=18`.

A fresh finite author diagnostic over all 76 assignments `x∈[0,18]`, `b,c∈[0,1]` found exactly `(9,0,0)`, `(18,1,0)`, 和 `(18,1,1)`. This is a check of the rewritten scalar statement, not a native proof result.

## Growing eighteen to eighteen

The observed failed `v9=18` step belongs to `growing_eighteen_tail_without_center`. The new private helper `growing_after_eighteen_to_eighteen_profile` isolates three natural variables.

It retains the bounds `x≤18`, `e≤1`, `e'≤1`, the actual high-cut relation `(x+e')/10=e`, 和 the actual emission `18=(x+1)%10+(18+e)%10`. The two upper cuts remain distinct.

The bound on `e` gives `(18+e)/10=1`; quotient/remainder decomposition gives `(18+e)%10=8+e`. Since `(x+1)%10<10`, the emitted eighteen forces `e=1`. The cut relation 和 `e'≤1` imply `x≥9`. Together with `x≤18`, this fixes `(x+1)/10=1`. A second quotient/remainder decomposition yields `x=18`.

The caller copies the actual `hVR9`, rewrites the already-proved `v8=18`, explicitly states the resulting scalar emission, 和 passes the existing `v9≤18`, `e≤1`, `e'≤1`, 和 `hV9` to the helper. The previously unused `_hv9` binder becomes `hv9` because its existing bound is now used. The remaining contradiction proof is unchanged. No cut equality, substitute history, or independent row is introduced.

A fresh finite author diagnostic over the 76 assignments `x∈[0,18]`, `e,e'∈[0,1]` found exactly `(18,1,0)` 和 `(18,1,1)`, with no counterexample. Native elaboration remains pending.

## Actual row-five emission normalization

The original `hRout5` includes
`(0+1)%10 + (0+carry R.2 (R.1-(1+5)))%10`.
Its attempted `change` failed the compiler's definitional-equality check.

The repair uses only
`simp only [Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] at hRout5`.
This evaluates the explicit constant additions 和 remainders without unfolding the actual iterated folded history.

## Core tactic compatibility correction

Independent reviewer researcher126 identified that the first prepared proof used the unavailable `by_contra` tactic spelling. The immutable a619 pair 和 3c18 complete packet remain preserved. The d940 successor changes only that step to `apply Decidable.byContradiction` followed by `intro h`. This keeps the same contradiction proposition 和 proof argument, adds no import, 和 changes no public body or type. It is a static compatibility correction, not a new observed native failure.

## Verification boundary

The original a619 preparation completed 101 static/source checks: whole forward/inverse reconstruction, twenty complete public type/audit equalities, twenty complete public proof-body equalities, original imports/options preservation, exact source/audit readbacks, 和 the two small arithmetic diagnostics covering 152 assignments total.

The d940 compatibility successor adds 15 fresh checks covering its exact forward/inverse, the full cumulative twelve-patch inverse, unchanged public bodies/types/imports/options/commands, 和 both complete paired readbacks. The earlier finite scalar diagnostics are retained without repetition.

No repaired compilation, official same-object replay, imported-audit execution, kernel-axiom observation, object file, performance result, or native acceptance is claimed. The fresh independent source/API repair review 和 root-owned strict native stages remain separate requirements.
