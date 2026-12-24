# Leading-coefficient foundation reuse and semantic review

Read-only audit for the V3 post-contact leading-inlet continuation. All historical source pins below are from accepted baseline `f0226331937874c910faa84d6bf48c4f426e94a3`. Six central local files were independently matched to their Git blob hashes. No graph, census, compiler run, or new source module was added by this audit.

## Reuse the actual scalar transition

`ActualScalar.actual_scalar_step` proves `(nextColumns q L 0, carry q L) = ScalarClock.step (q 0) (actualControl q L)` under the complete `FoldedDecimal.Admissible L q` condition. `actualControl` is the actual carry entering column `L-1`, converted to Bool. Width one is included.

`ScalarOrbit.actual_step_at` already gives this same equation at every actual `iterPairs` time, using `iterPairs_admissible`. Its `outerAt`, `controlAt`, and `overflowAt` observe the same changing-width whole-word state. No new iterator-step induction is needed.

The generic `ScalarClock.step` is reusable here. The separately defined `ScalarClock.phase` and `ClockSegment` describe a specific SEVEN-phase scalar orbit and must not be identified with the V3 eight-phase cap or with arbitrary alternating overflow.

## Existing small-head and exceptional-head statements

- `NormalizationBridge.outer_small_no_overflow` already proves actual final carry0 from admissibility and head at most8.
- `FoldedDecimal.next_column_no_overflow` and `next_column_overflow_outer` already give the exact leading transition with all carry terms.
- `Agent421Overflow.neutral_schedule` records the head9 exception in its existing general-base Int model: at base10, head9 with actual overflow1 emits head10, then another overflow1 emits head1, followed by no overflow. This is an exact historical reference, not a definitional identification with the Nat scalar API.

No existing temporal nine-clock head8/inlet0 exclusion was found among the inspected scalar, exterior, clock, and history endpoints. Similarly named alternating6/12 strip and alternating13/14 bulk statements are spatial and do not supply it. Runtime owns the new narrow scalar consumer.

## Existing ordinary-number alignment

Take `D = Agent120.Neutral.digits 10 N` for `N>0`.

1. `MultiCounterJunction.NoGo.digits_canonical` and `digits_ne_nil` supply the actual canonical digit-list hypotheses.
2. `PaperRegularNoReturn.list_canonical`, `Agent422DecimalCompatibility.canonical_iff`, and the existing `val_digits` supply `DecimalDigits.Canonical N (digitAt D) D.length`.
3. `PaperRegularNoReturn.columnSum_list` and `Agent422DecimalCompatibility.columnSum_eq` identify the indexed columns with `digitAt (pairs D)`, exactly the current `sourceWord N`.
4. `NormalizationBridge.canonical_admissible` and `admissible_congr` supply complete admissibility, including the odd-center parity condition.
5. `OverflowCarryNormalization.iterPairs_representation` binds every indexed state to canonical digits of `Lychrel196.orbit N t`. `PaperRegularNoReturn.canonical_columns_unique` identifies the width and all in-range columns with any newly computed canonical digit list of the same integer.
6. `PaperX07Predecessors.decimal_step_eq` and `decimal_orbit_eq` identify those ordinary operations with the already used `Agent120.Neutral.step 10` and `orbit 10`.

Start with the actual digits of N. Evaluating `sourceWord N` gives the NEXT integer, so substituting `val 10 (sourceWord N)` would introduce a one-step shift.

`Agent8.CanonicalPair` alone does not supply the odd-center parity required by Admissible. The helper `even_canonical_admissible` explicitly assumes even width; actual overflow changes width. The canonical-digit route above avoids any artificial even-width premise.

An alternative existing list interface is `Agent8.canonical_step` in ActualWordBridge: canonical successor, exact head update via nextExterior, exact width increment via overflow, and the actual lastInput bound. `actual_path_evolves` and `actual_width` are its iterated consumers. `Agent109.Compat.pairWord_step` and `pairWord_orbit` connect that list orbit to the accepted ordinary Lychrel196 orbit.

## RootClockCriterion semantic review

`RootClockCriterion.lean` reviewed at Git-content hash `266f35acaa9fd099e10231ec263054ada0fbcf2a` (5241 bytes): PASS, with compilation pending.

The three-step low/high/low lemma keeps the final no-overflow hypothesis, which excludes the intermediate9-to10 branch. The nine-clock theorem then derives the intended successive low-head bounds without silently replacing that exceptional branch. `orbit_nine_clocks_force_one` uses existing actual_step_at at the same `start+t`; the final mismatch index is correctly `t<=8`. The actual control is not a freely selected bit. No theorem here establishes that the original V3 families force control0, and the bounded relaxed24-edge diagnostic is not treated as an actual cycle.

## Registry status

The scalar modules already occur in the canonical registry. Their historical labels retain 'Draft, not reviewed' while recording compilation and axiom auditing at consolidation. This read-only audit is not a new official replay receipt. A fresh consumer should import the sources unchanged and pass the canonical gate with its dependency closure.

## Source pins

| Repository path | Git blob |
| --- | --- |
| `lean/P196/Drafts/D20261015ScalarClockFormalActualScalar/ActualScalar.lean` | `0b961e114bb8cd9fa9fbe9617d8ea39e864166bb` |
| `lean/P196/Drafts/D20261015ScalarClockFormalScalarClock/ScalarClock.lean` | `380794336bfc106f92e83143ac03c8e2b5d95db0` |
| `lean/P196/Drafts/D20261015ScalarHierarchyReviewSourceSnapshots/ScalarOrbit.lean` | `e826a0af7a7f431fd70be5e1811de1db07974a18` |
| `lean/P196/Foundations/LychrelDigitSums.lean` | `8a865176625283648a8a20dd2411ed77670eb0a2` |
| `lean/P196/Foundations/ActualWordBridge.lean` | `daed5fdbdc45dcbb4545d1c333c11e64b3d614e8` |
| `lean/P196/Drafts/Agent421Agent421/Agent421OverflowClock.lean` | `151c3ea7ca0cf4d22d78e40cd4a541f8e2c68d4e` |
| `lean/P196/PaperX07Predecessors/DecimalBridge.lean` | `9c505aee9476fc1a1a0ac13ca3963c759b3c8fcd` |
| `lean/P196/PaperRegularNoReturn/Bridge.lean` | `501a3e4f673260051455320ba4049f02085e7e9b` |
| `lean/P196/Drafts/Agent422Agent422/Agent422DecimalCompatibility.lean` | `22a5a2810bcee122ab7cded182bcf059eb731602` |
| `lean/P196/Agent101ProtectedFamily/NormalizedSafety.lean` | `a01055a61bbe73fb8bed8aa836804e8cd1c06472` |
| `lean/P196/Agent101ProtectedFamily/IntegerInterfaces.lean` | `fbe0aa1952953f0564f8ff900c124456533ecbdd` |
| `lean/P196/Agent101ProtectedFamily/Compat.lean` | `361e51af528059a8fd73fc7b44a4848e7f08a667` |
| `lean/P196/MultiCounterJunction/NoGoRAA.lean` | `48a6ea5a5a41e0070217f3269b1b173f2c17fa8c` |
