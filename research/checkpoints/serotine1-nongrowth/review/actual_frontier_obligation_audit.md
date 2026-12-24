# Actual196 frontier obligation audit

**Status: source audit 和 unproved research notes.** No compiler, checker, new census, or duplicate proof was run. Exact inspected source bindings appear in `actual_frontier_obligation_audit.json`. No additional digit-sum research lane is proposed.

## Exact remaining premise

`GlobalFrontier.first_hit_global_cases` retains the original seed, ordinary time, canonical width, complete no-earlier-hit condition, 和 the final palindrome. The nongrowth alternative retains a true latest overflowing source followed by one literal block of length one through four. `ProfiledFrontier.ProfiledRun` adds earlier high-coefficient witnesses 和 a final all-low row.

The current `FullProfiledFrontier.nongrowth_palindrome_iff_terminal_guard` is exact at that same history. It does not exclude a guard. For the four-addition case, the unproved premise of `ActualFour.four_nongrowth_bad_guard_impossible` is the existence of an original physical index where the actual `TripleLowGuard` fails. Every coefficient 和 all three mirrored carry pairs must come from the same canonical source 和 its literal successors. No accepted source inspected here supplies that witness for all eligible actual196 blocks.

A width-free formulation of the nongrowth exclusion target is the following **unproved proposition**, using existing original-definition APIs:

```lean
∀ t : Nat, 110 ≤ t →
  (∀ s, s ≤ t → ¬ Lychrel196.Palindrome (Lychrel196.orbit 196 s)) →
  0 < CarryCountGrowth.outgoingCarryCount (Lychrel196.orbit 196 t)
```

By the accepted exact balance, the same target can be expressed as a strictly positive two-time mass deficit:

```lean
∀ t : Nat, 110 ≤ t →
  (∀ s, s ≤ t → ¬ Lychrel196.Palindrome (Lychrel196.orbit 196 s)) →
  DecimalMass.digitSum (Lychrel196.orbit 196 (t + 1)) <
    2 * DecimalMass.digitSum (Lychrel196.orbit 196 t)
```

The final-low row in any nongrowth frontier record has zero outgoing carry count by the existing `DecimalMass.carryCount_zero_of_small`, contradicting that proposed pointwise condition. Thus the condition would eliminate all four nongrowth lengths at once. It would leave the overflow A/B alternatives open. It is a restatement of the actual carry-survival difficulty, not a new invariant or evidence that a proof is available.

## Existing results that cannot fill the premise

- `CarryCountGrowth.outgoingCarryCount_196_unbounded_after` gives a later time with arbitrarily many carries. Its existential time cannot be replaced by positivity at every time.
- `Agent423.TemporalResidues.orbit196_mod99_table` already supplies the exact six-phase residue cycle. `no_mod99_only_palindrome_exclusion` rules out an exclusion predicate depending only on that residue.
- `IncomingFourControl.small_residue_matches` 和 `wide_residue_matches` certify that the displayed incoming10000 controls can match actual residue phases. `wide_width_bounds` also matches the coarse width inequalities at the stated clocks. Those facts supply no full ancestry from196.
- `Orbit196N228Separation.actual105_palindrome_mass_observation_collision` matches ordered exterior11 blocks, exact width49, residue11 modulo99, 和 exact digit sum281. Its accompanying no-classifier theorem already obstructs a new invariant depending only on those current-state observations.
- `ProfiledRun.earlier_high` does not track one persistent witness. Its witness position can change between earlier rows. A claim that one such witness must survive into the last row remains additional actual-history mathematics.

## Deferred control-ancestry observation

An unformalized outer-digit check suggests that the small control root `100529` has no *earlier* ordinary reverse-and-add predecessor, even though its own next transition is the certified overflow into `1025530`.

For a same-width predecessor, units9 和 leading1 of the output cannot arise from the same symmetric source coefficient with binary incoming carries. For a width-five overflowing predecessor, the units9 force outer source coefficient9 和 initial outgoing carry0. The tens2 would then force the next coefficient to be2 or12. Its reflected output could be2 or3, whereas the corresponding target digit is0. The wide repeated control begins with100 和 ends with29, so the same suggested boundary obstruction applies.

This observation has **no Lean formalization or new verification in this audit**. It is recorded only as a precise question for the already-owned incoming10000 investigation. Even if verified, it would reject the displayed control family; it would not exclude every incoming10000 first-hit record. No incoming-prefix proof was started here.
