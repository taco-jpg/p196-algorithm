import P196.Direct196Nongrowth.KFourUnitFourSmallCouplingCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourPositiveQuartetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

open Direct196Nongrowth.KFourUnitFourSmallCouplingCore

set_option autoImplicit false
set_option Elab.async false

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i) (hroom : i + 1 < V) :
    IncomingFollowingCell A B V i := by
  exact @Direct196Nongrowth.KFourUnitFourSmallCouplingCore.following_incoming_cell A B G E V U i hC hD hroom

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.following_incoming_cell

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i) (hroom : i + 1 < V) :
    A i ≤ B (i + 1) ∧ B (i + 1) ≤ A i + 10 := by
  exact @Direct196Nongrowth.KFourUnitFourSmallCouplingCore.following_incoming_interval A B G E V U i hC hD hroom

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.following_incoming_interval

example (A B G E : Nat → Nat) (V U i d : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i) (hroom : i + 1 < V)
    (hd : d ≤ 8) (hvalue : B (i + 1) = A i + d) :
    (A (i + 1) = d ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0) ∨
    (A (i + 1) = d + 9 ∧ carry A (i + 1 + 1) = 1 ∧ backCarry A V (i + 1) = 1) := by
  exact @Direct196Nongrowth.KFourUnitFourSmallCouplingCore.following_small_allocation A B G E V U i d hC hD hroom hd hvalue

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.following_small_allocation

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i) (hroom : i + 1 < V)
    (hvalue : B (i + 1) = A i + 10) :
    A (i + 1) = 9 ∧ carry A (i + 1 + 1) = 0 ∧
      backCarry A V (i + 1) = 1 ∧ backCarry A V (i + 1 + 1) = 1 := by
  exact @Direct196Nongrowth.KFourUnitFourSmallCouplingCore.following_maximal_allocation A B G E V U i hC hD hroom hvalue

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.following_maximal_allocation

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V) (hR : ResetGuard E (U + 1) i) (hone : E i = 1) :
    OneFollowing A B G E V U i := by
  exact @Direct196Nongrowth.KFourUnitFourSmallCouplingCore.one_following_coupled A B G E V U i hC hD hroom hR hone

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.one_following_coupled

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V) (hR : ResetGuard E (U + 1) i) (htwo : E i = 2) :
    TwoFollowing A B G E V U i := by
  exact @Direct196Nongrowth.KFourUnitFourSmallCouplingCore.two_following_coupled A B G E V U i hC hD hroom hR htwo

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.two_following_coupled

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V) (hR : ResetGuard E (U + 1) i) (hthree : E i = 3) :
    ThreeFollowing A B G E V U i := by
  exact @Direct196Nongrowth.KFourUnitFourSmallCouplingCore.three_following_coupled A B G E V U i hC hD hroom hR hthree

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.three_following_coupled

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hi0 : 0 < i) (hi : i < V)
    (hs : LockedIncomingNine A B V U i) :
    LockedIncomingNine A B V U (i + 1) ∧ A i = 9 ∧ B i = 9 := by
  exact @Direct196Nongrowth.KFourUnitFourSmallCouplingCore.locked_nine_step A B G E V U i hC hi0 hi hs

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.locked_nine_step

example (A B G E : Nat → Nat) (V U a n : Nat)
    (hC : CoupledRows A B G E V U) (ha0 : 0 < a)
    (hs : LockedIncomingNine A B V U a) (hroom : a + n ≤ V) :
    LockedIncomingNine A B V U (a + n) ∧
      (∀ i, a ≤ i → i < a + n →
        LockedIncomingNine A B V U i ∧ A i = 9 ∧ B i = 9) := by
  exact @Direct196Nongrowth.KFourUnitFourSmallCouplingCore.locked_nine_walk A B G E V U a n hC ha0 hs hroom

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.locked_nine_walk

example (A B G E : Nat → Nat) (V U a : Nat)
    (hC : CoupledRows A B G E V U) (ha0 : 0 < a) (ha : a ≤ V) :
    ¬ LockedIncomingNine A B V U a := by
  exact @Direct196Nongrowth.KFourUnitFourSmallCouplingCore.no_locked_nine A B G E V U a hC ha0 ha

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.no_locked_nine

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V) (hzero : E i = 0) : E (i + 1) = 0 := by
  exact @Direct196Nongrowth.KFourUnitFourSmallCouplingCore.zero_successor_zero A B G E V U i hC hD hroom hzero

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.zero_successor_zero



open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourPositiveQuartetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

open Direct196Nongrowth.KFourUnitFourSmallCouplingCore

set_option autoImplicit false
set_option Elab.async false

example (A B : Nat → Nat) (V i : Nat) (H : IncomingFollowingCell A B V i) :
    (A (i + 1) ≤ 18) ∧
    (backCarry A V (i + 1) ≤ 1) ∧
    (backCarry A V (i + 1 + 1) ≤ 1) ∧
    (carry A (i + 1 + 1) = A (i + 1) / 10) ∧
    (backCarry A V (i + 1) =
    (A (i + 1) + backCarry A V (i + 1 + 1)) / 10) ∧
    (B (i + 1) + 10 * carry A (i + 1 + 1) =
    A (i + 1) + A i + backCarry A V (i + 1)) := by
  exact ⟨H.coefficient_bound, H.reflected_bit, H.next_reflected_bit, H.low_quotient, H.reflected_quotient, H.balance⟩

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.IncomingFollowingCell

example (A B G E : Nat → Nat) (V U i : Nat) (H : OneFollowing A B G E V U i) :
    (IncomingFollowingCell A B V i) ∧
    (StepPorts B G E U (i + 1)) ∧
    (A i = 5) ∧
    (G i = 10) ∧
    (backCarry B U (i + 1) = 0) ∧
    (OneFollowingCases A B G E V U i) ∧
    (E (i + 1) = 0 ∨ E (i + 1) = 1 ∨ E (i + 1) = 3) := by
  exact ⟨H.incoming, H.ports, H.incoming_current, H.middle_current, H.source_back_next, H.cases, H.emitted_cases⟩

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.OneFollowing

example (A B G E : Nat → Nat) (V U i : Nat) (H : TwoFollowing A B G E V U i) :
    (IncomingFollowingCell A B V i) ∧
    (A i = 5) ∧
    (G i = 11) ∧
    (backCarry B U (i + 1) = 1) ∧
    (FifteenOneNext B G E U (i + 1)) ∧
    (4 ≤ E (i + 1) ∧ E (i + 1) ≠ 5 ∧ E (i + 1) ≠ 6) ∧
    (B (i + 1) ≤ 15) ∧
    (B (i + 1) = 10 ∨ B (i + 1) = 12 ∨
    B (i + 1) = 13 ∨ B (i + 1) = 15) ∧
    (B (i + 1) = 10 → SmallIncomingAllocation A V i 5) ∧
    (B (i + 1) = 12 → SmallIncomingAllocation A V i 7) ∧
    (B (i + 1) = 13 → SmallIncomingAllocation A V i 8) ∧
    (B (i + 1) = 15 → NineIncomingWrap A V i) ∧
    (E (i + 1) = 4 ∨ E (i + 1) = 7 ∨ E (i + 1) = 8 ∨
    E (i + 1) = 9 ∨ E (i + 1) = 10) := by
  exact ⟨H.incoming, H.incoming_current, H.middle_current, H.source_back_next, H.old_correlations, H.old_reset_bound, H.source_upper, H.source_cases, H.incoming_ten, H.incoming_twelve, H.incoming_thirteen, H.incoming_fifteen, H.emitted_cases⟩

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing

example (A B G E : Nat → Nat) (V U i : Nat) (H : ThreeFollowing A B G E V U i) :
    (IncomingFollowingCell A B V i) ∧
    (A i = 6) ∧
    (G i = 12) ∧
    (backCarry B U (i + 1) = 0) ∧
    (SixteenNext B G E U (i + 1)) ∧
    (E (i + 1) ≠ 9) ∧
    (6 ≤ B (i + 1)) ∧
    (B (i + 1) ≤ 9) ∧
    (B (i + 1) = 6 ∨ B (i + 1) = 7 ∨
    B (i + 1) = 8 ∨ B (i + 1) = 9) ∧
    (B (i + 1) = 6 →
    A (i + 1) = 0 ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0) ∧
    (B (i + 1) = 7 → SmallIncomingAllocation A V i 1) ∧
    (B (i + 1) = 8 → SmallIncomingAllocation A V i 2) ∧
    (B (i + 1) = 9 → SmallIncomingAllocation A V i 3) ∧
    (E (i + 1) = 2 ∨ E (i + 1) = 3 ∨ E (i + 1) = 7 ∨
    E (i + 1) = 8 ∨ E (i + 1) = 10 ∨ E (i + 1) = 11 ∨ E (i + 1) = 12) := by
  exact ⟨H.incoming, H.incoming_current, H.middle_current, H.source_back_next, H.old_correlations, H.old_reset_bound, H.source_lower, H.source_upper, H.source_cases, H.incoming_six, H.incoming_seven, H.incoming_eight, H.incoming_nine, H.emitted_cases⟩

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing

example (A B : Nat → Nat) (V U i : Nat) (H : LockedIncomingNine A B V U i) :
    (carry A i = 0) ∧
    (backCarry A V i = 1) ∧
    (A (i - 1) = 9) ∧
    (backCarry B U i = 1) := by
  exact ⟨H.incoming_low, H.incoming_back, H.previous_incoming, H.source_back⟩

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.LockedIncomingNine

example (A : Nat → Nat) (V i d : Nat) (H : SmallIncomingAllocation A V i d) :
  (A (i + 1) = d ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0) ∨
  (A (i + 1) = d + 9 ∧ carry A (i + 1 + 1) = 1 ∧ backCarry A V (i + 1) = 1) := by
  exact H

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.SmallIncomingAllocation

example (A : Nat → Nat) (V i : Nat) (H : NineIncomingWrap A V i) :
  A (i + 1) = 9 ∧ carry A (i + 1 + 1) = 0 ∧
    backCarry A V (i + 1) = 1 ∧ backCarry A V (i + 1 + 1) = 1 := by
  exact H

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap

example (A B G E : Nat → Nat) (V U i : Nat) (H : OneFollowingCases A B G E V U i) :
  (B (i + 1) = 5 ∧ backCarry B U (i + 1 + 1) = 0 ∧
    G (i + 1) = 11 ∧ backCarry G U (i + 1) = 1 ∧
    carry B (i + 1 + 1) = 0 ∧ carry G (i + 1 + 1) = 1 ∧ E (i + 1) = 3 ∧
    A (i + 1) = 0 ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0) ∨
  (B (i + 1) = 9 ∧ backCarry B U (i + 1 + 1) = 0 ∧ G (i + 1) = 9 ∧
    carry B (i + 1 + 1) = 1 ∧ carry G (i + 1 + 1) = 1 ∧
    E (i + 1) = backCarry G U (i + 1) ∧
    backCarry G U (i + 1 + 1) = backCarry G U (i + 1) ∧
    SmallIncomingAllocation A V i 4) := by
  exact H

#print axioms Direct196Nongrowth.KFourUnitFourSmallCouplingCore.OneFollowingCases

