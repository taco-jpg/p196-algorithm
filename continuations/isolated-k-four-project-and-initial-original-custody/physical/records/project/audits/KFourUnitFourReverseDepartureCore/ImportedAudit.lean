import P196.Direct196Nongrowth.KFourUnitFourReverseDepartureCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourPositiveSmallExitCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore

open Direct196Nongrowth.KFourUnitFourReverseDepartureCore

set_option autoImplicit false
set_option Elab.async false

example (G E : Nat → Nat) (U i : Nat)
    (ha : Admissible U G) (hg : carry G U = 1)
    (hm : ∀ k, k < U + 1 → nextColumns G U k = E k)
    (hroom : i + 1 < U) (hback : backCarry G U i = 1)
    (hlow : carry G (i + 1) = 1) (hbalance : E i + 9 = G i) :
    E i ≤ E (i + 1) + 1 := by
  exact @Direct196Nongrowth.KFourUnitFourReverseDepartureCore.middle_successor_lower G E U i ha hg hm hroom hback hlow hbalance

#print axioms Direct196Nongrowth.KFourUnitFourReverseDepartureCore.middle_successor_lower

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hs : ReverseNineCut A B G V U i)
    (hd : ReverseDeparture A B G E V U i)
    (hroom : i + 1 < U) (hcut : TripleLowCut E (U + 1) i) :
    E i ≠ 6 := by
  exact @Direct196Nongrowth.KFourUnitFourReverseDepartureCore.reverse_exit_ne_six A B G E V U i hC hs hd hroom hcut

#print axioms Direct196Nongrowth.KFourUnitFourReverseDepartureCore.reverse_exit_ne_six

example (A B G E : Nat → Nat) (V U i : Nat)
    (hd : ReverseDeparture A B G E V U i) (hne : E i ≠ 6) :
    ReverseDigitForm A B G E U i := by
  exact @Direct196Nongrowth.KFourUnitFourReverseDepartureCore.reverse_digit_form A B G E V U i hd hne

#print axioms Direct196Nongrowth.KFourUnitFourReverseDepartureCore.reverse_digit_form

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hs : ReverseNineCut A B G V U i)
    (hd : ReverseDeparture A B G E V U i)
    (hroom : i + 1 < V) (hzero : E i = 0) (hnext : E (i + 1) = 0) :
    ReverseZeroReturn A B G V U i := by
  exact @Direct196Nongrowth.KFourUnitFourReverseDepartureCore.reverse_zero_return A B G E V U i hC hs hd hroom hzero hnext

#print axioms Direct196Nongrowth.KFourUnitFourReverseDepartureCore.reverse_zero_return

example (A B G E : Nat → Nat) (V U m k : Nat)
    (hC : CoupledRows A B G E V U)
    (hs : ReverseNineCut A B G V U m)
    (hd : ReverseDeparture A B G E V U m)
    (hstart : TripleLowCut E (U + 1) 2)
    (hm : 2 ≤ m) (hmk : m < k) (hk : 2 * k < U + 1)
    (hhigh : 10 ≤ E k) (hband : ∀ i, 2 ≤ i → i < m → E i = 0) :
    ReverseFirstNormalForm A B G E V U m k := by
  exact @Direct196Nongrowth.KFourUnitFourReverseDepartureCore.first_reverse_normal_form A B G E V U m k hC hs hd hstart hm hmk hk hhigh hband

#print axioms Direct196Nongrowth.KFourUnitFourReverseDepartureCore.first_reverse_normal_form



open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourPositiveSmallExitCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore

open Direct196Nongrowth.KFourUnitFourReverseDepartureCore

set_option autoImplicit false
set_option Elab.async false

example (A B G E : Nat → Nat) (U i : Nat) (H : ReverseDigitForm A B G E U i) :
    (E i = 0 ∨ E i = 1 ∨ E i = 2 ∨ E i = 3 ∨ E i = 4 ∨
      E i = 5 ∨ E i = 7 ∨ E i = 8 ∨ E i = 9) ∧
    (A i = 14 + E i / 2) ∧
    (B i = 4 + E i / 2) ∧
    (backCarry B U (i + 1) = E i % 2) ∧
    (G i = E i + 9) ∧
    (¬ (A i = 17 ∧ backCarry B U (i + 1) = 0)) := by
  exact ⟨H.emitted_cases, H.incoming_value, H.source_value, H.reflected_value, H.middle_value, H.excluded_pair⟩

#print axioms Direct196Nongrowth.KFourUnitFourReverseDepartureCore.ReverseDigitForm

example (A B G : Nat → Nat) (V U i : Nat) (H : ReverseZeroReturn A B G V U i) :
    (A (i + 1) = 9) ∧
    (B (i + 1) = 4) ∧
    (G (i + 1) = 9) ∧
    (carry A (i + 1 + 1) = 1) ∧
    (backCarry A V (i + 1) = 0) ∧
    (backCarry A V (i + 1 + 1) = 0) ∧
    (carry B (i + 1 + 1) = 0) ∧
    (backCarry B U (i + 1 + 1) = 1) ∧
    (carry G (i + 1 + 1) = 1) ∧
    (backCarry G U (i + 1 + 1) = 1) ∧
    (IncomingNineCut A V (i + 1 + 1)) ∧
    (NineCut B G U (i + 1 + 1)) := by
  exact ⟨H.incoming_next, H.source_next, H.middle_next, H.incoming_low_after, H.incoming_back_next, H.incoming_back_after, H.source_low_after, H.source_back_after, H.middle_low_after, H.middle_back_after, H.incoming_cut, H.ordinary_cut⟩

#print axioms Direct196Nongrowth.KFourUnitFourReverseDepartureCore.ReverseZeroReturn

example (A B G E : Nat → Nat) (V U m k : Nat) (H : ReverseFirstNormalForm A B G E V U m k) :
    (ReverseDeparture A B G E V U m) ∧
    (ReverseNineCut A B G V U m) ∧
    (ReverseDigitForm A B G E U m) ∧
    (TripleLowCut E (U + 1) m) ∧
    (E m ≤ E (m + 1) + 1) ∧
    (1 ≤ E m → FirstExitResetCases E (U + 1) m) ∧
    (E m = 4 ∨ E m = 9 → FirstHighLanguage G E U m k) ∧
    (E m = 0 → E (m + 1) = 0 → ReverseZeroReturn A B G V U m) := by
  exact ⟨H.old_departure, H.old_cut, H.digits, H.low_cut, H.successor_lower, H.reset_cases, H.four_nine_route, H.zero_return⟩

#print axioms Direct196Nongrowth.KFourUnitFourReverseDepartureCore.ReverseFirstNormalForm

