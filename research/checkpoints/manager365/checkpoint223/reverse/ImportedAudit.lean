import P196.Direct196Nongrowth.KFourUnitFourReverseContinuationCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourPositiveSmallExitCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore

open Direct196Nongrowth.KFourUnitFourReverseContinuationCore

set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i + 1 < L)
    (hs : TripleLowCut q L i) (h8 : q i = 8) :
    q (i + 1) ≤ 14 := by
  exact @Direct196Nongrowth.KFourUnitFourReverseContinuationCore.eight_successor_le_fourteen q L i hC hroom hs h8

#print axioms Direct196Nongrowth.KFourUnitFourReverseContinuationCore.eight_successor_le_fourteen

example (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i + 1 < L)
    (hs : TripleLowCut q L i) (h7 : q i = 7) :
    7 ≤ q (i + 1) := by
  exact @Direct196Nongrowth.KFourUnitFourReverseContinuationCore.seven_successor_at_least_seven q L i hC hroom hs h7

#print axioms Direct196Nongrowth.KFourUnitFourReverseContinuationCore.seven_successor_at_least_seven

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hs : ReverseNineCut A B G V U i)
    (hd : ReverseDeparture A B G E V U i)
    (hroom : i + 1 < V) :
    B (i + 1) + 10 =
      A i + (A (i + 1) + 1) % 10 + backCarry A V (i + 1) ∧
    A i ≤ B (i + 1) + 10 ∧ B (i + 1) ≤ A i := by
  exact @Direct196Nongrowth.KFourUnitFourReverseContinuationCore.reverse_following_incoming A B G E V U i hC hs hd hroom

#print axioms Direct196Nongrowth.KFourUnitFourReverseContinuationCore.reverse_following_incoming

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hs : ReverseNineCut A B G V U i)
    (hd : ReverseDeparture A B G E V U i)
    (hroom : i + 1 < V) (hcut : TripleLowCut E (U + 1) i) :
    E i ≠ 8 := by
  exact @Direct196Nongrowth.KFourUnitFourReverseContinuationCore.reverse_exit_ne_eight A B G E V U i hC hs hd hroom hcut

#print axioms Direct196Nongrowth.KFourUnitFourReverseContinuationCore.reverse_exit_ne_eight

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hs : ReverseNineCut A B G V U i)
    (hd : ReverseDeparture A B G E V U i)
    (hroom : i + 1 < V) (hcut : TripleLowCut E (U + 1) i)
    (h4 : E i = 4) :
    ReverseFourFollowing A B G E V U i := by
  exact @Direct196Nongrowth.KFourUnitFourReverseContinuationCore.reverse_four_following A B G E V U i hC hs hd hroom hcut h4

#print axioms Direct196Nongrowth.KFourUnitFourReverseContinuationCore.reverse_four_following

example (A B G E : Nat → Nat) (V U m k : Nat)
    (hC : CoupledRows A B G E V U)
    (hN : ReverseFirstNormalForm A B G E V U m k)
    (hm : 2 ≤ m) (hmk : m < k) (hk : 2 * k < U + 1) :
    ReverseContinuationForm A B G E V U m k := by
  exact @Direct196Nongrowth.KFourUnitFourReverseContinuationCore.refine_reverse_continuation A B G E V U m k hC hN hm hmk hk

#print axioms Direct196Nongrowth.KFourUnitFourReverseContinuationCore.refine_reverse_continuation



open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourPositiveSmallExitCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore

open Direct196Nongrowth.KFourUnitFourReverseContinuationCore

set_option autoImplicit false
set_option Elab.async false

example (A B G E : Nat → Nat) (V U i : Nat) (H : ReverseFourFollowing A B G E V U i) :
    (A i = 16) ∧
    (B i = 6) ∧
    (backCarry B U (i + 1) = 0) ∧
    (G i = 13) ∧
    (E (i + 1) = 9) ∧
    (B (i + 1) = 7) ∧
    (carry B (i + 1 + 1) = 0) ∧
    (backCarry B U (i + 1 + 1) = 0) ∧
    (G (i + 1) = 14) ∧
    (carry G (i + 1 + 1) = 1) ∧
    (backCarry G U (i + 1) = 1) ∧
    ((A (i + 1) = 0 ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0) ∨
    (A (i + 1) = 9 ∧ carry A (i + 1 + 1) = 1 ∧
      backCarry A V (i + 1) = 1 ∧ backCarry A V (i + 1 + 1) = 1)) ∧
    (TripleNineCut E (U + 1) (i + 1 + 1)) := by
  exact ⟨H.incoming_current, H.source_current, H.source_back_next, H.middle_current, H.output_next, H.source_next, H.source_low_after, H.source_back_after, H.middle_next, H.middle_low_after, H.middle_back_next, H.incoming_cases, H.output_cut_after⟩

#print axioms Direct196Nongrowth.KFourUnitFourReverseContinuationCore.ReverseFourFollowing

example (A B G E : Nat → Nat) (V U m k : Nat)
    (H : ReverseContinuationForm A B G E V U m k) :
  ReverseFirstNormalForm A B G E V U m k ∧
  E m ≠ 8 ∧
  (E m = 7 → 7 ≤ E (m + 1)) ∧
  (E m = 4 → ReverseFourFollowing A B G E V U m)
 := by
  exact H

#print axioms Direct196Nongrowth.KFourUnitFourReverseContinuationCore.ReverseContinuationForm
