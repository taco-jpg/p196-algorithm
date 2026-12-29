import P196.Direct196Nongrowth.KFourUnitFourReflectedExitCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourIncomingEndpointCore

open Direct196Nongrowth.KFourUnitFourReflectedExitCore

set_option autoImplicit false
set_option Elab.async false

example (E : Nat → Nat) (L i : Nat)
    (hC : LowWordContext E L) (hi : i < L)
    (hCut : ZeroZeroExitCut E L i) (hPositive : 5 ≤ E i) :
    ReflectedNineWordStep E L i := by
  exact @Direct196Nongrowth.KFourUnitFourReflectedExitCore.positive_zero_zero_cut_forces_nine E L i hC hi hCut hPositive

#print axioms Direct196Nongrowth.KFourUnitFourReflectedExitCore.positive_zero_zero_cut_forces_nine

example
    (A B G E Y Z : Nat → Nat) (V U k : Nat)
    (hC : CoupledRows A B G E V U)
    (hY : Admissible V Y) (hZ : Admissible V Z)
    (hYng : carry Y V = 0)
    (hYA : ∀ i, i < V → nextColumns Y V i = A i)
    (hBalance : ∀ i, i < V →
      A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
        20 * (carry Z (i + 1) + backCarry Z V i) =
        4 * Z i + carry Y i + backCarry Y V (i + 1) +
          2 * carry Z i + 2 * backCarry Z V (i + 1))
    (hk : 2 ≤ k) (hHalf : 2 * k < U + 1)
    (hCut : AncestralClosingCut A B Y Z V U (k + 1))
    (hGprev : G k = 5) (hGl : carry G (k + 1) = 0)
    (hGb : backCarry G U (k + 1) = 0)
    (hTerm : ZeroZeroExitCut E (U + 1) (k + 1)) :
    ReflectedNineWordStep E (U + 1) (k + 1) ∧
    A (k + 1) = 2 ∧ B (k + 1) = 2 ∧ G (k + 1) = 4 ∧
    Y (k + 1) = 10 ∧ Z (k + 1) = 15 ∧
    carry Y (k + 1 + 1) = 1 ∧ backCarry Y V (k + 1 + 1) = 1 ∧
    carry Z (k + 1 + 1) = 1 ∧ backCarry Z V (k + 1 + 1) = 0 ∧
    carry A (k + 1 + 1) = 0 ∧
    carry B (k + 1 + 1) = 0 ∧ backCarry B U (k + 1 + 1) = 0 ∧
    carry G (k + 1 + 1) = 0 ∧
    backCarry A V (k + 1 + 1) ≤ 1 ∧ backCarry G U (k + 1 + 1) ≤ 1 := by
  exact @Direct196Nongrowth.KFourUnitFourReflectedExitCore.closing_zero_zero_exit_survivor A B G E Y Z V U k hC hY hZ hYng hYA hBalance hk hHalf hCut hGprev hGl hGb hTerm

#print axioms Direct196Nongrowth.KFourUnitFourReflectedExitCore.closing_zero_zero_exit_survivor

example (A Y Z : Nat → Nat) (V i : Nat)
    (hY : Admissible V Y) (hZ : Admissible V Z)
    (hBalance :
      A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
        20 * (carry Z (i + 1) + backCarry Z V i) =
        4 * Z i + carry Y i + backCarry Y V (i + 1) +
          2 * carry Z i + 2 * backCarry Z V (i + 1))
    (hi : i < V) (hNine : A i = 9) :
    Z i ≠ 15 := by
  exact @Direct196Nongrowth.KFourUnitFourReflectedExitCore.incoming_nine_excludes_oldest_fifteen A Y Z V i hY hZ hBalance hi hNine

#print axioms Direct196Nongrowth.KFourUnitFourReflectedExitCore.incoming_nine_excludes_oldest_fifteen

example
    (A Y Z : Nat → Nat) (V j : Nat)
    (hY : Admissible V Y) (hZ : Admissible V Z)
    (hBalance : ∀ i, i < V →
      A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
        20 * (carry Z (i + 1) + backCarry Z V i) =
        4 * Z i + carry Y i + backCarry Y V (i + 1) +
          2 * carry Z i + 2 * backCarry Z V (i + 1))
    (hj : 3 ≤ j) (hInside : j + 3 < V)
    (h0 : Z 0 = 3) (h1 : Z 1 = 12)
    (h2 : Z 2 = 4 ∨ Z 2 = 9 ∨ Z 2 = 6)
    (hPrefix : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hTail : Z j = 6 ∧ Z (j + 1) = 5 ∧ Z (j + 2) = 4)
    (hCurrent : Z (j + 3) = 15) :
    2 * (j + 3) + 2 ≤ V := by
  exact @Direct196Nongrowth.KFourUnitFourReflectedExitCore.closing_fifteen_after_nine_prefix_is_left A Y Z V j hY hZ hBalance hj hInside h0 h1 h2 hPrefix hTail hCurrent

#print axioms Direct196Nongrowth.KFourUnitFourReflectedExitCore.closing_fifteen_after_nine_prefix_is_left

example
    (A B G E Y Z : Nat → Nat) (V U j : Nat)
    (hC : CoupledRows A B G E V U)
    (hY : Admissible V Y) (hZ : Admissible V Z)
    (hBalance : ∀ i, i < V →
      A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
        20 * (carry Z (i + 1) + backCarry Z V i) =
        4 * Z i + carry Y i + backCarry Y V (i + 1) +
          2 * carry Z i + 2 * backCarry Z V (i + 1))
    (hj : 3 ≤ j) (hHalf : 2 * (j + 2) < U + 1)
    (hCut : AncestralClosingCut A B Y Z V U (j + 3))
    (h0 : Z 0 = 3) (h1 : Z 1 = 12)
    (h2 : Z 2 = 4 ∨ Z 2 = 9 ∨ Z 2 = 6)
    (hPrefix : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hTail : Z j = 6 ∧ Z (j + 1) = 5 ∧ Z (j + 2) = 4)
    (hCurrent : Z (j + 3) = 15) :
    2 * (j + 3) + 2 ≤ V := by
  exact @Direct196Nongrowth.KFourUnitFourReflectedExitCore.closing_fifteen_left_from_frame A B G E Y Z V U j hC hY hZ hBalance hj hHalf hCut h0 h1 h2 hPrefix hTail hCurrent

#print axioms Direct196Nongrowth.KFourUnitFourReflectedExitCore.closing_fifteen_left_from_frame



open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourIncomingEndpointCore

open Direct196Nongrowth.KFourUnitFourReflectedExitCore

set_option autoImplicit false
set_option Elab.async false

example (E : Nat → Nat) (L i : Nat) (h : ZeroZeroExitCut E L i) :
    carry E i = 1 ∧ backCarry E L i = 0 ∧
    carry (row1 E L) i = 1 ∧ backCarry (row1 E L) L i = 0 ∧
    carry (row2 E L) i = 0 := by
  exact ⟨h.source_low, h.source_back, h.first_low, h.first_back, h.second_low⟩

#print axioms Direct196Nongrowth.KFourUnitFourReflectedExitCore.ZeroZeroExitCut

example (E : Nat → Nat) (L i : Nat) (h : ReflectedNineWordStep E L i) :
    E i = 9 ∧ row1 E L i = 9 ∧ row2 E L i = 9 ∧ row3 E L i = 9 ∧
    backCarry (row2 E L) L i = 1 ∧
    carry E (i + 1) = 1 ∧ backCarry E L (i + 1) = 0 ∧
    carry (row1 E L) (i + 1) = 1 ∧ backCarry (row1 E L) L (i + 1) = 0 ∧
    carry (row2 E L) (i + 1) = 0 ∧ backCarry (row2 E L) L (i + 1) = 1 := by
  exact ⟨h.source_value, h.first_value, h.second_value, h.final_value,
    h.second_back, h.source_next_low, h.source_next_back,
    h.first_next_low, h.first_next_back, h.second_next_low, h.second_next_back⟩

#print axioms Direct196Nongrowth.KFourUnitFourReflectedExitCore.ReflectedNineWordStep
