import P196.Direct196Nongrowth.KFourUnitFourCoupledExitCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourPositiveSmallExitCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

set_option autoImplicit false
set_option Elab.async false

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 + 1 < V) (hfour : E i = 4) :
    FourLowerNext A B G E V U i := by
  exact @Direct196Nongrowth.KFourUnitFourCoupledExitCore.four_departure_lower A B G E V U i hC hD hroom hfour

#print axioms Direct196Nongrowth.KFourUnitFourCoupledExitCore.four_departure_lower

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V) (hzero : E i = 0) :
    ZeroNext A B G E V U i := by
  exact @Direct196Nongrowth.KFourUnitFourCoupledExitCore.zero_departure_next A B G E V U i hC hD hroom hzero

#print axioms Direct196Nongrowth.KFourUnitFourCoupledExitCore.zero_departure_next

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hi0 : 0 < i) (hi : i < V)
    (hs : ReverseNineCut A B G V U i) (hA9 : A i = 9) :
    ReverseNineCut A B G V U (i + 1) ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 := by
  exact @Direct196Nongrowth.KFourUnitFourCoupledExitCore.reverse_nine_continue A B G E V U i hC hi0 hi hs hA9

#print axioms Direct196Nongrowth.KFourUnitFourCoupledExitCore.reverse_nine_continue

example (A B G E : Nat → Nat) (V U a n : Nat)
    (hC : CoupledRows A B G E V U) (ha0 : 0 < a)
    (hs : ReverseNineCut A B G V U a) (hroom : a + n ≤ V)
    (hband : ∀ i, a ≤ i → i < a + n → A i = 9) :
    ReverseNineCut A B G V U (a + n) ∧
      (∀ i, a ≤ i → i < a + n →
        A i = 9 ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 ∧ ReverseNineCut A B G V U i) := by
  exact @Direct196Nongrowth.KFourUnitFourCoupledExitCore.reverse_nine_walk A B G E V U a n hC ha0 hs hroom hband

#print axioms Direct196Nongrowth.KFourUnitFourCoupledExitCore.reverse_nine_walk

example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hi0 : 0 < i) (hi : i < V)
    (hs : ReverseNineCut A B G V U i) (hne : A i ≠ 9) :
    ReverseDeparture A B G E V U i := by
  exact @Direct196Nongrowth.KFourUnitFourCoupledExitCore.reverse_nine_departure A B G E V U i hC hi0 hi hs hne

#print axioms Direct196Nongrowth.KFourUnitFourCoupledExitCore.reverse_nine_departure

example (A B G E : Nat → Nat) (V U a n : Nat)
    (hC : CoupledRows A B G E V U) (ha0 : 0 < a)
    (hroom : a + n < V) (hs : ReverseNineCut A B G V U a)
    (hhigh : 10 ≤ E (a + n)) :
    ∃ m, a ≤ m ∧ m < a + n ∧ ReverseNineCut A B G V U m ∧
      ReverseDeparture A B G E V U m ∧
      (∀ i, a ≤ i → i < m →
        A i = 9 ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 ∧ ReverseNineCut A B G V U i) := by
  exact @Direct196Nongrowth.KFourUnitFourCoupledExitCore.reverse_first_exit_before_high A B G E V U a n hC ha0 hroom hs hhigh

#print axioms Direct196Nongrowth.KFourUnitFourCoupledExitCore.reverse_first_exit_before_high



open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourPositiveSmallExitCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

set_option autoImplicit false
set_option Elab.async false

example (A B G E : Nat → Nat) (V U : Nat) :
    CoupledRows A B G E V U ↔ (
      (Admissible V A) ∧
      (carry A V = 1) ∧
      (U = V + 1) ∧
      (∀ k, k < U → nextColumns A V k = B k) ∧
      (SameEdges B G E U) ∧
      (LowWordContext E (U + 1))) := by
  constructor
  · intro h
    exact ⟨h.incoming_admissible, h.incoming_growing, h.width, h.incoming_columns, h.outgoing, h.final_low⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    exact ⟨h0, h1, h2, h3, h4, h5⟩

#print axioms CoupledRows

example (A B G E : Nat → Nat) (V U i : Nat) :
    RetainedDeparture A B G E V U i ↔ (
      (IncomingNineCut A V i) ∧
      (4 ≤ A i) ∧
      (A i ≤ 8) ∧
      (carry A (i + 1) = 0) ∧
      (B i = A i + 10) ∧
      (E i + 9 = 2 * A i + backCarry B U (i + 1)) ∧
      (NineCut B G U i) ∧
      (NineExit B G E U i) ∧
      (TripleLowCut E (U + 1) i)) := by
  constructor
  · intro h
    exact ⟨h.incoming_cut, h.incoming_lower, h.incoming_upper, h.incoming_next_low, h.source_value, h.emitted_balance, h.source_cut, h.exit, h.low_cut⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

#print axioms RetainedDeparture

example (A B G E : Nat → Nat) (V U i : Nat) :
    FourLowerNext A B G E V U i ↔ (
      (A i = 6) ∧
      (G i = 13) ∧
      (backCarry B U (i + 1) = 1) ∧
      (E (i + 1) = 9) ∧
      (B (i + 1) = 12) ∧
      (carry B (i + 1 + 1) = 1) ∧
      (backCarry B U (i + 1 + 1) = 0) ∧
      (G (i + 1) = 5) ∧
      (carry G (i + 1 + 1) = 0) ∧
      (backCarry G U (i + 1) = 0) ∧
      ((A (i + 1) = 6 ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0) ∨
    (A (i + 1) = 15 ∧ carry A (i + 1 + 1) = 1 ∧ backCarry A V (i + 1) = 1)) ∧
      (TripleNineCut E (U + 1) (i + 1 + 1))) := by
  constructor
  · intro h
    exact ⟨h.incoming_current, h.middle_current, h.source_back_next, h.output_next, h.source_next, h.source_low_after, h.source_back_after, h.middle_next, h.middle_low_after, h.middle_back_next, h.incoming_cases, h.output_cut_after⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

#print axioms FourLowerNext

example (A B G : Nat → Nat) (V U i : Nat) :
    ReverseNineCut A B G V U i ↔ (
      (carry A i = 0) ∧
      (backCarry A V i = 1) ∧
      (A (i - 1) = 9) ∧
      (carry B i = 1) ∧
      (backCarry B U i = 0) ∧
      (carry G i = 1) ∧
      (backCarry G U i = 1) ∧
      (G (i - 1) = 9)) := by
  constructor
  · intro h
    exact ⟨h.incoming_low, h.incoming_back, h.previous_incoming, h.source_low, h.source_back, h.middle_low, h.middle_back, h.previous_middle⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

#print axioms ReverseNineCut

example (A B G E : Nat → Nat) (V U i : Nat) :
    ZeroNext A B G E V U i ↔ (
      (A i = 4) ∧
      (G i = 9) ∧
      (A (i + 1) = 9) ∧
      (carry A (i + 1 + 1) = 0) ∧
      (backCarry A V (i + 1) = 1) ∧
      (backCarry A V (i + 1 + 1) = 1) ∧
      (B (i + 1) = 14) ∧
      (carry B (i + 1 + 1) = 1) ∧
      (G (i + 1) = 9 + backCarry B U (i + 1 + 1)) ∧
      (carry G (i + 1 + 1) = 1) ∧
      (backCarry G U (i + 1) = 1) ∧
      (E (i + 1) = backCarry B U (i + 1 + 1)) ∧
      (E (i + 1) ≤ 1) ∧
      (E (i + 1) = 0 → ReverseNineCut A B G V U (i + 1 + 1))) := by
  constructor
  · intro h
    exact ⟨h.incoming_current, h.middle_current, h.incoming_next, h.incoming_low_after, h.incoming_back_next, h.incoming_back_after, h.source_next, h.source_low_after, h.middle_next, h.middle_low_after, h.middle_back_next, h.output_next, h.output_bound, h.reverse_entry⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

#print axioms ZeroNext

example (A B G E : Nat → Nat) (V U i : Nat) :
    ReverseDeparture A B G E V U i ↔ (
      (14 ≤ A i) ∧
      (A i ≤ 18) ∧
      (carry A (i + 1) = 1) ∧
      (B i + 10 = A i) ∧
      (4 ≤ B i) ∧
      (B i ≤ 8) ∧
      (carry B (i + 1) = 0) ∧
      (G i = 2 * B i + 1 + backCarry B U (i + 1)) ∧
      (9 ≤ G i) ∧
      (G i ≤ 18) ∧
      (carry G (i + 1) = 1) ∧
      (E i + 28 = 2 * A i + backCarry B U (i + 1)) ∧
      (E i + 9 = G i) ∧
      (E i ≤ 9) ∧
      (backCarry A V (i + 1) ≤ 1) ∧
      (backCarry B U (i + 1) ≤ 1) ∧
      (backCarry G U (i + 1) ≤ 1) ∧
      (G i = 9 → backCarry G U (i + 1) = 1)) := by
  constructor
  · intro h
    exact ⟨h.incoming_lower, h.incoming_upper, h.incoming_next_low, h.source_relation, h.source_lower, h.source_upper, h.source_next_low, h.middle_value, h.middle_lower, h.middle_upper, h.middle_next_low, h.emitted_balance, h.middle_balance, h.emitted_upper, h.incoming_next_back_bit, h.source_next_back_bit, h.middle_next_back_bit, h.nine_orientation⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

#print axioms ReverseDeparture

