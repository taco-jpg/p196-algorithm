import P196.Direct196Nongrowth.KFourUnitFourPositiveInteriorCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
set_option autoImplicit false
set_option Elab.async false

example (A B : Nat → Nat) (V i : Nat)
    (ha : Admissible V A) (hg : carry A V = 1)
    (hmap : ∀ k, k < V + 1 → nextColumns A V k = B k)
    (hi0 : 0 < i) (hi : i < V) (hs : IncomingNineCut A V i)
    (hB : B i = 9) :
    IncomingNineCut A V (i + 1) ∧ A i = 9 := by
  exact @Direct196Nongrowth.KFourUnitFourPositiveInteriorCore.incoming_nine_continue A B V i ha hg hmap hi0 hi hs hB

#print axioms Direct196Nongrowth.KFourUnitFourPositiveInteriorCore.incoming_nine_continue

example (A B : Nat → Nat) (V a n : Nat)
    (ha : Admissible V A) (hg : carry A V = 1)
    (hmap : ∀ k, k < V + 1 → nextColumns A V k = B k)
    (ha0 : 0 < a) (hs : IncomingNineCut A V a)
    (hroom : a + n ≤ V) (hband : ∀ i, a ≤ i → i < a + n → B i = 9) :
    IncomingNineCut A V (a + n) ∧
      (∀ i, a ≤ i → i < a + n → A i = 9 ∧ IncomingNineCut A V i) := by
  exact @Direct196Nongrowth.KFourUnitFourPositiveInteriorCore.incoming_nine_walk A B V a n ha hg hmap ha0 hs hroom hband

#print axioms Direct196Nongrowth.KFourUnitFourPositiveInteriorCore.incoming_nine_walk

example (A B G E : Nat → Nat) (V U j : Nat)
    (ha : Admissible V A) (hg : carry A V = 1) (hwidth : U = V + 1)
    (hmap : ∀ k, k < U → nextColumns A V k = B k)
    (hA2 : A 2 = 9) (hl3 : carry A 3 = 1) (hb3 : backCarry A V 3 = 0)
    (hj : 3 ≤ j) (hleft : 2 * j + 2 ≤ U)
    (hband : ∀ i, 2 ≤ i → i < j → B i = 9)
    (hexit : NineExit B G E U j) :
    (∀ i, 3 ≤ i → i < j → A i = 9 ∧ IncomingNineCut A V i) ∧
    IncomingNineCut A V j ∧
    4 ≤ A j ∧ A j ≤ 8 ∧ carry A (j + 1) = 0 ∧
    B j = A j + 10 ∧
    E j + 9 = 2 * A j + backCarry B U (j + 1) ∧
    E j = 2 * A j + backCarry B U (j + 1) - 9 := by
  exact @Direct196Nongrowth.KFourUnitFourPositiveInteriorCore.first_departure_incoming_drop A B G E V U j ha hg hwidth hmap hA2 hl3 hb3 hj hleft hband hexit

#print axioms Direct196Nongrowth.KFourUnitFourPositiveInteriorCore.first_departure_incoming_drop

example (Z Y A : Nat → Nat) (V i : Nat)
    (hz : Admissible V Z) (hy : Admissible V Y)
    (hz0 : carry Z V = 0) (hy0 : carry Y V = 0)
    (hZY : ∀ k, k < V → nextColumns Z V k = Y k)
    (hYA : ∀ k, k < V → nextColumns Y V k = A k) (hi : i < V) :
    A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
      20 * (carry Z (i + 1) + backCarry Z V i) =
      4 * Z i + carry Y i + backCarry Y V (i + 1) +
        2 * carry Z i + 2 * backCarry Z V (i + 1) := by
  exact @Direct196Nongrowth.KFourUnitFourPositiveInteriorCore.two_nongrowing_port_balance Z Y A V i hz hy hz0 hy0 hZY hYA hi

#print axioms Direct196Nongrowth.KFourUnitFourPositiveInteriorCore.two_nongrowing_port_balance

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
set_option autoImplicit false
set_option Elab.async false

example (A : Nat → Nat) (V i : Nat) (h : IncomingNineCut A V i) :
    carry A i = 1 ∧ backCarry A V i = 0 ∧ A (i - 1) = 9 :=
  ⟨h.low, h.back, h.previous⟩
