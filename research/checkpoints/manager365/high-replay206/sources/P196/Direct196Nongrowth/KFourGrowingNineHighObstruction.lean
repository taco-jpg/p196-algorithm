import P196.Foundations.LychrelDigitSums

/-!
Literal extraction of the existing opposite growing-nine cut proof.
The two SAME admissible rows, all true carry ports, and the endpoint
case a=K are unchanged. This creates a minimal verification unit;
it supplies no new mathematical credit or original196 occurrence claim.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourGrowingNineHighObstruction

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap

set_option autoImplicit false
set_option Elab.async false

structure GrowingNineHighCut (q z : Nat → Nat) (K a : Nat) : Prop where
  previous : q (a - 1) = 9
  q_low : carry q a = 0
  q_back : carry q (K - a) = 1
  z_low : carry z a = 1
  z_back : carry z (K + 1 - a) = 1

theorem growing_nine_high_step
    (q z : Nat → Nat) (K a : Nat)
    (hQ : Admissible K q) (hZ : Admissible (K + 1) z)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns q K i = z i)
    (ha0 : 0 < a) (ha : a < K)
    (hCut : GrowingNineHighCut q z K a) :
    q a = 9 ∧ z a = 9 ∧ GrowingNineHighCut q z K (a + 1) := by
  have hPrevious := (folded_carry_transition q K (a - 1)
    (by omega) hQ.2.2.2.1).2
  have hPrevInner : K - 1 - (a - 1) = K - a := by omega
  have hPrevOuter : K - (a - 1) = K - a + 1 := by omega
  rw [hPrevInner, hPrevOuter, hCut.previous, hCut.q_back] at hPrevious
  have hPreviousBack : carry q (K - a + 1) = 1 := by omega
  have hGrowEq := next_column_overflow_interior q K a ha0 ha
    hQ.2.2.2.1 hGrow
  rw [hMap a (by omega), hPreviousBack, hCut.previous,
    hCut.q_low, hCut.q_back] at hGrowEq
  have hColumn := column_equation q a
  rw [hCut.q_low] at hColumn
  have hImage : z a = output q a := by omega
  have hDigit := output_bounded q a
  have hZBack := (folded_carry_transition z (K + 1) a
    (by omega) hZ.2.2.2.1).2
  rw [hCut.z_back] at hZBack
  have hZInnerBit := carry_bounded z (K + 1) hZ.2.2.1
    (K + 1 - 1 - a) (by omega)
  have hZNine : z a = 9 := by omega
  have hQBound := hQ.2.2.1 a ha
  have hQNine : q a = 9 := by omega
  have hQNext : carry q (a + 1) = 0 := by omega
  have hQBack := (folded_carry_transition q K a ha hQ.2.2.2.1).2
  rw [hCut.q_back, hQNine] at hQBack
  have hQInnerBit := carry_bounded q K hQ.2.2.1
    (K - 1 - a) (by omega)
  have hQInnerOne : carry q (K - 1 - a) = 1 := by omega
  have hQIndex : K - (a + 1) = K - 1 - a := by omega
  have hZNext : carry z (a + 1) = 1 := by
    change (z a + carry z a) / 10 = 1
    simp only [hZNine, hCut.z_low, Nat.reduceAdd, Nat.reduceDiv]
  have hZInnerOne : carry z (K + 1 - 1 - a) = 1 := by
    rw [hZNine] at hZBack
    omega
  have hZIndex : K + 1 - (a + 1) = K + 1 - 1 - a := by omega
  refine ⟨hQNine, hZNine, ?_⟩
  refine ⟨?_, hQNext, ?_, hZNext, ?_⟩
  · simpa only [Nat.add_sub_cancel] using hQNine
  · simpa only [hQIndex] using hQInnerOne
  · simpa only [hZIndex] using hZInnerOne

theorem growing_nine_high_cut_impossible
    (q z : Nat → Nat) (K a : Nat)
    (hQ : Admissible K q) (hZ : Admissible (K + 1) z)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns q K i = z i)
    (ha0 : 0 < a) (ha : a ≤ K)
    (hCut : GrowingNineHighCut q z K a) : False := by
  have hWalk : ∀ n, a + n ≤ K → GrowingNineHighCut q z K (a + n) := by
    intro n
    induction n with
    | zero =>
        intro _hRoom
        simpa only [Nat.add_zero] using hCut
    | succ n ih =>
        intro hRoom
        have hAt := ih (by omega)
        have hStep := growing_nine_high_step q z K (a + n)
          hQ hZ hGrow hMap (by omega) (by omega) hAt
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using hStep.2.2
  have hIndex : a + (K - a) = K := by omega
  have hEnd : GrowingNineHighCut q z K K := by
    have h := hWalk (K - a) (by omega)
    simpa only [hIndex] using h
  have hEndLow := hEnd.q_low
  omega

#print axioms GrowingNineHighCut
#print axioms growing_nine_high_step
#print axioms growing_nine_high_cut_impossible

end Direct196Nongrowth.KFourGrowingNineHighObstruction
