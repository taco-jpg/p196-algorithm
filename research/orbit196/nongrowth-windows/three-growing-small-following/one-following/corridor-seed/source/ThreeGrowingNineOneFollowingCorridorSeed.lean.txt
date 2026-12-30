import P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRay

/-!
SOURCE_ONLY_UNCOMPILED.

Construct only the two shifted inputs hCurrent and hNextLow for
three_growing_one_nine_next_corridor at j=i+1. The original full26
hypotheses are preserved, except hSmall is replaced by d(i+1)=1.

The reflected f carry is moved from i to i+1 by back_column_equation;
it is never silently identified across indices. Scalar arithmetic
uses opaque Nat parameters. No accepted source or object is rebuilt.

The imported zero-ray strengthening is pending native acceptance.
This source does not assert the downstream corridor conclusion:
i+2<L and 4<=d(i+2)<=7 remain additional downstream obligations.
-/
namespace P196.Direct196Nongrowth.ThreeGrowingNineOneFollowingCorridorSeed

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_low_below_ten (o c n : Nat)
    (hn : n ≤ 9) (hColumn : o + 10*c = n) : c = 0 := by
  omega

private theorem scalar_low_at_ten (o c : Nat)
    (hOutput : o ≤ 9) (hColumn : o + 10*c = 10) : c = 1 := by
  omega

private theorem scalar_reflected_nine (o b c : Nat)
    (hOutput : o ≤ 9) (hIncoming : c ≤ 1)
    (hColumn : o + 10*b = 9+c) : b = c := by
  omega

theorem three_growing_nine_one_following_corridor_seed
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e) (hi : 0<i) (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : ∀ r, r<L → nextColumns f L r=a r)
    (hAE : ∀ r, r<L+1 → nextColumns a (L+1) r=e r)
    (hED : ∀ r, r<L+2 → nextColumns e (L+2) r=d r)
    (hFPrev : f (i-1)=0) (hAPrev : a (i-1)=0) (hEPrev : e (i-1)=8)
    (hFLow : carry f i=0) (hALow : carry a i=0) (hELow : carry e i=0)
    (hFi : f i=9) (hDi : d i=9) (hDOne : d (i+1)=1) :
    ((f (i+1)=1 ∧ a (i+1)=10 ∧ e (i+1)=0 ∧
        backCarry f L (i+1)=0 ∧ backCarry a (L+1) (i+1)=1) ∨
      (f (i+1)=9 ∧ a (i+1)=9 ∧ e (i+1)=0 ∧
        backCarry f L (i+1)=1 ∧ backCarry a (L+1) (i+1)=0)) ∧
    (carry f (i+2)=0 ∧ carry a (i+2)=1 ∧ carry e (i+2)=0) := by
  have hSmall : d (i+1)≤1 := by
    simpa only [hDOne] using (Nat.le_refl 1)
  have hRay :=
    P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRay.three_growing_nine_small_following_zero_iff
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall
  rcases P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing.three_growing_nine_small_following
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall with
    ⟨_hRawCases, _hZeroCase, hOneCase, hNineCase⟩

  have hIL : i<L := Nat.lt_trans (Nat.lt_succ_self i) hRoom
  have hFBackOutput : backOutput f L i ≤ 9 := by
    simpa only [backOutput] using (output_bounded f (L-1-i))
  have hFBackNextBound : backCarry f L (i+1) ≤ 1 := by
    simpa only [backCarry] using
      (carry_bounded f L hf.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1)))
  have hFBackColumn :
      backOutput f L i + 10*backCarry f L i =
        9+backCarry f L (i+1) := by
    simpa only [hFi] using
      (back_column_equation f L i hf.2.2.2.1 hIL)
  have hFBackJoin : backCarry f L (i+1)=backCarry f L i :=
    (scalar_reflected_nine (backOutput f L i)
      (backCarry f L i) (backCarry f L (i+1))
      hFBackOutput hFBackNextBound hFBackColumn).symm
  have hFLowNext : carry f (i+1)=0 :=
    scalar_low_below_ten (output f i) (carry f (i+1)) 9
      (by decide)
      (by simpa only [hFi, hFLow, Nat.add_zero] using
        (column_equation f i))

  rcases hRay.2.1.mp hDOne with hOne | hNine
  · rcases hOneCase hOne with
      ⟨hAi, hEi, hANext, hENext, _hDNext, hFBack, _hABack, hABackNext⟩
    have hALowNext : carry a (i+1)=0 :=
      scalar_low_below_ten (output a i) (carry a (i+1)) 9
        (by decide)
        (by simpa only [hAi, hALow, Nat.add_zero] using
          (column_equation a i))
    have hELowNext : carry e (i+1)=1 :=
      scalar_low_at_ten (output e i) (carry e (i+1))
        (output_bounded e i)
        (by simpa only [hEi, hELow, Nat.add_zero] using
          (column_equation e i))
    have hFLowAfter : carry f (i+2)=0 :=
      scalar_low_below_ten (output f (i+1)) (carry f (i+2)) 1
        (by decide)
        (by simpa only [hOne, hFLowNext, Nat.add_zero, Nat.add_assoc] using
          (column_equation f (i+1)))
    have hALowAfter : carry a (i+2)=1 :=
      scalar_low_at_ten (output a (i+1)) (carry a (i+2))
        (output_bounded a (i+1))
        (by simpa only [hANext, hALowNext, Nat.add_zero, Nat.add_assoc] using
          (column_equation a (i+1)))
    have hELowAfter : carry e (i+2)=0 :=
      scalar_low_below_ten (output e (i+1)) (carry e (i+2)) 1
        (by decide)
        (by simpa only [hENext, hELowNext, Nat.zero_add, Nat.add_assoc] using
          (column_equation e (i+1)))
    exact ⟨Or.inl ⟨hOne, hANext, hENext, hFBackJoin.trans hFBack, hABackNext⟩,
      ⟨hFLowAfter, hALowAfter, hELowAfter⟩⟩
  · rcases hNineCase hNine with
      ⟨hAi, hEi, hANext, hENext, _hDNext, hFBack, _hABack, hABackNext⟩
    have hALowNext : carry a (i+1)=1 :=
      scalar_low_at_ten (output a i) (carry a (i+1))
        (output_bounded a i)
        (by simpa only [hAi, hALow, Nat.add_zero] using
          (column_equation a i))
    have hELowNext : carry e (i+1)=0 :=
      scalar_low_below_ten (output e i) (carry e (i+1)) 1
        (by decide)
        (by simpa only [hEi, hELow, Nat.add_zero] using
          (column_equation e i))
    have hFLowAfter : carry f (i+2)=0 :=
      scalar_low_below_ten (output f (i+1)) (carry f (i+2)) 9
        (by decide)
        (by simpa only [hNine, hFLowNext, Nat.add_zero, Nat.add_assoc] using
          (column_equation f (i+1)))
    have hALowAfter : carry a (i+2)=1 :=
      scalar_low_at_ten (output a (i+1)) (carry a (i+2))
        (output_bounded a (i+1))
        (by simpa only [hANext, hALowNext, Nat.add_assoc] using
          (column_equation a (i+1)))
    have hELowAfter : carry e (i+2)=0 :=
      scalar_low_below_ten (output e (i+1)) (carry e (i+2)) 0
        (by decide)
        (by simpa only [hENext, hELowNext, Nat.add_zero, Nat.add_assoc] using
          (column_equation e (i+1)))
    exact ⟨Or.inr ⟨hNine, hANext, hENext, hFBackJoin.trans hFBack, hABackNext⟩,
      ⟨hFLowAfter, hALowAfter, hELowAfter⟩⟩

#print axioms three_growing_nine_one_following_corridor_seed

end P196.Direct196Nongrowth.ThreeGrowingNineOneFollowingCorridorSeed
