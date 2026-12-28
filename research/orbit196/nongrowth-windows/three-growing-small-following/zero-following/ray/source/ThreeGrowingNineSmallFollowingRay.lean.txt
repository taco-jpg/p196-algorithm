import P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing
import P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay

/-!
SOURCE_ONLY_UNCOMPILED.

Reuse the accepted full26 three-growing restriction and accepted generic
finite matched-nine-ray impossibility. In the old zero arm, a(i+1)=e(i+1)=9,
carry a(i+1)=0 and backCarry a(i+1)=1. A value d(i+1)=1 supplies the
remaining reflected e carry and contradicts the ray theorem for a -> e.
All26 original hypotheses remain literal; no actual196 premise is added.
-/
namespace P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRay

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem low_carry_from_nine (o u : Nat)
    (h : o + 10*u = 9) : u = 0 := by
  omega

private theorem small_value_not_one_is_zero (n : Nat)
    (hSmall : n ≤ 1) (hNotOne : n ≠ 1) : n = 0 := by
  omega

theorem three_growing_nine_small_following_zero_iff
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e) (hi : 0<i) (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : ∀ r, r<L → nextColumns f L r=a r)
    (hAE : ∀ r, r<L+1 → nextColumns a (L+1) r=e r)
    (hED : ∀ r, r<L+2 → nextColumns e (L+2) r=d r)
    (hFPrev : f (i-1)=0) (hAPrev : a (i-1)=0) (hEPrev : e (i-1)=8)
    (hFLow : carry f i=0) (hALow : carry a i=0) (hELow : carry e i=0)
    (hFi : f i=9) (hDi : d i=9) (hSmall : d (i+1)≤1) :
    (f (i+1)=0 ↔ d (i+1)=0) ∧
    (d (i+1)=1 ↔ (f (i+1)=1 ∨ f (i+1)=9)) ∧
    (f (i+1)=0 → backCarry e (L+2) (i+1)=0) := by
  rcases P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing.three_growing_nine_small_following
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall with
    ⟨hCases, hZeroCase, hOneCase, hNineCase⟩
  have hOneValue : f (i+1)=1 → d (i+1)=1 := by
    intro hOne
    exact (hOneCase hOne).2.2.2.2.1
  have hNineValue : f (i+1)=9 → d (i+1)=1 := by
    intro hNine
    exact (hNineCase hNine).2.2.2.2.1
  have hZeroValue : f (i+1)=0 → d (i+1)=0 := by
    intro hZero
    rcases hZeroCase hZero with
      ⟨hAi, _hEi, hANext, hENext, hDBack, _hFBack, _hABack, hABackNext⟩
    have hAColumn := column_equation a i
    rw [hAi, hALow, Nat.add_zero] at hAColumn
    have hALowNext : carry a (i+1)=0 :=
      low_carry_from_nine (output a i) (carry a (i+1)) hAColumn
    have hNoOne : d (i+1) ≠ 1 := by
      intro hOne
      have hEBackOne : backCarry e (L+2) (i+1)=1 :=
        hDBack.symm.trans hOne
      have hEWidth : Admissible ((L+1)+1) e := by
        simpa only [Nat.add_assoc] using he
      have hEBackWidth : backCarry e ((L+1)+1) (i+1)=1 := by
        simpa only [Nat.add_assoc] using hEBackOne
      have hIndex : i+1<L+1 :=
        Nat.lt_trans hRoom (Nat.lt_succ_self L)
      exact P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible
        a e (L+1) (i+1) ha hEWidth hAG hAE hIndex
        hANext hENext hALowNext hABackNext hEBackWidth
    exact small_value_not_one_is_zero (d (i+1)) hSmall hNoOne
  refine ⟨⟨hZeroValue, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro hDZero
    rcases hCases with hZero | hOne | hNine
    · exact hZero
    · exact False.elim (Nat.zero_ne_one (hDZero.symm.trans (hOneValue hOne)))
    · exact False.elim (Nat.zero_ne_one (hDZero.symm.trans (hNineValue hNine)))
  · intro hDOne
    rcases hCases with hZero | hOne | hNine
    · exact False.elim (Nat.zero_ne_one ((hZeroValue hZero).symm.trans hDOne))
    · exact Or.inl hOne
    · exact Or.inr hNine
  · intro hNext
    rcases hNext with hOne | hNine
    · exact hOneValue hOne
    · exact hNineValue hNine
  · intro hZero
    exact (hZeroCase hZero).2.2.2.2.1.symm.trans (hZeroValue hZero)

#print axioms three_growing_nine_small_following_zero_iff

end P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRay
