import P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing

/-!
SOURCE_ONLY_UNCOMPILED.
The accepted full26 following-column cases give f(i+1)<=9 on the SAME row.
Two ordinary column equations force the low carries at i+1 and i+2 to zero.
Original i+1<L gives i+2<=L; equality would contradict the SAME end carry1.
Thus i+2<L is a consequence of the original26 hypotheses, not an extra input.
This source imports only the accepted full26 module and rebuilds no dependency.
-/
namespace P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRoom

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_low_zero (o c n : Nat)
    (hBound : n≤9) (hColumn : o+10*c=n) : c=0 := by
  omega

private theorem scalar_strict_room (L i : Nat)
    (hRoom : i+1<L) (hNe : i+2≠L) : i+2<L := by
  omega

theorem three_growing_nine_small_following_low_carries_and_room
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
    carry f (i+1)=0 ∧ carry f (i+2)=0 ∧ i+2<L := by
  have hCases :=
    (P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing.three_growing_nine_small_following
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall).1
  have hNextBound : f (i+1)≤9 := by
    rcases hCases with hZero | hOne | hNine
    · simpa only [hZero] using (Nat.zero_le 9)
    · simpa only [hOne] using (by decide : (1 : Nat)≤9)
    · simpa only [hNine] using (Nat.le_refl 9)
  have hFirst : carry f (i+1)=0 :=
    scalar_low_zero (output f i) (carry f (i+1)) 9
      (by decide)
      (by simpa only [hFi,hFLow,Nat.add_zero] using (column_equation f i))
  have hSecond : carry f (i+2)=0 :=
    scalar_low_zero (output f (i+1)) (carry f (i+2)) (f (i+1))
      hNextBound
      (by simpa only [hFirst,Nat.add_zero,Nat.add_assoc] using
        (column_equation f (i+1)))
  have hNe : i+2≠L := by
    intro hEq
    have hEndZero : carry f L=0 := by
      simpa only [hEq] using hSecond
    exact Nat.one_ne_zero (hFG.symm.trans hEndZero)
  exact ⟨hFirst,hSecond,scalar_strict_room L i hRoom hNe⟩

#print axioms three_growing_nine_small_following_low_carries_and_room

end P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRoom
