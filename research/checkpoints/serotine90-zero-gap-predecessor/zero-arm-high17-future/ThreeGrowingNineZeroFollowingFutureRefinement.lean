import P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingNextProfiles
import P196.Direct196Nongrowth.HighSeventeenZeroFutureExclusion

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME predecessor zero arm and its SAME following non-growth/growth rows
exclude the third-output10 profile. Two exact source9/18 profiles remain.
No next-residue condition, extra room, original196 realization, or global
zero-arm impossibility is added or claimed.
-/
namespace P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingFutureRefinement

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_future_indices (L i : Nat) (hRoom : i+1<L) :
    0<i+1 ∧ (i+1)+1<L+3 ∧ (i+1)-1=i ∧ (i+1)+1=i+2 := by
  omega

theorem three_growing_zero_following_next_nine_with_future
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e) (hi : 0<i) (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : ∀ r, r<L → nextColumns f L r=a r)
    (hAE : ∀ r, r<L+1 → nextColumns a (L+1) r=e r)
    (hED : ∀ r, r<L+2 → nextColumns e (L+2) r=d r)
    (hFPrev : f (i-1)=0) (hAPrev : a (i-1)=0) (hEPrev : e (i-1)=8)
    (hFLow : carry f i=0) (hALow : carry a i=0) (hELow : carry e i=0)
    (hFi : f i=9) (hDi : d i=9) (hSmall : d (i+1)≤1)
    (hZero : f (i+1)=0)
    (u r q s : Nat → Nat)
    (hd : Admissible (L+3) d) (hu : Admissible (L+3) u)
    (hr : Admissible (L+3) r) (hq : Admissible (L+3) q)
    (hDNG : carry d (L+3)=0) (hUNG : carry u (L+3)=0)
    (hRNG : carry r (L+3)=0) (hQG : carry q (L+3)=1)
    (hDU : ∀ j, j<L+3 → nextColumns d (L+3) j=u j)
    (hUR : ∀ j, j<L+3 → nextColumns u (L+3) j=r j)
    (hRQ : ∀ j, j<L+3 → nextColumns r (L+3) j=q j)
    (hQS : ∀ j, j<L+3 → nextColumns q (L+3) j=s j)
    (hQPrev : q i=17)
    (hFutureLow : carry d (i+1)=1 ∧ carry u (i+1)=0 ∧
      carry r (i+1)=1 ∧ carry q (i+1)=1)
    (hFutureBack : backCarry u (L+3) (i+1)=0 ∧
      backCarry r (L+3) (i+1)=0)
    (hResidue : s (i+1)%5≠2 ∧ s (i+1)%5≠3) :
    d (i+2)=9 ∧ a (i+2)=9 ∧ e (i+2)=9 ∧
    ((f (i+2)=9 ∧ backCarry f L (i+2)=0 ∧ carry f (i+3)=0) ∨
      (f (i+2)=18 ∧ backCarry f L (i+2)=1 ∧ carry f (i+3)=1)) ∧
    carry a (i+3)=0 ∧ carry e (i+3)=1 := by
  have hProfiles :=
    P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingNextProfiles.three_growing_zero_following_next_profiles
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
  rcases hProfiles with
    ⟨hDZero,_hDThird,_hFLowThird,_hALowThird,_hELowThird,
      _hFBackNext,_hABackThird,_hEBackThird,hCases⟩
  rcases scalar_future_indices L i hRoom with ⟨hPos,hFutureRoom,hPred,hSucc⟩
  have hNoTenShifted :=
    P196.Direct196Nongrowth.HighSeventeenZeroFutureExclusion.high_seventeen_zero_next_not_ten
      d u r q s (L+3) (i+1) hd hu hr hq hPos hFutureRoom
      hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      (by simpa only [hPred] using hQPrev) hDZero hFutureLow hFutureBack hResidue
  have hNoTen : d (i+2)≠10 := by
    simpa only [hSucc] using hNoTenShifted
  rcases hCases with hFirst | hSecond | hThird
  · rcases hFirst with ⟨hF,hA,hE,hD,hB,hCf,hCa,hCe⟩
    exact ⟨hD,hA,hE,Or.inl ⟨hF,hB,hCf⟩,hCa,hCe⟩
  · rcases hSecond with ⟨hF,hA,hE,hD,hB,hCf,hCa,hCe⟩
    exact ⟨hD,hA,hE,Or.inr ⟨hF,hB,hCf⟩,hCa,hCe⟩
  · exact False.elim (hNoTen hThird.2.2.2.1)

#print axioms three_growing_zero_following_next_nine_with_future

end P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingFutureRefinement
