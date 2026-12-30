import P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingNextProfiles
import P196.Direct196Nongrowth.ThreeGrowingNineOneFollowingCorridorSeed

/-!
SOURCE_ONLY_UNCOMPILED.
Retain the original full26 small-following hypotheses. A third output at most8
excludes the zero arm's exact9/10 classification. The original26 assumptions
already supply the required strict third-column room through the new supplier.
The zero-ray equivalence forces second output1; the SAME one-output seed
then supplies both correlated shifted corridor inputs.
Pending parents remain explicit. No full165 import or global196 claim.
-/
namespace P196.Direct196Nongrowth.ThreeGrowingNineSmallThirdCorridorEntry

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_small_excludes_nine_ten (n : Nat)
    (hSmall : n≤8) (hCases : n=9 ∨ n=10) : False := by
  omega

private theorem scalar_small_nonzero_is_one (n : Nat)
    (hSmall : n≤1) (hNonzero : n≠0) : n=1 := by
  omega

theorem three_growing_small_third_corridor_entry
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
    (hThirdSmall : d (i+2)≤8) :
    d (i+1)=1 ∧
    ((f (i+1)=1 ∧ a (i+1)=10 ∧ e (i+1)=0 ∧
        backCarry f L (i+1)=0 ∧ backCarry a (L+1) (i+1)=1) ∨
      (f (i+1)=9 ∧ a (i+1)=9 ∧ e (i+1)=0 ∧
        backCarry f L (i+1)=1 ∧ backCarry a (L+1) (i+1)=0)) ∧
    (carry f (i+2)=0 ∧ carry a (i+2)=1 ∧ carry e (i+2)=0) := by
  have hNoZero : f (i+1)≠0 := by
    intro hZero
    have hProfiles :=
      P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingNextProfiles.three_growing_zero_following_next_profiles
        f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
        hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall
        hZero
    exact scalar_small_excludes_nine_ten (d (i+2)) hThirdSmall hProfiles.2.1
  have hRay :=
    P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRay.three_growing_nine_small_following_zero_iff
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall
  have hDNonzero : d (i+1)≠0 := by
    intro hDZero
    exact hNoZero (hRay.1.mpr hDZero)
  have hDOne : d (i+1)=1 :=
    scalar_small_nonzero_is_one (d (i+1)) hSmall hDNonzero
  have hSeed :=
    P196.Direct196Nongrowth.ThreeGrowingNineOneFollowingCorridorSeed.three_growing_nine_one_following_corridor_seed
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hDOne
  exact ⟨hDOne, hSeed⟩

#print axioms three_growing_small_third_corridor_entry

end P196.Direct196Nongrowth.ThreeGrowingNineSmallThirdCorridorEntry
