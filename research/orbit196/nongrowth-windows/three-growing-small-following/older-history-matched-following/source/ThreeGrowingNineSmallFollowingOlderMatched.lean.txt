import P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing
import P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing
import P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRoom
import P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRay

/- Source-only conditional SAME-history composition.
   The original twenty-six binders are retained literally.
   The appended older-history bundle is an explicit realization premise.
   Existing-consumer ownership lookup is pending; no novelty or native claim. -/

namespace P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingOlderMatched

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem three_growing_nine_small_following_older_matched_forces_one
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
    (m k j c b : Nat → Nat) (N : Nat)
    (hOlder :
      N+1=L ∧
      Admissible N m ∧ Admissible L k ∧ Admissible L j ∧
      Admissible L c ∧ Admissible L b ∧
      carry m N=1 ∧ carry k L=0 ∧ carry j L=0 ∧
      carry c L=0 ∧ carry b L=0 ∧
      (∀ r, r<N → nextColumns m N r=k r) ∧
      (∀ r, r<L → nextColumns k L r=j r) ∧
      (∀ r, r<L → nextColumns j L r=c r) ∧
      (∀ r, r<L → nextColumns c L r=b r) ∧
      (∀ r, r<L → nextColumns b L r=f r) ∧
      (m ((i-1)-1)=6 ∨ m ((i-1)-1)=15) ∧
      (carry k (i-1)=0 ∧ carry j (i-1)=1 ∧
        carry c (i-1)=0 ∧ carry b (i-1)=1) ∧
      (backCarry k L (i-1)=1 ∧ backCarry j L (i-1)=0 ∧
        backCarry c L (i-1)=1 ∧ backCarry b L (i-1)=1)) :
    (f (i+1)=1 ∨ f (i+1)=9) ∧ d (i+1)=1 := by
  rcases hOlder with
    ⟨hWidth, hm, hk, hj, hc, hb, hMG, hKNG, hJNG, hCNG, hBNG,
      hMK, hKJ, hJC, hCB, hBF, hMPrev, hLow, hBack⟩
  subst L
  have hCurrent :=
    P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing.three_growing_nine_small_following
      f a e d (N+1) i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall
  have hRoomResult :=
    P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRoom.three_growing_nine_small_following_low_carries_and_room
      f a e d (N+1) i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall
  have hPredNeZero : i-1≠0 := by
    intro hPredZero
    have hFZero : f 0=0 := by
      simpa only [hPredZero] using hFPrev
    exact (Nat.ne_of_gt hf.2.1) hFZero
  have hPredPos : 0<i-1 := Nat.pos_of_ne_zero hPredNeZero
  have hPredPlusOne : (i-1)+1=i :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt hi)
  have hPredPlusTwo : (i-1)+2=i+1 := by
    calc
      (i-1)+2 = ((i-1)+1)+1 := (Nat.add_assoc (i-1) 1 1).symm
      _ = i+1 := congrArg (fun n : Nat => n+1) hPredPlusOne
  have hStrict : i+2<N+1 := hRoomResult.2.2
  have hShiftedRoom : i+1<N := Nat.lt_of_succ_lt_succ hStrict
  have hOlderRoom : (i-1)+2<N := by
    simpa only [hPredPlusTwo] using hShiftedRoom
  have hOlderNext : f ((i-1)+1)=9 ∨ f ((i-1)+1)=18 := by
    left
    simpa only [hPredPlusOne] using hFi
  have hOlderThird :
      f ((i-1)+2)=0 ∨ f ((i-1)+2)=1 ∨ f ((i-1)+2)=9 := by
    simpa only [hPredPlusTwo] using hCurrent.1
  have hOlderResult :=
    P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing.high_seventeen_double_zero_matched_third_column
      m k j c b f N (i-1) hm hk hj hc hb hPredPos hOlderRoom
      hMG hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF
      hMPrev hLow hBack hFPrev hOlderNext hOlderThird
  have hFNext : f (i+1)=1 ∨ f (i+1)=9 := by
    simpa only [hPredPlusTwo] using hOlderResult.2.1
  have hRay :=
    P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRay.three_growing_nine_small_following_zero_iff
      f a e d (N+1) i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall
  exact ⟨hFNext, hRay.2.1.mpr hFNext⟩

#print axioms three_growing_nine_small_following_older_matched_forces_one

end P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingOlderMatched
