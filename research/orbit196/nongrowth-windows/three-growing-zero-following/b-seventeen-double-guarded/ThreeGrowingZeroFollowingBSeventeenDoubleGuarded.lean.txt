import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenGuardedContinuation

/-!
SOURCE_ONLY_UNCOMPILED.
The full60 theorem remains literal and its complete conclusion is retained.
This separate corollary adds only the SAME DoubleLowGuard at H=i+4.
Parent full59 exports its exact guardH iff; full60 supplies backS_I=1.
Together they force backV_I=0 and select the complete S_I14/V_I9 row.
No new actual caller premise, actual occurrence, native result, or future
guard beyond the two explicitly named raw guards is claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenDoubleGuarded

private theorem small_guard_after_back_one (b : Nat)
    (h : 2*1+b≤2) : b=0 := by
  omega

theorem three_growing_zero_following_b_seventeen_double_guarded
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
    (hResidue : s (i+1)%5≠2 ∧ s (i+1)%5≠3)
    (v : Nat → Nat)
    (hs : Admissible (L+4) s) (hv : Admissible (L+4) v)
    (hSNG : carry s (L+4)=0)
    (hSV : ∀ j, j<L+4 → nextColumns s (L+4) j=v j)
    (hSPrev : s i=16)
    (hExtraLow : carry s (i+1)=1 ∧ carry s i=1 ∧ carry v i=1)
    (hGuardPrev : 2*(carry s i+backCarry s (L+4) (i+1))+
      (carry v i+backCarry v (L+4) (i+1))≤5)
    (hNextResidue : s (i+2)%5≠2 ∧ s (i+2)%5≠3)
    (hQEleven : q (i+1)=11)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hDSeventeen : d (i+3)=17)
    (hGuardI : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
      (carry s (i+5)+backCarry s (L+4) (i+6))
      (carry v (i+5)+backCarry v (L+4) (i+6)))
    (hGuardH : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5))) :
    (
    i+5<L ∧ v (i+4)=14 ∧
    (a (i+5)=6 ∧ e (i+5)=9 ∧ d (i+5)=1 ∧ u (i+5)=3) ∧
    ((f (i+4)=4 ∧ carry f (i+5)=0 ∧ backCarry f L (i+4)=0) ∨
     (f (i+4)=13 ∧ carry f (i+5)=1 ∧ backCarry f L (i+4)=1)) ∧
    ((f (i+5)=2 ∧ carry f (i+6)=0 ∧ backCarry f L (i+5)=0 ∧ i+6<L) ∨
     (f (i+5)=11 ∧ carry f (i+6)=1 ∧ backCarry f L (i+5)=1)) ∧
    ((r (i+5)=7 ∧ q (i+5)=14 ∧ s (i+5)=14 ∧
      backCarry u (L+3) (i+6)=0 ∧ backCarry r (L+3) (i+6)=0) ∨
     (r (i+5)=7 ∧ q (i+5)=15 ∧ s (i+5)=15 ∧
      backCarry u (L+3) (i+6)=0 ∧ backCarry r (L+3) (i+6)=1) ∨
     (r (i+5)=8 ∧ q (i+5)=16 ∧ s (i+5)=16 ∧
      backCarry u (L+3) (i+6)=1 ∧ backCarry r (L+3) (i+6)=0)) ∧
    (carry a (i+5)=1 ∧ carry e (i+5)=1 ∧
      carry d (i+5)=1 ∧ carry u (i+5)=1 ∧ carry r (i+5)=0 ∧
      carry q (i+5)=1 ∧ carry s (i+5)=1 ∧ carry v (i+5)=1) ∧
    (backCarry a (L+1) (i+5)=0 ∧ backCarry e (L+2) (i+5)=0 ∧
      backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=0 ∧
      backCarry r (L+3) (i+5)=0 ∧ backCarry q (L+3) (i+5)=1 ∧
      backCarry s (L+4) (i+5)=1) ∧
    (carry a (i+6)=0 ∧ carry e (i+6)=1 ∧
      carry d (i+6)=0 ∧ carry u (i+6)=0 ∧ carry r (i+6)=0 ∧
      carry q (i+6)=1 ∧ carry s (i+6)=1 ∧ carry v (i+6)=1 ∧
      backCarry e (L+2) (i+6)=0 ∧ backCarry d (L+3) (i+6)=0) ∧
    ((s (i+5)=14 ∧
      ((backCarry s (L+4) (i+6)=0 ∧ v (i+5)=9 ∧
        backCarry v (L+4) (i+5)=backCarry v (L+4) (i+6)) ∨
       (backCarry s (L+4) (i+6)=1 ∧ v (i+5)=10 ∧
        backCarry v (L+4) (i+5)=1))) ∨
     (s (i+5)=15 ∧ v (i+5)=11+backCarry s (L+4) (i+6) ∧
        backCarry v (L+4) (i+5)=1) ∨
     (s (i+5)=16 ∧ v (i+5)=13+backCarry s (L+4) (i+6) ∧
        backCarry v (L+4) (i+5)=1 ∧
        2*backCarry s (L+4) (i+6)+backCarry v (L+4) (i+6)≤2))
    ) ∧
    r (i+5)=7 ∧ q (i+5)=14 ∧ s (i+5)=14 ∧ v (i+5)=9 ∧
    backCarry u (L+3) (i+6)=0 ∧ backCarry r (L+3) (i+6)=0 ∧
    backCarry s (L+4) (i+6)=0 ∧
    backCarry v (L+4) (i+5)=0 ∧ backCarry v (L+4) (i+6)=0 := by
  have h60 :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenGuardedContinuation.three_growing_zero_following_b_seventeen_guarded_continuation
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSeventeen hGuardI
  have hKeep := h60
  have h59 :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenNext.three_growing_zero_following_b_seventeen_next
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSeventeen
  rcases h59 with ⟨_hHRoom,_hTrow,_hFHistory,_hFHrow,_hHrow,
    _hLowH,_hBackH,_hParentLowI,hGuardHiff⟩
  rcases h60 with ⟨_hIRoom,_hVH,_hADrow,_hFHistoryI,_hFI,hRows,
    _hLowI,hBackI,_hNextBits,hSV⟩
  rcases hBackI with ⟨_hBAI,_hBEI,_hBDI,_hBUI,_hBRI,_hBQI,hBSI⟩
  have hBVI : backCarry v (L+4) (i+5)=0 :=
    small_guard_after_back_one (backCarry v (L+4) (i+5))
      (by simpa only [hBSI] using (hGuardHiff.mp hGuardH))
  have hChosenSV :
      s (i+5)=14 ∧ backCarry s (L+4) (i+6)=0 ∧ v (i+5)=9 ∧
      backCarry v (L+4) (i+6)=0 := by
    rcases hSV with hFourteen | hFifteen | hSixteen
    · rcases hFourteen.2 with hZero | hOne
      · exact ⟨hFourteen.1,hZero.1,hZero.2.1,
          hZero.2.2.symm.trans hBVI⟩
      · exact False.elim (Nat.zero_ne_one (hBVI.symm.trans hOne.2.2))
    · exact False.elim (Nat.zero_ne_one (hBVI.symm.trans hFifteen.2.2))
    · exact False.elim (Nat.zero_ne_one (hBVI.symm.trans hSixteen.2.2.1))
  rcases hChosenSV with ⟨hSI,hBSJ,hVI,hBVJ⟩
  have hChosenRow :
      r (i+5)=7 ∧ q (i+5)=14 ∧
      backCarry u (L+3) (i+6)=0 ∧ backCarry r (L+3) (i+6)=0 := by
    rcases hRows with hFourteen | hFifteen | hSixteen
    · exact ⟨hFourteen.1,hFourteen.2.1,hFourteen.2.2.2.1,
        hFourteen.2.2.2.2⟩
    · exact False.elim ((by decide : (14 : Nat)≠15)
        (hSI.symm.trans hFifteen.2.2.1))
    · exact False.elim ((by decide : (14 : Nat)≠16)
        (hSI.symm.trans hSixteen.2.2.1))
  rcases hChosenRow with ⟨hRI,hQI,hBUJ,hBRJ⟩
  exact ⟨hKeep,hRI,hQI,hSI,hVI,hBUJ,hBRJ,hBSJ,hBVI,hBVJ⟩

#print axioms three_growing_zero_following_b_seventeen_double_guarded

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenDoubleGuarded
