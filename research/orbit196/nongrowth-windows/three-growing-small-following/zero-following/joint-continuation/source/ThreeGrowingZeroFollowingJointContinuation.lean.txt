import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingSuccessorInverse
import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingFSuccessor
import P196.Direct196Nongrowth.HighSeventeenZeroNextNineAllowedRows
import P196.Direct196Nongrowth.HighSeventeenZeroNextNineContinuation

/-!
SOURCE_ONLY_UNCOMPILED.
A SAME-history joint consequence of the original47 predecessor/future hypotheses
and nine explicit S/V/next-residue inputs. Every function, width, map and guard
is shared across the imported results. Both future room inequalities are derived.
The F-nine branch has strict successor room; the F-eighteen boundary is retained.
This is conditional local structure, not an actual-orbit occurrence or exclusion.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation

private theorem scalar_joint_indices (L i : Nat) (hRoom : i+1<L) :
    0<i+1 ∧ (i+1)+1<L+3 ∧ (i+1)+2<L+3 := by
  omega

private theorem small_eight_excluded (x : Nat)
    (hEight : x=8) (hNotThree : x%5≠3) : False := by
  omega

private theorem small_two_three_excluded (x : Nat)
    (hCases : x=2 ∨ x=3) (hNotTwo : x%5≠2) (hNotThree : x%5≠3) :
    False := by
  omega

private theorem small_ten_eleven_conflict (x : Nat)
    (hTen : x=10) (hEleven : x=11) : False := by
  omega

private theorem small_nine_eighteen_conflict (x : Nat)
    (hNine : x=9) (hEighteen : x=18) : False := by
  omega

private theorem small_A9_f_range (x z : Nat)
    (hMap : x=z+9) (hRange : x=9 ∨ (12≤x ∧ x≤14)) :
    z=0 ∨ (3≤z ∧ z≤5) := by
  omega

private theorem small_B_f_range (x z : Nat)
    (hMap : x=z+9) (hRange : x=9 ∨ (14≤x ∧ x≤17)) :
    z=0 ∨ (5≤z ∧ z≤8) := by
  omega

theorem three_growing_zero_following_joint_continuation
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
    (hNextResidue : s (i+2)%5≠2 ∧ s (i+2)%5≠3) :
    d (i+2)=9 ∧ carry v (i+1)=1 ∧
    (2*(carry s (i+1)+backCarry s (L+4) (i+2))+
      (carry v (i+1)+backCarry v (L+4) (i+2))≤5) ∧
    a (i+3)=d (i+3) ∧
    ((f (i+2)=9 ∧ backCarry f L (i+2)=0 ∧ carry f (i+3)=0 ∧
      i+3<L ∧ a (i+3)=f (i+3)+9) ∨
     (f (i+2)=18 ∧ backCarry f L (i+2)=1 ∧ carry f (i+3)=1)) ∧
    ((r (i+1)=4 ∧ q (i+1)=10 ∧ s (i+1)=9 ∧ r (i+2)=18 ∧
      q (i+2)=17 ∧ s (i+2)=9 ∧ (v (i+1)=0 ∨ v (i+1)=9) ∧
      backCarry u (L+3) (i+3)=0 ∧ backCarry r (L+3) (i+3)=1 ∧
      (d (i+3)=9 ∨ (12≤d (i+3) ∧ d (i+3)≤14)) ∧
      (f (i+2)=9 → f (i+3)=0 ∨ (3≤f (i+3) ∧ f (i+3)≤5))) ∨
     (r (i+1)=5 ∧ q (i+1)=11 ∧ s (i+1)=10 ∧ r (i+2)=9 ∧
      q (i+2)=18 ∧ s (i+2)=11 ∧ v (i+1)=2 ∧
      backCarry u (L+3) (i+3)=1 ∧ backCarry r (L+3) (i+3)=0 ∧
      (d (i+3)=9 ∨ (14≤d (i+3) ∧ d (i+3)≤17)) ∧
      (f (i+2)=9 → f (i+3)=0 ∨ (5≤f (i+3) ∧ f (i+3)≤8)))) := by
  have hDZero : d (i+1)=0 :=
    (P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingNextProfiles.three_growing_zero_following_next_profiles
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero).1
  have hRefined :=
    P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingFutureRefinement.three_growing_zero_following_next_nine_with_future
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
      u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      hQPrev hFutureLow hFutureBack hResidue
  have hDNine : d (i+2)=9 := hRefined.1
  have hInverse :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingSuccessorInverse.three_growing_zero_following_successor_inverse_ports
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
      u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      hQPrev hFutureLow hFutureBack hResidue
  have hAD : a (i+3)=d (i+3) := hInverse.1
  have hLower : 9≤d (i+3) := hInverse.2.1
  have hBridge :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingFSuccessor.three_growing_zero_following_nine_successor_f_bridge
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
      u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      hQPrev hFutureLow hFutureBack hResidue
  rcases scalar_joint_indices L i hRoom with ⟨hPositive,hNextRoom,hSecondRoom⟩
  have hPrev : q ((i+1)-1)=17 ∧ s ((i+1)-1)=16 :=
    ⟨hQPrev,hSPrev⟩
  have hLow : carry d (i+1)=1 ∧ carry u (i+1)=0 ∧
      carry r (i+1)=1 ∧ carry q (i+1)=1 ∧ carry s (i+1)=1 ∧
      carry s ((i+1)-1)=1 ∧ carry v ((i+1)-1)=1 :=
    ⟨hFutureLow.1,hFutureLow.2.1,hFutureLow.2.2.1,hFutureLow.2.2.2,
      hExtraLow.1,hExtraLow.2.1,hExtraLow.2.2⟩
  rcases P196.Direct196Nongrowth.HighSeventeenZeroNextNineAllowedRows.high_seventeen_zero_next_nine_allowed_rows
      d u r q s v (L+3) (i+1) hd hu hr hq hs hv hPositive hNextRoom
      hDNG hUNG hRNG hQG hSNG hDU hUR hRQ hQS hSV hPrev hDZero
      hLow hFutureBack hGuardPrev hResidue hDNine hNextResidue with
    ⟨hVLow,hGuard,hAllowed⟩
  rcases P196.Direct196Nongrowth.HighSeventeenZeroNextNineContinuation.high_seventeen_zero_next_nine_continuation_ranges
      d u r q s v (L+3) (i+1) hd hu hr hq hs hv hPositive hNextRoom
      hDNG hUNG hRNG hQG hSNG hDU hUR hRQ hQS hSV hPrev hDZero
      hLow hFutureBack hGuardPrev hResidue hDNine hSecondRoom hLower with
    ⟨_hCurrentGuard,hContinuation⟩
  have hFRelation : f (i+2)=9 → d (i+3)=f (i+3)+9 := by
    intro hNine
    rcases hBridge with hNineBranch | hEighteenBranch
    · exact hAD.symm.trans hNineBranch.2.2.2.2
    · exact False.elim
        (small_nine_eighteen_conflict (f (i+2)) hNine hEighteenBranch.1)
  refine ⟨hDNine,hVLow,hGuard,hAD,hBridge,?_⟩
  rcases hContinuation with hA8 | hA9 | hB | hC
  · rcases hA8 with ⟨_hR,_hQ,_hS,_hRN,_hQN,hSN,_hUB,_hRB,_hMin,_hMax⟩
    exact False.elim (small_eight_excluded (s (i+2)) hSN hNextResidue.2)
  · rcases hA9 with ⟨hR,hQ,hS,hRN,hQN,hSN,hUB,hRB,hRange⟩
    have hV : v (i+1)=0 ∨ v (i+1)=9 := by
      rcases hAllowed with hA | hOther
      · exact hA.2.2.2.2.2.2
      · exact False.elim
          (small_ten_eleven_conflict (q (i+1)) hQ hOther.2.1)
    have hFRange : f (i+2)=9 → f (i+3)=0 ∨ (3≤f (i+3) ∧ f (i+3)≤5) := by
      intro hNine
      exact small_A9_f_range (d (i+3)) (f (i+3)) (hFRelation hNine) hRange
    exact Or.inl ⟨hR,hQ,hS,hRN,hQN,hSN,hV,hUB,hRB,hRange,hFRange⟩
  · rcases hB with ⟨hR,hQ,hS,hRN,hQN,hSN,hUB,hRB,hRange⟩
    have hV : v (i+1)=2 := by
      rcases hAllowed with hOther | hBAllowed
      · exact False.elim
          (small_ten_eleven_conflict (q (i+1)) hOther.2.1 hQ)
      · exact hBAllowed.2.2.2.2.2.2
    have hFRange : f (i+2)=9 → f (i+3)=0 ∨ (5≤f (i+3) ∧ f (i+3)≤8) := by
      intro hNine
      exact small_B_f_range (d (i+3)) (f (i+3)) (hFRelation hNine) hRange
    exact Or.inr ⟨hR,hQ,hS,hRN,hQN,hSN,hV,hUB,hRB,hRange,hFRange⟩
  · rcases hC with ⟨_hR,_hQ,_hS,_hRN,_hQN,hSN,_hUB,_hRB,_hRange⟩
    exact False.elim
      (small_two_three_excluded (s (i+2)) hSN hNextResidue.1 hNextResidue.2)

#print axioms three_growing_zero_following_joint_continuation

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation
