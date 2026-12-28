import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation

/-!
SOURCE_ONLY_UNCOMPILED.
The literal SAME-history full56 context plus V at the selected current index0.
The joint theorem excludes B for this branch. Two successive S-nine columns
then force exact next S/V ports and the current guard value5.
No following guard, further residue or physical occurrence is assumed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9ZeroVPorts

private def ScalarColumn (x l u r s : Nat) : Prop :=
  x ≤ 18 ∧ l ≤ 1 ∧ u ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 ∧
  10 * u ≤ x + l ∧ x + l ≤ 10 * u + 9 ∧
  10 * r ≤ x + s ∧ x + s ≤ 10 * r + 9

private theorem scalar_column_of_equations (x l u r s o p : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hu : u ≤ 1)
    (hr : r ≤ 1) (hs : s ≤ 1) (ho : o ≤ 9) (hp : p ≤ 9)
    (hLow : o + 10 * u = x + l) (hBack : p + 10 * r = x + s) :
    ScalarColumn x l u r s := by
  refine ⟨hx, hl, hu, hr, hs, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem scalar_nongrowing_index (L i : Nat) :
    L - 1 - i = L - (i + 1) := by
  omega

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind := scalar_nongrowing_index L i
  rw [hind] at he
  exact he

private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by

  exact scalar_column_of_equations
    (q i) (carry q i) (carry q (i+1))
    (backCarry q L i) (backCarry q L (i+1))
    (output q i) (backOutput q L i)
    (ha.2.2.1 i hi)
    (carry_bounded q L ha.2.2.1 i (Nat.le_of_lt hi))
    (carry_bounded q L ha.2.2.1 (i+1) (Nat.succ_le_of_lt hi))
    (back_bit q L i ha) (back_bit q L (i+1) ha)
    (output_bounded q i) (output_bounded q (L-1-i))
    (column_equation q i) (back_column_equation q L i ha.2.2.2.1 hi)


private theorem scalar_zero_v_indices (L i : Nat) (hRoom : i+1<L) :
    i+1<L+4 ∧ i+2<L+4 ∧ i+3<L+4 := by
  omega

private theorem small_zero_two_conflict (x : Nat)
    (hZero : x=0) (hTwo : x=2) : False := by
  omega

private theorem small_nine_low (x l c : Nat)
    (hX : x=9) (hL : l=1) (hRec : c=(x+l)/10) : c=1 := by
  rw [hX,hL] at hRec
  exact hRec.trans (by decide)

private theorem small_zero_output_back (b c : Nat)
    (hC : c≤1) (hMap : 0+10*(1+b)=2*9+1+c) :
    b=1 ∧ c=1 := by
  omega

private theorem small_nine_back_one (b : Nat)
    (hBit : b≤1) (hLower : 10*1≤9+b) : b=1 := by
  omega

private theorem small_next_zero_output (x : Nat)
    (hMap : x+10*(1+1)=2*9+1+1) : x=0 := by
  omega

private theorem small_zero_low (l c : Nat)
    (hL : l≤1) (hRec : c=(0+l)/10) : c=0 := by
  omega

private theorem small_zero_back (b c : Nat)
    (hC : c≤1) (hLower : 10*b≤0+c) : b=0 := by
  omega

private theorem small_s_successor_lower (x b : Nat)
    (hB : b≤1) (hLower : 10*1≤x+b) : 9≤x := by
  omega

theorem three_growing_zero_following_a9_zero_v_ports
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
    (hVZero : v (i+1)=0) :
    s (i+1)=9 ∧ s (i+2)=9 ∧
    carry s (i+2)=1 ∧ carry s (i+3)=1 ∧
    backCarry s (L+4) (i+1)=1 ∧ backCarry s (L+4) (i+2)=1 ∧
    backCarry s (L+4) (i+3)=1 ∧ v (i+2)=0 ∧
    carry v (i+2)=0 ∧ carry v (i+3)=0 ∧
    backCarry v (L+4) (i+1)=0 ∧ backCarry v (L+4) (i+2)=0 ∧
    (2*(carry s (i+1)+backCarry s (L+4) (i+2))+
      (carry v (i+1)+backCarry v (L+4) (i+2))=5) ∧
    9≤s (i+3) := by
  rcases P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation.three_growing_zero_following_joint_continuation
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue with
    ⟨_hD,hVLow,_hGuard,_hAD,_hF,hRows⟩
  have hSNines : s (i+1)=9 ∧ s (i+2)=9 := by
    rcases hRows with hA | hB
    · rcases hA with ⟨_hR,_hQ,hSJ,_hRN,_hQN,hSK,_hV,_hUB,_hRB,_hDRange,_hFRange⟩
      exact ⟨hSJ,hSK⟩
    · rcases hB with ⟨_hR,_hQ,_hSJ,_hRN,_hQN,_hSK,hVTwo,_hUB,_hRB,_hDRange,_hFRange⟩
      exact False.elim (small_zero_two_conflict (v (i+1)) hVZero hVTwo)
  rcases hSNines with ⟨hSCurrent,hSNext⟩
  rcases scalar_zero_v_indices L i hRoom with ⟨hJRoom,hKRoom,hTRoom⟩
  have hSJ := column_constraints s (L+4) (i+1) hs hJRoom
  have hSK := column_constraints s (L+4) (i+2) hs hKRoom
  have hST := column_constraints s (L+4) (i+3) hs hTRoom
  have hVJ := column_constraints v (L+4) (i+1) hv hJRoom
  have hVK := column_constraints v (L+4) (i+2) hv hKRoom
  have hSLowNext : carry s (i+2)=1 :=
    small_nine_low (s (i+1)) (carry s (i+1)) (carry s (i+2))
      hSCurrent hExtraLow.1 rfl
  have hSLowSecond : carry s (i+3)=1 :=
    small_nine_low (s (i+2)) (carry s (i+2)) (carry s (i+3))
      hSNext hSLowNext rfl
  have hSMap := nongrowing_balance s (L+4) (i+1) hs hJRoom hSNG
  rw [hSV (i+1) hJRoom] at hSMap
  rcases small_zero_output_back
      (backCarry s (L+4) (i+1)) (backCarry s (L+4) (i+2))
      hSJ.2.2.2.2.1
      (by simpa only [hVZero,hSLowNext,hSCurrent,hExtraLow.1] using hSMap) with
    ⟨hSBackCurrent,hSBackNext⟩
  have hSBackSecond : backCarry s (L+4) (i+3)=1 :=
    small_nine_back_one (backCarry s (L+4) (i+3)) hSK.2.2.2.2.1
      (by simpa only [hSNext,hSBackNext] using hSK.2.2.2.2.2.2.2.1)
  have hSNextMap := nongrowing_balance s (L+4) (i+2) hs hKRoom hSNG
  rw [hSV (i+2) hKRoom] at hSNextMap
  have hVNext : v (i+2)=0 :=
    small_next_zero_output (v (i+2))
      (by simpa only [hSLowSecond,hSBackNext,hSNext,hSLowNext,hSBackSecond] using hSNextMap)
  have hVLowNext : carry v (i+2)=0 :=
    small_zero_low (carry v (i+1)) (carry v (i+2)) hVJ.2.1
      (by simpa only [hVZero] using
        (show carry v (i+2)=(v (i+1)+carry v (i+1))/10 from rfl))
  have hVLowSecond : carry v (i+3)=0 :=
    small_zero_low (carry v (i+2)) (carry v (i+3)) hVK.2.1
      (by simpa only [hVNext] using
        (show carry v (i+3)=(v (i+2)+carry v (i+2))/10 from rfl))
  have hVBackCurrent : backCarry v (L+4) (i+1)=0 :=
    small_zero_back (backCarry v (L+4) (i+1)) (backCarry v (L+4) (i+2))
      hVJ.2.2.2.2.1
      (by simpa only [hVZero] using hVJ.2.2.2.2.2.2.2.1)
  have hVBackNext : backCarry v (L+4) (i+2)=0 :=
    small_zero_back (backCarry v (L+4) (i+2)) (backCarry v (L+4) (i+3))
      hVK.2.2.2.2.1
      (by simpa only [hVNext] using hVK.2.2.2.2.2.2.2.1)
  have hGuardExact :
      2*(carry s (i+1)+backCarry s (L+4) (i+2))+
        (carry v (i+1)+backCarry v (L+4) (i+2))=5 := by
    simpa only [hExtraLow.1,hSBackNext,hVLow,hVBackNext] using
      (show 2*(1+1)+(1+0)=(5:Nat) from by decide)
  have hSLower : 9≤s (i+3) :=
    small_s_successor_lower (s (i+3)) (backCarry s (L+4) (i+4))
      hST.2.2.2.2.1
      (by simpa only [hSBackSecond] using hST.2.2.2.2.2.2.2.1)
  exact ⟨hSCurrent,hSNext,hSLowNext,hSLowSecond,hSBackCurrent,hSBackNext,
    hSBackSecond,hVNext,hVLowNext,hVLowSecond,hVBackCurrent,hVBackNext,
    hGuardExact,hSLower⟩

#print axioms three_growing_zero_following_a9_zero_v_ports

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9ZeroVPorts
