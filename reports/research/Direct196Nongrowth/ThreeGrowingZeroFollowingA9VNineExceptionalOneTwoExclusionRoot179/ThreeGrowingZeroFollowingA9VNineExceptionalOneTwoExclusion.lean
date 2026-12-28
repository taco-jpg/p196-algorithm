import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext

/-!
SOURCE_ONLY_UNCOMPILED.
The unchanged exceptional-K full61 frame plus S_H=1 and S_K=2, H=i+4,K=i+5.
The unique retained K row0/2/5/11/2 and its reflected S_J0 port are incompatible
with the SAME A/E upper window and D/U/R/Q maps at J=i+6:
D_J=U_J=R_J=9, Q_J=18, S_J=11, whereas reflected S_J0 implies S_J<=9.
No new guard at J, room assumption, previous-nine inlet or ray induction is used.
All private declarations are literal retained scalar/Foundation adapters.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneTwoExclusion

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

private theorem scalar_growing_index (L i : Nat)
    (hi0 : 0 < i) (hi : i < L) :
    L - i + 1 = L - (i - 1) := by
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

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind := scalar_growing_index L i hi0 hi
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

private theorem small_low_zero (x c : Nat)
    (_hX : x≤9) (_hLow : 10*c≤x+0) : c=0 := by
  omega

private theorem small_reflected_zero_bound (x b : Nat)
    (_hUpper : x+b≤10*0+9) : x≤9 := by
  omega

private theorem small_nine_back_next (n : Nat)
    (hn : n≤1) (h : 10≤9+n) : n=1 := by
  omega

private theorem small_reflected_one_lower (q n : Nat)
    (hn : n≤1) (h : 10≤q+n) : 9≤q := by
  omega

private theorem small_nine_v (v : Nat) (h : v+10=18+1) : v=9 := by
  omega

private theorem small_large_back_one (x b n : Nat)
    (hX : 10≤x) (hBit : b≤1) (hUpper : x+n≤10*b+9) : b=1 := by
  omega

private theorem small_nine_reflect_zero (n : Nat)
    (hUpper : 9+n≤10*0+9) : n=0 := by
  omega

private theorem small_nine_low_one (v c : Nat)
    (hv : 9≤v) (hc : c≤1) (hUpper : v+1≤10*c+9) : c=1 := by
  omega

private theorem small_offset_one (n b : Nat) (h : n+1=n+b) : b=1 := by
  omega

private theorem scalar_j_indices (L i : Nat) (hJ : i+6<L) :
    0<i+6 ∧ i+5<L+3 ∧ i+6<L+1 ∧ i+6<L+2 ∧
    i+6<L+3 ∧ i+6<L+4 ∧ (i+6)-1=i+5 := by
  omega

private theorem small_a_next_upper (x y n b k : Nat)
    (hb : b≤1) (hCol : x≤10*n+9)
    (hMap : y+10*n=x+k+b) : y≤k+10 := by
  omega

private theorem small_e_ten_next (x z n b c : Nat)
    (hCol : ScalarColumn x 1 n b c) (hx : x≤15) (hz : 9≤z)
    (hMap : z+10*(n+1)=x+10+1+b) :
    z=9 ∧ x=8 := by
  rcases hCol with ⟨_hx,_hl,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  have hnCases : n=0 ∨ n=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  rcases hnCases with rfl | rfl <;> rcases hbCases with rfl | rfl <;> omega

private theorem small_zero_r_seed (n b : Nat) (hb : b≤1)
    (hMap : 9+10*n=9+b) : n=0 ∧ b=0 := by
  omega

theorem three_growing_zero_following_a9_v_nine_exceptional_one_two_impossible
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
    (hVNine : v (i+1)=9)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hSuccessorGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)))
    (hQExceptional : q (i+4)=9)
    (hNextGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
      (carry s (i+5)+backCarry s (L+4) (i+6))
      (carry v (i+5)+backCarry v (L+4) (i+6)))
    (hSHOne : s (i+4)=1)
    (hSKTwo : s (i+5)=2) : False := by
  have hParent :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext.three_growing_zero_following_a9_v_nine_exceptional_next
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional
      hNextGuard
  rcases hParent with
    ⟨_hOld,_hHColumns,_hHPorts,_hKRoom,hJRoom,hKLows,hKBacks,_hDKSmall,
      hEKeq,hAKeq,hJLows,hKMaps,_hFBound,_hFPhase,hBranches⟩
  rcases hKLows with ⟨_hLDK,_hLUK,_hLRK,hLQK,_hLSK,_hLVK⟩
  rcases hKBacks with ⟨_hBDK,_hBUK,_hBRK,hBQK,hBEK,hBAK⟩
  rcases hJLows with ⟨hLDJ,hLUJ,hLAJ,hLEJ⟩
  rcases hKMaps with ⟨hDUK,hURK,hRQK,_hQSK,_hSVK⟩
  rcases scalar_j_indices L i hJRoom with
    ⟨hJPos,hQKRoom,hAJRoom,hEJRoom,hDJRoom,hSJRoom,hJPred⟩
  have hAcJ := column_constraints a (L+1) (i+6) ha hAJRoom
  have hEcJ := column_constraints e (L+2) (i+6) he hEJRoom
  have hDcJ := column_constraints d (L+3) (i+6) hd hDJRoom
  have hUcJ := column_constraints u (L+3) (i+6) hu hDJRoom
  have hRcJ := column_constraints r (L+3) (i+6) hr hDJRoom
  have hQcJ := column_constraints q (L+3) (i+6) hq hDJRoom
  have hScJ := column_constraints s (L+4) (i+6) hs hSJRoom
  have hQcK := column_constraints q (L+3) (i+5) hq hQKRoom
  have hAMapJ := growing_balance a (L+1) (i+6) ha hJPos hAJRoom hAG
  rw [hAE (i+6) hAJRoom] at hAMapJ
  have hEMapJ := growing_balance e (L+2) (i+6) he hJPos hEJRoom hEG
  rw [hED (i+6) hEJRoom] at hEMapJ
  have hDMapJ := nongrowing_balance d (L+3) (i+6) hd hDJRoom hDNG
  rw [hDU (i+6) hDJRoom] at hDMapJ
  have hUMapJ := nongrowing_balance u (L+3) (i+6) hu hDJRoom hUNG
  rw [hUR (i+6) hDJRoom] at hUMapJ
  have hRMapJ := nongrowing_balance r (L+3) (i+6) hr hDJRoom hRNG
  rw [hRQ (i+6) hDJRoom] at hRMapJ
  have hQMapJ := growing_balance q (L+3) (i+6) hq hJPos hDJRoom hQG
  rw [hQS (i+6) hDJRoom] at hQMapJ
  rcases hBranches with hParentZero | hParentOne
  · exact False.elim ((by decide : (1 : Nat)≠0) (hSHOne.symm.trans hParentZero.1))
  ·
    rcases hParentOne with ⟨_hSH,_hVH,_hBSK,_hLSJ,hRows,_hVKMap,hProfiles⟩
    have hKRow : d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=5 ∧ q (i+5)=11 := by
      rcases hRows with h0 | h1 | h2 | h4 | h5 | h6 | h7 | h0'
      · exact False.elim ((by decide : (2 : Nat)≠0)
          (hSKTwo.symm.trans h0.2.2.2.2))
      · exact False.elim ((by decide : (2 : Nat)≠1)
          (hSKTwo.symm.trans h1.2.2.2.2))
      · exact ⟨h2.1,h2.2.1,h2.2.2.1,h2.2.2.2.1⟩
      · exact False.elim ((by decide : (2 : Nat)≠4)
          (hSKTwo.symm.trans h4.2.2.2.2))
      · exact False.elim ((by decide : (2 : Nat)≠5)
          (hSKTwo.symm.trans h5.2.2.2.2))
      · exact False.elim ((by decide : (2 : Nat)≠6)
          (hSKTwo.symm.trans h6.2.2.2.2))
      · exact False.elim ((by decide : (2 : Nat)≠7)
          (hSKTwo.symm.trans h7.2.2.2.2))
      · exact False.elim ((by decide : (2 : Nat)≠0)
          (hSKTwo.symm.trans h0'.2.2.2.2))
    have hBSJ : backCarry s (L+4) (i+6)=0 := by
      rcases hProfiles with h0 | h1 | h2 | h4 | h5 | h6 | h7
      · exact False.elim ((by decide : (2 : Nat)≠0)
          (hSKTwo.symm.trans h0.1))
      · exact False.elim ((by decide : (2 : Nat)≠1)
          (hSKTwo.symm.trans h1.1))
      · exact h2.2.2
      · exact False.elim ((by decide : (2 : Nat)≠4)
          (hSKTwo.symm.trans h4.1))
      · exact False.elim ((by decide : (2 : Nat)≠5)
          (hSKTwo.symm.trans h5.1))
      · exact False.elim ((by decide : (2 : Nat)≠6)
          (hSKTwo.symm.trans h6.1))
      · exact False.elim ((by decide : (2 : Nat)≠7)
          (hSKTwo.symm.trans h7.1))
    rcases hKRow with ⟨hDK,hUK,hRK,hQK⟩
    have hEK : e (i+5)=10 := by simpa only [hDK] using hEKeq
    have hAK : a (i+5)=5 := by simpa only [hDK] using hAKeq
    have hEUpper : e (i+6)≤15 :=
      small_a_next_upper (a (i+6)) (e (i+6))
        (carry a (i+7)) (backCarry a (L+1) (i+6)) 5
        hAcJ.2.2.2.1
        (by simpa only [hLAJ,Nat.add_zero] using hAcJ.2.2.2.2.2.2.1)
        (by simpa only [hJPred,hAK,hBAK,hLAJ,Nat.add_zero] using hAMapJ)
    have hEColJ : ScalarColumn (e (i+6)) 1 (carry e (i+7))
        (backCarry e (L+2) (i+6)) (backCarry e (L+2) (i+7)) := by
      simpa only [ScalarColumn,hLEJ] using hEcJ
    have hBDJ : backCarry d (L+3) (i+6)=1 :=
      small_offset_one 1 (backCarry d (L+3) (i+6))
        (by simpa only [hDK,hUK] using hDUK)
    have hBUJ : backCarry u (L+3) (i+6)=1 :=
      small_offset_one 4 (backCarry u (L+3) (i+6))
        (by simpa only [hUK,hRK] using hURK)
    have hRCancel : 10*carry r (i+6)=backCarry r (L+3) (i+6) :=
      Nat.add_left_cancel
        (show 11+10*carry r (i+6)=11+backCarry r (L+3) (i+6) from by
          simpa only [hQK,hRK] using hRQK)
    rcases small_zero_r_seed (carry r (i+6)) (backCarry r (L+3) (i+6))
        (back_bit r (L+3) (i+6) hr)
        (congrArg (fun n : Nat => 9+n) hRCancel) with ⟨hLRJ,hBRJ⟩
    have hDLower : 9≤d (i+6) :=
      small_reflected_one_lower (d (i+6)) (backCarry d (L+3) (i+7))
        hDcJ.2.2.2.2.1
        (by simpa only [hBDJ,Nat.mul_one] using hDcJ.2.2.2.2.2.2.2.1)
    have hEM :
        d (i+6)+10*(carry e (i+7)+1)=
          e (i+6)+10+1+backCarry e (L+2) (i+6) := by
      simpa only [hJPred,hEK,hLEJ,hBEK] using hEMapJ
    rcases small_e_ten_next (e (i+6)) (d (i+6))
        (carry e (i+7)) (backCarry e (L+2) (i+6)) (backCarry e (L+2) (i+7))
        hEColJ hEUpper hDLower hEM with ⟨hDJ,_hEJ⟩
    have hLDN : carry d (i+7)=0 :=
      small_low_zero 9 (carry d (i+7)) (Nat.le_refl 9)
        (by simpa only [hDJ,hLDJ] using hDcJ.2.2.2.2.2.1)
    have hBDN : backCarry d (L+3) (i+7)=1 :=
      small_nine_back_next (backCarry d (L+3) (i+7)) hDcJ.2.2.2.2.1
        (by simpa only [hDJ,hBDJ,Nat.mul_one] using hDcJ.2.2.2.2.2.2.2.1)
    have hUJ : u (i+6)=9 :=
      small_nine_v (u (i+6))
        (by simpa only [hDJ,hLDJ,hBDJ,hLDN,hBDN,
          Nat.add_zero,Nat.zero_add,Nat.mul_one] using hDMapJ)
    have hLUN : carry u (i+7)=0 :=
      small_low_zero 9 (carry u (i+7)) (Nat.le_refl 9)
        (by simpa only [hUJ,hLUJ] using hUcJ.2.2.2.2.2.1)
    have hBUN : backCarry u (L+3) (i+7)=1 :=
      small_nine_back_next (backCarry u (L+3) (i+7)) hUcJ.2.2.2.2.1
        (by simpa only [hUJ,hBUJ,Nat.mul_one] using hUcJ.2.2.2.2.2.2.2.1)
    have hRJ : r (i+6)=9 :=
      small_nine_v (r (i+6))
        (by simpa only [hUJ,hLUJ,hBUJ,hLUN,hBUN,
          Nat.add_zero,Nat.zero_add,Nat.mul_one] using hUMapJ)
    have hLRN : carry r (i+7)=0 :=
      small_low_zero 9 (carry r (i+7)) (Nat.le_refl 9)
        (by simpa only [hRJ,hLRJ] using hRcJ.2.2.2.2.2.1)
    have hBRN : backCarry r (L+3) (i+7)=0 :=
      small_nine_reflect_zero (backCarry r (L+3) (i+7))
        (by simpa only [hRJ,hBRJ] using hRcJ.2.2.2.2.2.2.2.2)
    have hQJ : q (i+6)=18 := by
      simpa only [hRJ,hLRJ,hBRJ,hLRN,hBRN,
        Nat.add_zero,Nat.zero_add,Nat.mul_zero] using hRMapJ
    have hBQKOne : backCarry q (L+3) (i+5)=1 := hBQK.trans hSHOne
    have hLQJ : carry q (i+6)=1 :=
      small_nine_low_one 11 (carry q (i+6)) (by decide) hQcK.2.2.1
        (by simpa only [hQK,hLQK] using hQcK.2.2.2.2.2.2.1)
    have hLQN : carry q (i+7)=1 :=
      small_nine_low_one 18 (carry q (i+7)) (by decide) hQcJ.2.2.1
        (by simpa only [hQJ,hLQJ] using hQcJ.2.2.2.2.2.2.1)
    have hBQJ : backCarry q (L+3) (i+6)=1 :=
      small_large_back_one 18 (backCarry q (L+3) (i+6))
        (backCarry q (L+3) (i+7)) (by decide) hQcJ.2.2.2.1
        (by simpa only [hQJ] using hQcJ.2.2.2.2.2.2.2.2)
    have hSJ : s (i+6)=11 :=
      Nat.add_right_cancel
        (show s (i+6)+20=11+20 from by
          simpa only [hJPred,hQJ,hQK,hLQJ,hBQJ,hLQN,hBQKOne] using hQMapJ)
    have hSUpper : s (i+6)≤9 :=
      small_reflected_zero_bound (s (i+6)) (backCarry s (L+4) (i+7))
        (by simpa only [hBSJ] using hScJ.2.2.2.2.2.2.2.2)
    exact (by decide : ¬((11 : Nat)≤9)) (by simpa only [hSJ] using hSUpper)

#print axioms three_growing_zero_following_a9_v_nine_exceptional_one_two_impossible

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneTwoExclusion
