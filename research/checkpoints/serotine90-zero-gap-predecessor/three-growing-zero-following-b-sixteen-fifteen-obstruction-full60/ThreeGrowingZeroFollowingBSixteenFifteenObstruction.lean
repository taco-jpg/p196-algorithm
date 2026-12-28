import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenNext
import P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay

/-!
SOURCE_ONLY_UNCOMPILED. Exact original59 plus Q_(i+3)=15.
This contextual obstruction imports the already-admitted full14 matched-nine
finite-ray theorem; it does not reconstruct that theorem or its induction.
The selected D16 row supplies E_H9/D_H16/U_H14 at H=i+4. The SAME E/D maps
derive E_K=D_K9 and the exact low/reflected inlet at K=i+5.
The original H<L conclusion supplies both column ranges. No guardH, guardK,
guardJ, extra strict room, leading-column supplier or global196 claim is added.
The parent Q_H reflected bit remains unconstrained; it is never set to zero.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFifteenObstruction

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

private theorem small_back_below_nine (x b n : Nat)
    (hx : x≤8) (hn : n≤1) (h : 10*b≤x+n) : b=0 := by
  omega

private theorem scalar_seed_indices (L i : Nat) (h : i+4<L) :
    0<i+4 ∧ i+3<L+2 ∧ i+4<L+2 ∧ i+4<L+3 ∧
    (i+4)-1=i+3 ∧ 0<i+5 ∧ i+5<L+2 ∧ i+5<L+3 ∧
    (i+5)-1=i+4 := by
  omega

private theorem small_seed_e (c b : Nat) (hb : b≤1)
    (h : 16+10*c=9+6+b) : c=0 ∧ b=1 := by
  omega

private theorem small_nine_back_next (b : Nat)
    (hb : b≤1) (h : 10≤9+b) : b=1 := by
  omega

private theorem small_sixteen_low_next (c : Nat)
    (hc : c≤1) (h : 16+1≤10*c+9) : c=1 := by
  omega

private theorem small_seed_d (b : Nat)
    (h : 14+10*(1+1)=2*16+1+b) : b=1 := by
  omega

private theorem small_matched_nines (x y c b : Nat)
    (hx : x≤18) (hb : b≤1)
    (hMap : y+10*(c+1)=x+9+1)
    (hUpper : x≤10*c+9) (hLower : 10≤y+b) :
    x=9 ∧ y=9 := by
  omega

private theorem derive_matched_ray_inlet
    (e d u : Nat → Nat) (L i : Nat)
    (he : Admissible (L+2) e) (hd : Admissible (L+3) d)
    (hEG : carry e (L+2)=1) (hDNG : carry d (L+3)=0)
    (hED : ∀ j, j<L+2 → nextColumns e (L+2) j=d j)
    (hDU : ∀ j, j<L+3 → nextColumns d (L+3) j=u j)
    (hRoomH : i+4<L) (hET : e (i+3)=6)
    (hEH : e (i+4)=9) (hLEH : carry e (i+4)=0)
    (hDH : d (i+4)=16) (hLDH : carry d (i+4)=1)
    (hBDH : backCarry d (L+3) (i+4)=1) (hUH : u (i+4)=14) :
    i+5<L+2 ∧ e (i+5)=9 ∧ d (i+5)=9 ∧
    carry e (i+5)=0 ∧ backCarry e (L+2) (i+5)=1 ∧
    backCarry d (L+3) (i+5)=1 := by
  rcases scalar_seed_indices L i hRoomH with
    ⟨hHPos,hETRoom,hEHRoom,hDHRoom,hHPred,hKPos,hEKRoom,hDKRoom,hKPred⟩
  have hEcT := column_constraints e (L+2) (i+3) he hETRoom
  have hEcH := column_constraints e (L+2) (i+4) he hEHRoom
  have hDcH := column_constraints d (L+3) (i+4) hd hDHRoom
  have hBET : backCarry e (L+2) (i+3)=0 :=
    small_back_below_nine (e (i+3)) (backCarry e (L+2) (i+3))
      (backCarry e (L+2) (i+4))
      (by simpa only [hET] using (by decide : (6 : Nat)≤8))
      hEcT.2.2.2.2.1 hEcT.2.2.2.2.2.2.2.1
  have hEMapH := growing_balance e (L+2) (i+4) he hHPos hEHRoom hEG
  rw [hED (i+4) hEHRoom] at hEMapH
  have hSeedE : 16+10*carry e (i+5)=
      9+6+backCarry e (L+2) (i+4) := by
    simpa only [hHPred,hDH,hEH,hET,hLEH,hBET,Nat.add_zero,Nat.add_assoc]
      using hEMapH
  rcases small_seed_e (carry e (i+5)) (backCarry e (L+2) (i+4))
      hEcH.2.2.2.1 hSeedE with ⟨hLEK,hBEH⟩
  have hBEK : backCarry e (L+2) (i+5)=1 :=
    small_nine_back_next (backCarry e (L+2) (i+5))
      hEcH.2.2.2.2.1
      (by simpa only [hEH,hBEH,Nat.mul_one] using hEcH.2.2.2.2.2.2.2.1)
  have hLDK : carry d (i+5)=1 :=
    small_sixteen_low_next (carry d (i+5)) hDcH.2.2.1
      (by simpa only [hDH,hLDH] using hDcH.2.2.2.2.2.2.1)
  have hDMapH := nongrowing_balance d (L+3) (i+4) hd hDHRoom hDNG
  rw [hDU (i+4) hDHRoom] at hDMapH
  have hBDK : backCarry d (L+3) (i+5)=1 :=
    small_seed_d (backCarry d (L+3) (i+5))
      (by simpa only [hUH,hDH,hLDH,hBDH,hLDK,Nat.add_assoc] using hDMapH)
  have hEcK := column_constraints e (L+2) (i+5) he hEKRoom
  have hDcK := column_constraints d (L+3) (i+5) hd hDKRoom
  have hEMapK := growing_balance e (L+2) (i+5) he hKPos hEKRoom hEG
  rw [hED (i+5) hEKRoom] at hEMapK
  have hMatchedMap :
      d (i+5)+10*(carry e (i+6)+1)=e (i+5)+9+1 := by
    simpa only [hKPred,hEH,hLEK,hBEH,hBEK,Nat.add_zero,Nat.add_assoc]
      using hEMapK
  have hEUpper : e (i+5)≤10*carry e (i+6)+9 := by
    simpa only [hLEK,Nat.add_zero] using hEcK.2.2.2.2.2.2.1
  have hDLower : 10≤d (i+5)+backCarry d (L+3) (i+6) := by
    simpa only [hBDK,Nat.mul_one] using hDcK.2.2.2.2.2.2.2.1
  rcases small_matched_nines (e (i+5)) (d (i+5))
      (carry e (i+6)) (backCarry d (L+3) (i+6))
      hEcK.1 hDcK.2.2.2.2.1 hMatchedMap hEUpper hDLower with ⟨hEK,hDK⟩
  exact ⟨hEKRoom,hEK,hDK,hLEK,hBEK,hBDK⟩

theorem three_growing_zero_following_b_sixteen_fifteen_impossible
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
    (hDSixteen : d (i+3)=16)
    (hQFifteen : q (i+3)=15) : False := by
  have hParent :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenNext.three_growing_zero_following_b_sixteen_next
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
      u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev
      hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSixteen
  rcases hParent.2 with
    ⟨hRoomH,hAET,_hFT,_hAH,_hFH,hLows,hRows,_hQMapH⟩
  have hSelected :
      backCarry d (L+3) (i+4)=1 ∧ d (i+4)=16 ∧
      e (i+4)=9 ∧ u (i+4)=14 := by
    rcases hRows with hTen | hEleven | hFourteen | hFifteen
    · exact False.elim ((by decide : (15 : Nat)≠10)
        (hQFifteen.symm.trans hTen.2.2.1))
    · exact False.elim ((by decide : (15 : Nat)≠11)
        (hQFifteen.symm.trans hEleven.2.2.1))
    · exact False.elim ((by decide : (15 : Nat)≠14)
        (hQFifteen.symm.trans hFourteen.2.2.1))
    · rcases hFifteen with
        ⟨_hUT,_hRT,_hQT,_hST,hBDH,_hBUH,_hBRH,hDH,hEH,hUH,_hRH,_hQH,_hSH⟩
      exact ⟨hBDH,hDH,hEH,hUH⟩
  rcases hSelected with ⟨hBDH,hDH,hEH,hUH⟩
  rcases hLows with ⟨_hLAH,hLEH,hLDH,_hLUH,_hLRH,_hLQH,_hLSH⟩
  rcases derive_matched_ray_inlet e d u L i he hd hEG hDNG hED hDU
      hRoomH hAET.2 hEH hLEH hDH hLDH hBDH hUH with
    ⟨hKRoom,hEK,hDK,hLEK,hBEK,hBDK⟩
  exact P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible
    e d (L+2) (i+5) he hd hEG hED hKRoom hEK hDK hLEK hBEK hBDK

#print axioms three_growing_zero_following_b_sixteen_fifteen_impossible
end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFifteenObstruction
