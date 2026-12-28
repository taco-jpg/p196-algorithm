import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenDoubleGuarded

/-!
SOURCE_ONLY_UNCOMPILED.
This contextual obstruction retains the exact original61 caller interface.
At K=i+5 the parent gives E_K9 and backE_K0. At J=i+6 it gives
lowE_J1, backE_J0, lowD_J0, backD_J0 and backU_J0.
The SAME E growing equation forces E_J=D_J9; the SAME D nongrowing
equation then requires U_J at least18, contrary to its reflected zero.
Only K<L is used to place J in the E/D/U widths. No guardJ, J<L,
new leading-column supplier, finite search or actual occurrence is assumed.
The contradiction concerns all61 explicit hypotheses jointly; it is not
an unconditional claim about the original196 trajectory.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenNextObstruction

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

private theorem small_reflected_zero_bound (x b : Nat)
    (hUpper : x+b≤10*0+9) : x≤9 := by
  omega

private theorem small_outgoing_zero (x c : Nat)
    (hx : x≤9) (h : 10*c≤x) : c=0 := by
  omega

private theorem scalar_j_obstruction_indices (L i : Nat) (h : i+5<L) :
    0<i+6 ∧ i+6<L+2 ∧ i+6<L+3 ∧
    (i+6)-1=i+5 ∧ i+6+1=i+7 := by
  omega

private theorem small_e_nine_obstruction_inverse (e d c : Nat)
    (hd : d≤9) (hc : c≤1)
    (hLow : 10*c≤e+1) (hUpper : e+1≤10*c+9)
    (hMap : d+10*c=e+10) :
    e=9 ∧ d=9 ∧ c=1 := by
  omega

private theorem small_eighteen_reflected_zero (u b : Nat)
    (hu : u≤9) (hMap : u=18+b) : False := by
  omega

theorem three_growing_zero_following_b_seventeen_next_obstruction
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
    False := by
  have h61 :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenDoubleGuarded.three_growing_zero_following_b_seventeen_double_guarded
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSeventeen hGuardI hGuardH
  rcases h61 with
    ⟨h60,_hRK,_hQK,_hSK,_hVK,hBUJ,_hBRJ,_hBSJ,_hBVK,_hBVJ⟩
  rcases h60 with
    ⟨hKRoom,_hVH,hAEdu,_hFHistory,_hFK,_hRows,
      _hLowK,hBackK,hNext,_hSV⟩
  rcases hAEdu with ⟨_hAK,hEK,_hDK,_hUK⟩
  rcases hBackK with ⟨_hBAK,hBEK,_hBDK,_hBUK,_hBRK,_hBQK,_hBSK⟩
  rcases hNext with
    ⟨_hCAJ,hCEJ,hCDJ,_hCUJ,_hCRJ,_hCQJ,_hCSJ,_hCVJ,hBEJ,hBDJ⟩
  rcases scalar_j_obstruction_indices L i hKRoom with
    ⟨hJPositive,hJRoomE,hJRoomD,hJPrev,hJNext⟩
  rcases column_constraints e (L+2) (i+6) he hJRoomE with
    ⟨_hEJBound,_hEJLowBound,hENextBound,_hEBackBound,_hENextBackBound,
      hELow,hEUpper,_hEBackLow,_hEBackUpper⟩
  rcases column_constraints d (L+3) (i+6) hd hJRoomD with
    ⟨_hDJBound,_hDJLowBound,_hDNextBound,_hDBackBound,_hDNextBackBound,
      hDLow,_hDUpper,_hDBackLow,hDBackUpper⟩
  rcases column_constraints u (L+3) (i+6) hu hJRoomD with
    ⟨_hUJBound,_hUJLowBound,_hUNextBound,_hUBackBound,_hUNextBackBound,
      _hULow,_hUUpper,_hUBackLow,hUBackUpper⟩
  have hDSmall : d (i+6)≤9 :=
    small_reflected_zero_bound (d (i+6)) (backCarry d (L+3) (i+7))
      (by simpa only [hJNext,hBDJ] using hDBackUpper)
  have hUSmall : u (i+6)≤9 :=
    small_reflected_zero_bound (u (i+6)) (backCarry u (L+3) (i+7))
      (by simpa only [hJNext,hBUJ] using hUBackUpper)
  have hEMap := growing_balance e (L+2) (i+6) he hJPositive hJRoomE hEG
  rw [hED (i+6) hJRoomE] at hEMap
  have hEBalance : d (i+6)+10*carry e (i+7)=e (i+6)+10 := by
    simpa only [hJNext,hJPrev,hEK,hCEJ,hBEK,hBEJ,
      Nat.add_zero,Nat.add_assoc] using hEMap
  rcases small_e_nine_obstruction_inverse
      (e (i+6)) (d (i+6)) (carry e (i+7))
      hDSmall
      (by simpa only [hJNext] using hENextBound)
      (by simpa only [hJNext,hCEJ] using hELow)
      (by simpa only [hJNext,hCEJ] using hEUpper)
      hEBalance with ⟨_hEJ,hDJ,_hCENext⟩
  have hCDNext : carry d (i+7)=0 :=
    small_outgoing_zero 9 (carry d (i+7)) (by decide)
      (by simpa only [hJNext,hDJ,hCDJ,Nat.add_zero] using hDLow)
  have hDMap := nongrowing_balance d (L+3) (i+6) hd hJRoomD hDNG
  rw [hDU (i+6) hJRoomD] at hDMap
  have hUBalance : u (i+6)=18+backCarry d (L+3) (i+7) := by
    simpa only [hJNext,hDJ,hCDJ,hBDJ,hCDNext,
      Nat.add_zero,Nat.zero_add,Nat.mul_zero] using hDMap
  exact small_eighteen_reflected_zero
    (u (i+6)) (backCarry d (L+3) (i+7)) hUSmall hUBalance

#print axioms three_growing_zero_following_b_seventeen_next_obstruction

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenNextObstruction
