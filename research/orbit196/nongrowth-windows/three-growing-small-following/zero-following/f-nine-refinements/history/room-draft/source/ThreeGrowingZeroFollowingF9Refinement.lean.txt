import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation

/-!
SOURCE_ONLY_UNCOMPILED.
Separate successors of the frozen SAME56 joint frame.
No following guard or later residue is assumed.
The current module does not assert that the conditional frame is realized.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingF9Refinement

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

private theorem scalar_future_indices (L i : Nat) (_h : i+1<L) :
    0<i+1 ∧ i+1<L+3 ∧ i+2<L+3 ∧ i+3<L+3 ∧
    i+1<L+4 ∧ i+2<L+4 ∧ i+3<L+4 ∧
    0<i+3 ∧ (i+3)-1=i+2 := by
  omega

private theorem small_nine_eighteen_false (x : Nat)
    (_h9 : x=9) (_h18 : x=18) : False := by
  omega

private theorem small_nine_two_false (x : Nat)
    (_h9 : x=9) (_h2 : x=2) : False := by
  omega

private theorem small_ten_eleven_false (x : Nat)
    (_h10 : x=10) (_h11 : x=11) : False := by
  omega

private theorem small_f_bound (x y : Nat)
    (_hMap : y=x+9) (_hBound : y≤18) : x≤9 := by
  omega

private theorem small_low_zero (x c : Nat)
    (_hX : x≤9) (_hLow : 10*c≤x+0) : c=0 := by
  omega

private theorem scalar_extra_room (L i : Nat)
    (_hRoom : i+3<L) (_hNe : i+4≠L) : i+4<L := by
  omega

private theorem small_large_low_one (x l c : Nat)
    (_hX : 10≤x) (_hBit : c≤1)
    (_hUpper : x+l≤10*c+9) : c=1 := by
  omega

private theorem small_large_back_one (x b n : Nat)
    (_hX : 10≤x) (_hBit : b≤1)
    (_hUpper : x+n≤10*b+9) : b=1 := by
  omega

private theorem small_ten_low_one (c : Nat)
    (_hBit : c≤1) (_hUpper : 9+1≤10*c+9) : c=1 := by
  omega

private theorem small_d_nine_fourteen_window (x y c b : Nat)
    (_hX : x=9 ∨ x=14) (_hBit : b≤1)
    (_hLow : 10*c≤x+0) (_hUpper : x+0≤10*c+9)
    (_hMap : y+10*(c+1)=2*x+0+b) : 8≤y ∧ y≤9 := by
  rcases _hX with hNine | hFourteen
  · have hC : c=0 := by omega
    omega
  · have hC : c=1 := by omega
    omega

private theorem small_a9_u_r_large (y z c b : Nat)
    (_hWindow : 8≤y ∧ y≤9) (_hLow : 10*c≤y+0)
    (_hMap : z+10*(c+0)=2*y+0+b) : 16≤z := by
  have hC : c=0 := by omega
  omega

private theorem small_a9_r_q_large (z w c b : Nat)
    (_hZ : 16≤z) (_hBit : c≤1)
    (_hUpper : z+1≤10*c+9)
    (_hMap : w+10*(c+1)=2*z+1+b) : 13≤w := by
  have hC : c=1 := by omega
  omega

private theorem small_large_q_ports (w c b n : Nat)
    (_hW : 13≤w) (_hC : c≤1) (_hB : b≤1)
    (_hLowUpper : w+1≤10*c+9)
    (_hBackUpper : w+n≤10*b+9) : c=1 ∧ b=1 := by
  omega

private theorem small_a9_s_large (w z : Nat)
    (_hW : 13≤w) (_hMap : z+10*(1+1)=w+17+1+1) : 12≤z := by
  omega

private theorem small_s_v_nine_back (b c : Nat)
    (_hC : c≤1) (_hMap : 9+10*(1+b)=2*9+1+c) :
    b=0 ∧ c=0 := by
  omega

private theorem small_back_nine_zero (b : Nat)
    (_hUpper : 9+b≤10*0+9) : b=0 := by
  omega

private theorem small_reflected_zero_bound (x b : Nat)
    (_hUpper : x+b≤10*0+9) : x≤9 := by
  omega

private theorem small_twelve_nine_false (x : Nat)
    (_hLarge : 12≤x) (_hSmall : x≤9) : False := by
  omega

private theorem small_a9_residual (x : Nat)
    (_hRange : x=9 ∨ (12≤x ∧ x≤14))
    (_hForbidden : ¬(x=9 ∨ x=14)) : x=12 ∨ x=13 := by
  omega

private theorem small_offset_twelve_thirteen (x z : Nat)
    (_hCases : x=12 ∨ x=13) (_hMap : x=z+9) : z=3 ∨ z=4 := by
  omega

private theorem small_b_u_nine (y b : Nat)
    (_hWindow : 8≤y ∧ y≤9) (_hBit : b≤1)
    (_hBack : 10*1≤y+b) : y=9 ∧ b=1 := by
  omega

private theorem small_b_r_nine (z : Nat)
    (_hMap : z+10*(0+1)=2*9+0+1) : z=9 := by
  omega

private theorem small_five_low_zero (c : Nat)
    (_hLow : 10*c≤5+1) : c=0 := by
  omega

private theorem small_b_q_eighteen (w : Nat)
    (_hMap : w+10*(0+0)=2*9+0+0) : w=18 := by
  omega

private theorem small_b_s_eighteen (z : Nat)
    (_hMap : z+10*(1+1)=18+18+1+1) : z=18 := by
  omega


theorem three_growing_zero_following_f9_extra_room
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
    f (i+2)=9 → carry f (i+4)=0 ∧ i+4<L := by
  have hJoint := P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation.three_growing_zero_following_joint_continuation
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue
  rcases hJoint with ⟨_hD,_hV,_hGuard,_hAD,hBridge,_hRows⟩
  intro hNine
  rcases hBridge with hNineBranch | hEighteen
  · rcases hNineBranch with ⟨_hFNine,_hBack,hLow,hStrict,hMap⟩
    have hBound : f (i+3)≤9 :=
      small_f_bound (f (i+3)) (a (i+3)) hMap
        (ha.2.2.1 (i+3) (Nat.lt_trans hStrict (Nat.lt_succ_self L)))
    have hColumn := column_constraints f L (i+3) hf hStrict
    have hNextLow : carry f (i+4)=0 :=
      small_low_zero (f (i+3)) (carry f (i+4)) hBound
        (by simpa only [hLow] using hColumn.2.2.2.2.2.1)
    have hNotLast : i+4≠L := by
      intro hEq
      have hEndZero : carry f L=0 := by
        simpa only [hEq] using hNextLow
      exact Nat.one_ne_zero (hFG.symm.trans hEndZero)
    exact ⟨hNextLow,scalar_extra_room L i hStrict hNotLast⟩
  · exact False.elim
      (small_nine_eighteen_false (f (i+2)) hNine hEighteen.1)

#print axioms three_growing_zero_following_f9_extra_room

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingF9Refinement
