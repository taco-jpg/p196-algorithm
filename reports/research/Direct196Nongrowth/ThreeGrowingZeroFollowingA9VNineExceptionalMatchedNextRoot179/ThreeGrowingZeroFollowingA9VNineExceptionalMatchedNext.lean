import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext

/-!
SOURCE_ONLY_UNCOMPILED.
The unchanged exceptional-K full61 frame, with only S_H=0 and S_K=9 appended.
H=i+4, K=i+5 and J=i+6. The complete parent conclusion is retained.
The K row (0,2,4,9,9) is excluded by the SAME E/D/U reflected equations.
The remaining K row gives D/U/R/Q/S/V all9 at J and the exact repeated
incoming low/back tuples at J and J+1. Both E_J7/A_J10 and E_J16/A_J9
remain, with their compatible F phases. No guard at J is assumed.
This is a one-column consequence, not a nongrowing ray or actual realization.
The next reflected A/E/F bits are not assigned beyond their stated constraints.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalMatchedNext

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

private theorem small_nine_reflect_zero (n : Nat)
    (hUpper : 9+n≤10*0+9) : n=0 := by
  omega

private theorem small_nine_low_one (v c : Nat)
    (hv : 9≤v) (hc : c≤1) (hUpper : v+1≤10*c+9) : c=1 := by
  omega

private theorem small_offset_one (n b : Nat) (h : n+1=n+b) : b=1 := by
  omega

private theorem small_equal_offset (c b : Nat) (h : c=c+b) : b=0 := by
  omega

private theorem scalar_after_k_reflection (L i : Nat) (h : i+6=L) :
    L-1-(i+5)=0 := by
  omega

private theorem scalar_after_k_strict (L i : Nat)
    (h : i+5<L) (hne : i+6≠L) : i+6<L := by
  omega

private theorem small_sixteen_not_eighteen (f : Nat)
    (hf : f≤16) : f≠18 := by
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

private theorem small_e_eleven_next (x z n b c : Nat)
    (hCol : ScalarColumn x 1 n b c) (hx : x≤16) (hz : 9≤z)
    (hMap : z+10*(n+1)=x+11+1+b) :
    (z=9 ∧ (x=7 ∨ x=16)) ∨ (z=10 ∧ x=8) := by
  rcases hCol with ⟨_hx,_hl,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  have hnCases : n=0 ∨ n=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  rcases hnCases with rfl | rfl <;> rcases hbCases with rfl | rfl <;> omega

private theorem small_ten_to_large_false (y n b : Nat)
    (hy : 9≤y) (hn : n≤1) (hb : b≤1)
    (hLow : 10≤10*n+9) (hMap : y+10*(n+1)=20+b) : False := by
  omega

private theorem small_nine_to_small_false (y n b : Nat)
    (hy : y≤9) (hLow : 10*n≤9)
    (hMap : y+10*n=18+b) : False := by
  omega

private theorem small_zero_r_seed (n b : Nat) (hb : b≤1)
    (hMap : 9+10*n=9+b) : n=0 ∧ b=0 := by
  omega

private theorem small_one_r_seed (n b : Nat) (hb : b≤1)
    (hMap : 9+10*n=19+b) : n=1 ∧ b=0 := by
  omega

private theorem small_seven_e_ports (n b c : Nat)
    (hCol : ScalarColumn 7 1 n b c) : n=0 ∧ b=0 := by
  rcases hCol with ⟨_,_,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem small_sixteen_e_ports (n b c : Nat)
    (hCol : ScalarColumn 16 1 n b c) : n=1 ∧ b=1 := by
  rcases hCol with ⟨_,_,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem small_a_seven_options (x n b c : Nat)
    (hCol : ScalarColumn x 0 n b c)
    (hMap : 7+10*n=x+6+b) :
    (x=1 ∧ n=0 ∧ b=0) ∨ (x=10 ∧ n=1 ∧ b=1) := by
  rcases hCol with ⟨_,_,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  have hnCases : n=0 ∨ n=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  rcases hnCases with rfl | rfl <;> rcases hbCases with rfl | rfl <;> omega

private theorem small_a_sixteen_ports (x n b c : Nat)
    (hCol : ScalarColumn x 0 n b c)
    (hMap : 16+10*n=x+6+b) : x=9 ∧ n=0 ∧ b=1 := by
  rcases hCol with ⟨_,_,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  have hnCases : n=0 ∨ n=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  rcases hnCases with rfl | rfl <;> rcases hbCases with rfl | rfl <;> omega

private theorem small_high_growing_cancel (a f n b k : Nat)
    (h : a+10*(n+1)=f+(k+9)+1+b) :
    a+10*n=f+k+b := by
  omega

private theorem small_f_target_one (x l n b k : Nat)
    (hl : l≤1) (hn : n≤1) (hLow : 10*n≤x+l)
    (hk : 5≤k) (hMap : 1+10*n=x+k+b) : False := by
  omega

private theorem small_f_five_inverse (x a l n b c : Nat)
    (hCol : ScalarColumn x l n b c) (ha : 9≤a ∧ a≤10)
    (hMap : a+10*n=x+5+b) :
    (x+5=a ∧ n=0 ∧ b=0) ∨ (x=a+4 ∧ n=1 ∧ b=1) := by
  rcases hCol with ⟨_,hl,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  have hnCases : n=0 ∨ n=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  rcases hnCases with rfl | rfl <;> rcases hbCases with rfl | rfl <;> omega

private theorem small_f_seven_inverse (x a l n b c : Nat)
    (hCol : ScalarColumn x l n b c) (ha : 9≤a ∧ a≤10)
    (hMap : a+10*n=x+7+b) :
    (x+7=a ∧ n=0 ∧ b=0) ∨ (x=a+2 ∧ n=1 ∧ b=1) := by
  rcases hCol with ⟨_,hl,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  have hnCases : n=0 ∨ n=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  rcases hnCases with rfl | rfl <;> rcases hbCases with rfl | rfl <;> omega

private theorem small_f_fourteen_bound (x a : Nat) (ha : a≤10)
    (h : x+5=a ∨ x=a+4 ∨ x+7=a ∨ x=a+2) : x≤14 := by
  rcases h with h | h | h | h <;> omega

theorem three_growing_zero_following_a9_v_nine_exceptional_matched_next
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
    (hSHZero : s (i+4)=0)
    (hSKNine : s (i+5)=9) :
    (((i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
    backCarry e (L+2) (i+3)=0 ∧
    9≤d (i+4) ∧ d (i+4)≤13 ∧ u (i+4)≤9 ∧ s (i+4)≤9 ∧
    carry d (i+5)=1 ∧ carry u (i+5)=0 ∧
    v (i+4)+10*carry s (i+5)=2*s (i+4)+1+backCarry s (L+4) (i+5) ∧
    ((d (i+3)=12 ∧ carry r (i+5)=0 ∧
      ((d (i+4)=9 ∧ u (i+4)=0 ∧ r (i+4)=1 ∧ q (i+4)=3 ∧ s (i+4)=4) ∨
      (d (i+4)=9 ∧ u (i+4)=0 ∧ r (i+4)=1 ∧ q (i+4)=4 ∧ s (i+4)=5) ∨
      (d (i+4)=10 ∧ u (i+4)=1 ∧ r (i+4)=2 ∧ q (i+4)=5 ∧ s (i+4)=6) ∨
      (d (i+4)=10 ∧ u (i+4)=1 ∧ r (i+4)=3 ∧ q (i+4)=8 ∧ s (i+4)=9) ∨
      (d (i+4)=10 ∧ u (i+4)=2 ∧ r (i+4)=5 ∧ q (i+4)=12 ∧ s (i+4)=4) ∨
      (d (i+4)=11 ∧ u (i+4)=3 ∧ r (i+4)=6 ∧ q (i+4)=13 ∧ s (i+4)=5) ∨
      (d (i+4)=11 ∧ u (i+4)=3 ∧ r (i+4)=6 ∧ q (i+4)=14 ∧ s (i+4)=6) ∨
      (d (i+4)=11 ∧ u (i+4)=4 ∧ r (i+4)=8 ∧ q (i+4)=17 ∧ s (i+4)=9))) ∨
     (d (i+3)=13 ∧ carry r (i+5)=1 ∧
      ((d (i+4)=11 ∧ u (i+4)=4 ∧ r (i+4)=9 ∧ q (i+4)=0 ∧ s (i+4)=1) ∨
      (d (i+4)=12 ∧ u (i+4)=5 ∧ r (i+4)=11 ∧ q (i+4)=3 ∧ s (i+4)=4) ∨
      (d (i+4)=12 ∧ u (i+4)=5 ∧ r (i+4)=11 ∧ q (i+4)=4 ∧ s (i+4)=5) ∨
      (d (i+4)=12 ∧ u (i+4)=6 ∧ r (i+4)=12 ∧ q (i+4)=5 ∧ s (i+4)=6) ∨
      (d (i+4)=12 ∧ u (i+4)=6 ∧ r (i+4)=13 ∧ q (i+4)=8 ∧ s (i+4)=9) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=14 ∧ q (i+4)=9 ∧ s (i+4)=0) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=14 ∧ q (i+4)=9 ∧ s (i+4)=1) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=15 ∧ q (i+4)=12 ∧ s (i+4)=4) ∨
      (d (i+4)=13 ∧ u (i+4)=8 ∧ r (i+4)=16 ∧ q (i+4)=13 ∧ s (i+4)=5) ∨
      (d (i+4)=13 ∧ u (i+4)=8 ∧ r (i+4)=16 ∧ q (i+4)=14 ∧ s (i+4)=6))))) ∧
    (f 0=18 ∧ a 0=9 ∧ e 0=10) ∧ i+4<L ∧
    (a (i+3)=d (i+3) ∧ e (i+3)+10=d (i+3) ∧
      carry a (i+4)=1 ∧ backCarry a (L+1) (i+3)=1) ∧
    ((f (i+3)+9=d (i+3) ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
     (f (i+3)=d (i+3) ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1)) ∧
    e (i+4)≤9 ∧ carry e (i+5)=0 ∧
    d (i+4)=e (i+4)+e (i+3)+backCarry e (L+2) (i+4) ∧
    e (i+4)+10*(carry a (i+5)+1)=
      a (i+4)+d (i+3)+1+backCarry a (L+1) (i+4) ∧
    a (i+4)+10*carry f (i+5)+9=
      f (i+4)+d (i+3)+backCarry f L (i+4) ∧
    ((d (i+3)=12 ∧
      ((d (i+4)=9 ∧ e (i+4)=7 ∧
        ((a (i+4)=4 ∧ (f (i+4)=1 ∨ f (i+4)=10)) ∨
         (a (i+4)=13 ∧ f (i+4)=9 ∧ carry f (i+4)=0 ∧
          carry f (i+5)=0 ∧ backCarry f L (i+4)=1 ∧ backCarry f L (i+5)=1))) ∨
       (d (i+4)=10 ∧ e (i+4)=8 ∧ a (i+4)=5 ∧
        (f (i+4)=2 ∨ f (i+4)=11)) ∨
       (d (i+4)=11 ∧ e (i+4)=9 ∧ a (i+4)=6 ∧
        (f (i+4)=3 ∨ f (i+4)=12)))) ∨
     (d (i+3)=13 ∧
      ((d (i+4)=11 ∧ e (i+4)=8 ∧
        ((a (i+4)=4 ∧ (f (i+4)=0 ∨ f (i+4)=9)) ∨
         (a (i+4)=13 ∧ (f (i+4)=9 ∨ f (i+4)=18)))) ∨
       ((d (i+4)=12 ∨ d (i+4)=13) ∧ e (i+4)=9 ∧
        ((a (i+4)=5 ∧ (f (i+4)=1 ∨ f (i+4)=10)) ∨
         (a (i+4)=14 ∧ f (i+4)=9 ∧ carry f (i+4)=0 ∧
          carry f (i+5)=0 ∧ backCarry f L (i+4)=1 ∧ backCarry f L (i+5)=1))))))) ∧
    (d (i+3)=13 ∧ d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=14 ∧
      q (i+4)=9 ∧ e (i+4)=9) ∧
    (carry s (i+4)=1 ∧ carry v (i+4)=1 ∧
      backCarry s (L+4) (i+4)=0 ∧ backCarry v (L+4) (i+4)=0) ∧
    i+5<L ∧ i+6<L ∧
    (carry d (i+5)=1 ∧ carry u (i+5)=0 ∧ carry r (i+5)=1 ∧
      carry q (i+5)=1 ∧ carry s (i+5)=0 ∧ carry v (i+5)=0) ∧
    (backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=0 ∧
      backCarry r (L+3) (i+5)=0 ∧ backCarry q (L+3) (i+5)=s (i+4) ∧
      backCarry e (L+2) (i+5)=1 ∧ backCarry a (L+1) (i+5)=0) ∧
    d (i+5)≤1 ∧ e (i+5)=d (i+5)+10 ∧ a (i+5)=d (i+5)+5 ∧
    (carry d (i+6)=0 ∧ carry u (i+6)=0 ∧ carry a (i+6)=0 ∧ carry e (i+6)=1) ∧
    (u (i+5)=2*d (i+5)+1+backCarry d (L+3) (i+6) ∧
      r (i+5)=2*u (i+5)+backCarry u (L+3) (i+6) ∧
      q (i+5)+10*carry r (i+6)=2*r (i+5)+1+backCarry r (L+3) (i+6) ∧
      s (i+5)+10*(carry q (i+6)+s (i+4))=q (i+5)+9+1+s (i+4) ∧
      v (i+5)+10*(carry s (i+6)+backCarry s (L+4) (i+5))=
        2*s (i+5)+backCarry s (L+4) (i+6)) ∧
    f (i+5)≤16 ∧
    ((a (i+4)=5 ∧ (f (i+4)=1 ∨ f (i+4)=10) ∧
        ((f (i+5)+1=a (i+5) ∧ carry f (i+6)=0 ∧ backCarry f L (i+5)=0) ∨
         (f (i+5)=a (i+5)+8 ∧ carry f (i+6)=1 ∧ backCarry f L (i+5)=1)) ∧
        ((d (i+5)=0 ∧ a (i+5)=5 ∧ (f (i+5)=4 ∨ f (i+5)=13)) ∨
         (d (i+5)=1 ∧ a (i+5)=6 ∧ (f (i+5)=5 ∨ f (i+5)=14)))) ∨
      (a (i+4)=14 ∧ f (i+4)=9 ∧ carry f (i+5)=0 ∧
        backCarry f L (i+5)=1 ∧ carry f (i+6)=1 ∧
        f (i+5)=a (i+5)+10 ∧
        ((d (i+5)=0 ∧ a (i+5)=5 ∧ f (i+5)=15) ∨
         (d (i+5)=1 ∧ a (i+5)=6 ∧ f (i+5)=16)))) ∧
    ((s (i+4)=0 ∧ v (i+4)=2 ∧
      backCarry s (L+4) (i+5)=1 ∧ backCarry v (L+4) (i+5)=1 ∧
      ((d (i+5)=0 ∧ u (i+5)=1 ∧ r (i+5)=2 ∧ q (i+5)=5 ∧ s (i+5)=15) ∨
        (d (i+5)=0 ∧ u (i+5)=1 ∧ r (i+5)=2 ∧ q (i+5)=6 ∧ s (i+5)=16) ∨
        (d (i+5)=0 ∧ u (i+5)=1 ∧ r (i+5)=3 ∧ q (i+5)=7 ∧ s (i+5)=17) ∨
        (d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=4 ∧ q (i+5)=9 ∧ s (i+5)=9) ∨
        (d (i+5)=1 ∧ u (i+5)=4 ∧ r (i+5)=9 ∧ q (i+5)=9 ∧ s (i+5)=9)) ∧
      ((s (i+5)=9 ∧ v (i+5)=9 ∧ carry s (i+6)=0 ∧ carry v (i+6)=0 ∧
         backCarry s (L+4) (i+6)=1 ∧ backCarry v (L+4) (i+6)=1) ∨
       (carry s (i+6)=1 ∧ carry v (i+6)=1 ∧
        ((s (i+5)=15 ∧ (v (i+5)=10 ∨ v (i+5)=11)) ∨
         (s (i+5)=16 ∧ (v (i+5)=12 ∨ v (i+5)=13)) ∨
         (s (i+5)=17 ∧ v (i+5)=14 ∧ backCarry s (L+4) (i+6)=0))))) ∨
     (s (i+4)=1 ∧ v (i+4)=3 ∧ backCarry s (L+4) (i+5)=0 ∧
      carry s (i+6)=0 ∧
      ((d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=4 ∧ q (i+5)=9 ∧ s (i+5)=0) ∨
        (d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=4 ∧ q (i+5)=10 ∧ s (i+5)=1) ∨
        (d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=5 ∧ q (i+5)=11 ∧ s (i+5)=2) ∨
        (d (i+5)=1 ∧ u (i+5)=3 ∧ r (i+5)=6 ∧ q (i+5)=13 ∧ s (i+5)=4) ∨
        (d (i+5)=1 ∧ u (i+5)=3 ∧ r (i+5)=6 ∧ q (i+5)=14 ∧ s (i+5)=5) ∨
        (d (i+5)=1 ∧ u (i+5)=3 ∧ r (i+5)=7 ∧ q (i+5)=15 ∧ s (i+5)=6) ∨
        (d (i+5)=1 ∧ u (i+5)=3 ∧ r (i+5)=7 ∧ q (i+5)=16 ∧ s (i+5)=7) ∨
        (d (i+5)=1 ∧ u (i+5)=4 ∧ r (i+5)=9 ∧ q (i+5)=9 ∧ s (i+5)=0)) ∧
      v (i+5)=2*s (i+5)+backCarry s (L+4) (i+6) ∧
      ((s (i+5)=0 ∧ (v (i+5)=0 ∨ v (i+5)=1)) ∨
       (s (i+5)=1 ∧ (v (i+5)=2 ∨ v (i+5)=3)) ∨
       (s (i+5)=2 ∧ v (i+5)=4 ∧ backCarry s (L+4) (i+6)=0) ∨
       (s (i+5)=4 ∧ v (i+5)=9 ∧ backCarry s (L+4) (i+6)=1 ∧
         backCarry v (L+4) (i+6)=1) ∨
       (s (i+5)=5 ∧ (v (i+5)=10 ∨ v (i+5)=11)) ∨
       (s (i+5)=6 ∧ (v (i+5)=12 ∨ v (i+5)=13)) ∨
       (s (i+5)=7 ∧ v (i+5)=14 ∧ backCarry s (L+4) (i+6)=0))))) ∧
    (d (i+5)=1 ∧ u (i+5)=4 ∧ r (i+5)=9 ∧ q (i+5)=9 ∧
      s (i+5)=9 ∧ v (i+5)=9 ∧ a (i+5)=6 ∧ e (i+5)=11) ∧
    i+7<L ∧
    (d (i+6)=9 ∧ u (i+6)=9 ∧ r (i+6)=9 ∧ q (i+6)=9 ∧
      s (i+6)=9 ∧ v (i+6)=9) ∧
    (carry d (i+6)=0 ∧ carry u (i+6)=0 ∧ carry r (i+6)=1 ∧
      carry q (i+6)=1 ∧ carry s (i+6)=0 ∧ carry v (i+6)=0) ∧
    (backCarry d (L+3) (i+6)=1 ∧ backCarry u (L+3) (i+6)=1 ∧
      backCarry r (L+3) (i+6)=0 ∧ backCarry q (L+3) (i+6)=0 ∧
      backCarry s (L+4) (i+6)=1 ∧ backCarry v (L+4) (i+6)=1) ∧
    (carry d (i+7)=0 ∧ carry u (i+7)=0 ∧ carry r (i+7)=1 ∧
      carry q (i+7)=1 ∧ carry s (i+7)=0 ∧ carry v (i+7)=0) ∧
    (backCarry d (L+3) (i+7)=1 ∧ backCarry u (L+3) (i+7)=1 ∧
      backCarry r (L+3) (i+7)=0 ∧ backCarry q (L+3) (i+7)=0 ∧
      backCarry s (L+4) (i+7)=1 ∧ backCarry v (L+4) (i+7)=1) ∧
    ((e (i+6)=7 ∧ a (i+6)=10 ∧ carry e (i+7)=0 ∧
      backCarry e (L+2) (i+6)=0 ∧ carry a (i+7)=1 ∧
      backCarry a (L+1) (i+6)=1) ∨
    (e (i+6)=16 ∧ a (i+6)=9 ∧ carry e (i+7)=1 ∧
      backCarry e (L+2) (i+6)=1 ∧ carry a (i+7)=0 ∧
      backCarry a (L+1) (i+6)=1)) ∧
    ((a (i+4)=5 ∧ (f (i+5)=5 ∨ f (i+5)=14) ∧
      ((f (i+6)+5=a (i+6) ∧ carry f (i+7)=0 ∧ backCarry f L (i+6)=0) ∨
       (f (i+6)=a (i+6)+4 ∧ carry f (i+7)=1 ∧ backCarry f L (i+6)=1))) ∨
    (a (i+4)=14 ∧ f (i+5)=16 ∧
      ((f (i+6)+7=a (i+6) ∧ carry f (i+7)=0 ∧ backCarry f L (i+6)=0) ∨
       (f (i+6)=a (i+6)+2 ∧ carry f (i+7)=1 ∧ backCarry f L (i+6)=1)))) ∧
    f (i+6)≤14 := by
  have hParent :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext.three_growing_zero_following_a9_v_nine_exceptional_next
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional
      hNextGuard
  have hRetained := hParent
  rcases hParent with
    ⟨hOld,hHColumns,hHPorts,hKRoom,hJRoom,hKLows,hKBacks,hDKSmall,
      hEKeq,hAKeq,hJLows,hKMaps,hFBound,hFPhase,hBranches⟩
  have hFZero : f 0=18 := hOld.2.1.1
  rcases hKLows with ⟨hLDK,hLUK,hLRK,hLQK,hLSK,hLVK⟩
  rcases hKBacks with ⟨hBDK,hBUK,hBRK,hBQK,hBEK,hBAK⟩
  rcases hJLows with ⟨hLDJ,hLUJ,hLAJ,hLEJ⟩
  rcases hKMaps with ⟨hDUK,hURK,hRQK,hQSK,hSVK⟩
  rcases scalar_j_indices L i hJRoom with
    ⟨hJPos,hQKRoom,hAJRoom,hEJRoom,hDJRoom,hSJRoom,hJPred⟩
  have hFcJ := column_constraints f L (i+6) hf hJRoom
  have hAcJ := column_constraints a (L+1) (i+6) ha hAJRoom
  have hEcJ := column_constraints e (L+2) (i+6) he hEJRoom
  have hDcJ := column_constraints d (L+3) (i+6) hd hDJRoom
  have hUcJ := column_constraints u (L+3) (i+6) hu hDJRoom
  have hRcJ := column_constraints r (L+3) (i+6) hr hDJRoom
  have hQcJ := column_constraints q (L+3) (i+6) hq hDJRoom
  have hScJ := column_constraints s (L+4) (i+6) hs hSJRoom
  have hVcJ := column_constraints v (L+4) (i+6) hv hSJRoom
  have hQcK := column_constraints q (L+3) (i+5) hq hQKRoom
  have hFMapJ := growing_balance f L (i+6) hf hJPos hJRoom hFG
  rw [hFA (i+6) hJRoom] at hFMapJ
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
  have hSMapJ := nongrowing_balance s (L+4) (i+6) hs hSJRoom hSNG
  rw [hSV (i+6) hSJRoom] at hSMapJ
  have hEUpper : e (i+6)≤a (i+5)+10 :=
    small_a_next_upper (a (i+6)) (e (i+6))
      (carry a (i+7)) (backCarry a (L+1) (i+6)) (a (i+5))
      hAcJ.2.2.2.1
      (by simpa only [hLAJ,Nat.add_zero] using hAcJ.2.2.2.2.2.2.1)
      (by simpa only [hJPred,hBAK,hLAJ,Nat.add_zero] using hAMapJ)
  have hEColJ : ScalarColumn (e (i+6)) 1 (carry e (i+7))
      (backCarry e (L+2) (i+6)) (backCarry e (L+2) (i+7)) := by
    simpa only [ScalarColumn,hLEJ] using hEcJ
  rcases hBranches with hZero | hOne
  ·
    rcases hZero with ⟨_hSH,_hVH,hBSK,hBVK,hRows,hProfiles⟩
    have hKRows :
        (d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=4 ∧ q (i+5)=9) ∨
        (d (i+5)=1 ∧ u (i+5)=4 ∧ r (i+5)=9 ∧ q (i+5)=9) := by
      rcases hRows with h15 | h16 | h17 | h0 | h1
      · exact False.elim ((by decide : (9 : Nat)≠15)
          (hSKNine.symm.trans h15.2.2.2.2))
      · exact False.elim ((by decide : (9 : Nat)≠16)
          (hSKNine.symm.trans h16.2.2.2.2))
      · exact False.elim ((by decide : (9 : Nat)≠17)
          (hSKNine.symm.trans h17.2.2.2.2))
      · exact Or.inl ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1⟩
      · exact Or.inr ⟨h1.1,h1.2.1,h1.2.2.1,h1.2.2.2.1⟩
    have hQKNine : q (i+5)=9 := by
      rcases hKRows with h0 | h1
      · exact h0.2.2.2
      · exact h1.2.2.2
    have hNinePorts :
        v (i+5)=9 ∧ carry s (i+6)=0 ∧ carry v (i+6)=0 ∧
        backCarry s (L+4) (i+6)=1 ∧ backCarry v (L+4) (i+6)=1 := by
      rcases hProfiles with hNine | hLarge
      · exact hNine.2
      · rcases hLarge.2.2 with h15 | h16 | h17
        · exact False.elim ((by decide : (9 : Nat)≠15) (hSKNine.symm.trans h15.1))
        · exact False.elim ((by decide : (9 : Nat)≠16) (hSKNine.symm.trans h16.1))
        · exact False.elim ((by decide : (9 : Nat)≠17) (hSKNine.symm.trans h17.1))
    rcases hNinePorts with ⟨hVKNine,hLSJ,hLVJ,hBSJ,hBVJ⟩
    have hBQKZero : backCarry q (L+3) (i+5)=0 := hBQK.trans hSHZero
    have hLQJ : carry q (i+6)=1 :=
      small_nine_low_one 9 (carry q (i+6)) (Nat.le_refl 9) hQcK.2.2.1
        (by simpa only [hQKNine,hLQK] using hQcK.2.2.2.2.2.2.1)
    have hBQJ : backCarry q (L+3) (i+6)=0 :=
      small_nine_reflect_zero (backCarry q (L+3) (i+6))
        (by simpa only [hQKNine,hBQKZero] using hQcK.2.2.2.2.2.2.2.2)
    rcases hKRows with h0 | h1
    ·
      rcases h0 with ⟨hDKZero,hUKTwo,hRKFour,_hQK⟩
      have hEKTen : e (i+5)=10 := by simpa only [hDKZero] using hEKeq
      have hAKFive : a (i+5)=5 := by simpa only [hDKZero] using hAKeq
      have hEJUpper : e (i+6)≤15 := by simpa only [hAKFive] using hEUpper
      have hBDJ : backCarry d (L+3) (i+6)=1 :=
        small_offset_one 1 (backCarry d (L+3) (i+6))
          (by simpa only [hDKZero,hUKTwo] using hDUK)
      have hBUJ : backCarry u (L+3) (i+6)=0 :=
        small_equal_offset 4 (backCarry u (L+3) (i+6))
          (by simpa only [hUKTwo,hRKFour] using hURK)
      rcases small_zero_r_seed (carry r (i+6)) (backCarry r (L+3) (i+6))
          (back_bit r (L+3) (i+6) hr)
          (by simpa only [hQKNine,hRKFour] using hRQK) with ⟨_hLRJ,hBRJ⟩
      have hDLower : 9≤d (i+6) :=
        small_reflected_one_lower (d (i+6)) (backCarry d (L+3) (i+7))
          hDcJ.2.2.2.2.1
          (by simpa only [hBDJ,Nat.mul_one] using hDcJ.2.2.2.2.2.2.2.1)
      have hEM :
          d (i+6)+10*(carry e (i+7)+1)=
            e (i+6)+10+1+backCarry e (L+2) (i+6) := by
        simpa only [hJPred,hEKTen,hLEJ,hBEK] using hEMapJ
      rcases small_e_ten_next (e (i+6)) (d (i+6))
          (carry e (i+7)) (backCarry e (L+2) (i+6)) (backCarry e (L+2) (i+7))
          hEColJ hEJUpper hDLower hEM with ⟨hDJ,_hEJ⟩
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
      have hRUpper : r (i+6)≤9 :=
        small_reflected_zero_bound (r (i+6)) (backCarry r (L+3) (i+7))
          (by simpa only [hBRJ] using hRcJ.2.2.2.2.2.2.2.2)
      exact False.elim (small_nine_to_small_false (r (i+6))
        (carry u (i+7)) (backCarry u (L+3) (i+7)) hRUpper
        (by simpa only [hUJ,hLUJ,Nat.add_zero] using hUcJ.2.2.2.2.2.1)
        (by simpa only [hUJ,hLUJ,hBUJ,Nat.add_zero] using hUMapJ))
    ·
      rcases h1 with ⟨hDKOne,hUKFour,hRKNine,_hQK⟩
      have hEKEleven : e (i+5)=11 := by simpa only [hDKOne] using hEKeq
      have hAKSix : a (i+5)=6 := by simpa only [hDKOne] using hAKeq
      have hEJUpper : e (i+6)≤16 := by simpa only [hAKSix] using hEUpper
      have hBDJ : backCarry d (L+3) (i+6)=1 :=
        small_offset_one 3 (backCarry d (L+3) (i+6))
          (by simpa only [hDKOne,hUKFour] using hDUK)
      have hBUJ : backCarry u (L+3) (i+6)=1 :=
        small_offset_one 8 (backCarry u (L+3) (i+6))
          (by simpa only [hUKFour,hRKNine] using hURK)
      rcases small_one_r_seed (carry r (i+6)) (backCarry r (L+3) (i+6))
          (back_bit r (L+3) (i+6) hr)
          (by simpa only [hQKNine,hRKNine] using hRQK) with ⟨hLRJ,hBRJ⟩
      have hDLower : 9≤d (i+6) :=
        small_reflected_one_lower (d (i+6)) (backCarry d (L+3) (i+7))
          hDcJ.2.2.2.2.1
          (by simpa only [hBDJ,Nat.mul_one] using hDcJ.2.2.2.2.2.2.2.1)
      have hULower : 9≤u (i+6) :=
        small_reflected_one_lower (u (i+6)) (backCarry u (L+3) (i+7))
          hUcJ.2.2.2.2.1
          (by simpa only [hBUJ,Nat.mul_one] using hUcJ.2.2.2.2.2.2.2.1)
      have hEM :
          d (i+6)+10*(carry e (i+7)+1)=
            e (i+6)+11+1+backCarry e (L+2) (i+6) := by
        simpa only [hJPred,hEKEleven,hLEJ,hBEK] using hEMapJ
      have hEChoices := small_e_eleven_next (e (i+6)) (d (i+6))
          (carry e (i+7)) (backCarry e (L+2) (i+6)) (backCarry e (L+2) (i+7))
          hEColJ hEJUpper hDLower hEM
      have hSurvive : d (i+6)=9 ∧ (e (i+6)=7 ∨ e (i+6)=16) := by
        rcases hEChoices with hNine | hTen
        · exact hNine
        · exact False.elim (small_ten_to_large_false (u (i+6))
            (carry d (i+7)) (backCarry d (L+3) (i+7)) hULower
            hDcJ.2.2.1 hDcJ.2.2.2.2.1
            (by simpa only [hTen.1,hLDJ,Nat.add_zero] using hDcJ.2.2.2.2.2.2.1)
            (by simpa only [hTen.1,hLDJ,hBDJ,Nat.add_zero] using hDMapJ))
      rcases hSurvive with ⟨hDJ,hEChoices⟩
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
      have hLRN : carry r (i+7)=1 :=
        small_nine_low_one 9 (carry r (i+7)) (Nat.le_refl 9) hRcJ.2.2.1
          (by simpa only [hRJ,hLRJ] using hRcJ.2.2.2.2.2.2.1)
      have hBRN : backCarry r (L+3) (i+7)=0 :=
        small_nine_reflect_zero (backCarry r (L+3) (i+7))
          (by simpa only [hRJ,hBRJ] using hRcJ.2.2.2.2.2.2.2.2)
      have hQJ : q (i+6)=9 :=
        small_nine_v (q (i+6))
          (by simpa only [hRJ,hLRJ,hBRJ,hLRN,hBRN,
            Nat.add_zero,Nat.zero_add,Nat.mul_one] using hRMapJ)
      have hLQN : carry q (i+7)=1 :=
        small_nine_low_one 9 (carry q (i+7)) (Nat.le_refl 9) hQcJ.2.2.1
          (by simpa only [hQJ,hLQJ] using hQcJ.2.2.2.2.2.2.1)
      have hBQN : backCarry q (L+3) (i+7)=0 :=
        small_nine_reflect_zero (backCarry q (L+3) (i+7))
          (by simpa only [hQJ,hBQJ] using hQcJ.2.2.2.2.2.2.2.2)
      have hSJ : s (i+6)=9 :=
        small_nine_v (s (i+6))
          (by simpa only [hJPred,hQJ,hQKNine,hLQJ,hBQJ,hLQN,hBQKZero,
            Nat.add_zero,Nat.zero_add,Nat.mul_one] using hQMapJ)
      have hLSN : carry s (i+7)=0 :=
        small_low_zero 9 (carry s (i+7)) (Nat.le_refl 9)
          (by simpa only [hSJ,hLSJ] using hScJ.2.2.2.2.2.1)
      have hBSN : backCarry s (L+4) (i+7)=1 :=
        small_nine_back_next (backCarry s (L+4) (i+7)) hScJ.2.2.2.2.1
          (by simpa only [hSJ,hBSJ,Nat.mul_one] using hScJ.2.2.2.2.2.2.2.1)
      have hVJ : v (i+6)=9 :=
        small_nine_v (v (i+6))
          (by simpa only [hSJ,hLSJ,hBSJ,hLSN,hBSN,
            Nat.add_zero,Nat.zero_add,Nat.mul_one] using hSMapJ)
      have hLVN : carry v (i+7)=0 :=
        small_low_zero 9 (carry v (i+7)) (Nat.le_refl 9)
          (by simpa only [hVJ,hLVJ] using hVcJ.2.2.2.2.2.1)
      have hBVN : backCarry v (L+4) (i+7)=1 :=
        small_nine_back_next (backCarry v (L+4) (i+7)) hVcJ.2.2.2.2.1
          (by simpa only [hVJ,hBVJ,Nat.mul_one] using hVcJ.2.2.2.2.2.2.2.1)
      have hFEquations :
          (a (i+4)=5 ∧ (f (i+5)=5 ∨ f (i+5)=14) ∧
            a (i+6)+10*carry f (i+7)=f (i+6)+5+backCarry f L (i+6)) ∨
          (a (i+4)=14 ∧ f (i+5)=16 ∧
            a (i+6)+10*carry f (i+7)=f (i+6)+7+backCarry f L (i+6)) := by
        rcases hFPhase with hNormal | hSpecial
        · rcases hNormal with ⟨hAH,hFH,hPhase,hDigits⟩
          have hFKRange : f (i+5)=5 ∨ f (i+5)=14 := by
            rcases hDigits with hOldZero | hOldOne
            · exact False.elim ((by decide : (1 : Nat)≠0)
                (hDKOne.symm.trans hOldZero.1))
            · exact hOldOne.2.2
          refine Or.inl ⟨hAH,hFKRange,?_⟩
          rcases hPhase with hLow | hHigh
          · have hFK : f (i+5)=5 :=
              Nat.add_right_cancel
                (show f (i+5)+1=5+1 from by simpa only [hAKSix] using hLow.1)
            simpa only [hJPred,hFK,hLow.2.1,hLow.2.2,Nat.add_zero] using hFMapJ
          · have hFK : f (i+5)=14 := by simpa only [hAKSix] using hHigh.1
            exact small_high_growing_cancel (a (i+6)) (f (i+6))
              (carry f (i+7)) (backCarry f L (i+6)) 5
              (by simpa only [hJPred,hFK,hHigh.2.1,hHigh.2.2] using hFMapJ)
        · rcases hSpecial with ⟨hAH,hFH,hLFK,hBFK,hLFJ,hFKeq,hDigits⟩
          have hFK : f (i+5)=16 := by simpa only [hAKSix] using hFKeq
          exact Or.inr ⟨hAH,hFK,
            small_high_growing_cancel (a (i+6)) (f (i+6))
              (carry f (i+7)) (backCarry f L (i+6)) 7
              (by simpa only [hJPred,hFK,hLFJ,hBFK] using hFMapJ)⟩
      have hANotOne : a (i+6)≠1 := by
        intro hAOne
        rcases hFEquations with hNormal | hSpecial
        · exact small_f_target_one (f (i+6)) (carry f (i+6))
            (carry f (i+7)) (backCarry f L (i+6)) 5
            hFcJ.2.1 hFcJ.2.2.1 hFcJ.2.2.2.2.2.1 (Nat.le_refl 5)
            (by simpa only [hAOne] using hNormal.2.2)
        · exact small_f_target_one (f (i+6)) (carry f (i+6))
            (carry f (i+7)) (backCarry f L (i+6)) 7
            hFcJ.2.1 hFcJ.2.2.1 hFcJ.2.2.2.2.2.1 (by decide)
            (by simpa only [hAOne] using hSpecial.2.2)
      have hAColJ : ScalarColumn (a (i+6)) 0 (carry a (i+7))
          (backCarry a (L+1) (i+6)) (backCarry a (L+1) (i+7)) := by
        simpa only [ScalarColumn,hLAJ] using hAcJ
      have hAM :
          e (i+6)+10*carry a (i+7)=a (i+6)+6+backCarry a (L+1) (i+6) := by
        simpa only [hJPred,hAKSix,hBAK,hLAJ,Nat.add_zero] using hAMapJ
      have hEAPhase :
          (e (i+6)=7 ∧ a (i+6)=10 ∧ carry e (i+7)=0 ∧
            backCarry e (L+2) (i+6)=0 ∧ carry a (i+7)=1 ∧
            backCarry a (L+1) (i+6)=1) ∨
          (e (i+6)=16 ∧ a (i+6)=9 ∧ carry e (i+7)=1 ∧
            backCarry e (L+2) (i+6)=1 ∧ carry a (i+7)=0 ∧
            backCarry a (L+1) (i+6)=1) := by
        rcases hEChoices with hESeven | hESixteen
        · have hEP := small_seven_e_ports (carry e (i+7))
            (backCarry e (L+2) (i+6)) (backCarry e (L+2) (i+7))
            (by simpa only [hESeven] using hEColJ)
          have hAP := small_a_seven_options (a (i+6)) (carry a (i+7))
            (backCarry a (L+1) (i+6)) (backCarry a (L+1) (i+7))
            hAColJ (by simpa only [hESeven] using hAM)
          rcases hAP with hAOne | hATen
          · exact False.elim (hANotOne hAOne.1)
          · exact Or.inl ⟨hESeven,hATen.1,hEP.1,hEP.2,hATen.2.1,hATen.2.2⟩
        · have hEP := small_sixteen_e_ports (carry e (i+7))
            (backCarry e (L+2) (i+6)) (backCarry e (L+2) (i+7))
            (by simpa only [hESixteen] using hEColJ)
          have hAP := small_a_sixteen_ports (a (i+6)) (carry a (i+7))
            (backCarry a (L+1) (i+6)) (backCarry a (L+1) (i+7))
            hAColJ (by simpa only [hESixteen] using hAM)
          exact Or.inr ⟨hESixteen,hAP.1,hEP.1,hEP.2,hAP.2.1,hAP.2.2⟩
      have hABounds : 9≤a (i+6) ∧ a (i+6)≤10 := by
        rcases hEAPhase with hSeven | hSixteen
        · simpa only [hSeven.2.1] using (show (9 : Nat)≤10 ∧ (10 : Nat)≤10 from by decide)
        · simpa only [hSixteen.2.1] using (show (9 : Nat)≤9 ∧ (9 : Nat)≤10 from by decide)
      have hFColJ : ScalarColumn (f (i+6)) (carry f (i+6)) (carry f (i+7))
          (backCarry f L (i+6)) (backCarry f L (i+7)) := hFcJ
      have hFPhaseNew :
          (a (i+4)=5 ∧ (f (i+5)=5 ∨ f (i+5)=14) ∧
            ((f (i+6)+5=a (i+6) ∧ carry f (i+7)=0 ∧ backCarry f L (i+6)=0) ∨
             (f (i+6)=a (i+6)+4 ∧ carry f (i+7)=1 ∧ backCarry f L (i+6)=1))) ∨
          (a (i+4)=14 ∧ f (i+5)=16 ∧
            ((f (i+6)+7=a (i+6) ∧ carry f (i+7)=0 ∧ backCarry f L (i+6)=0) ∨
             (f (i+6)=a (i+6)+2 ∧ carry f (i+7)=1 ∧ backCarry f L (i+6)=1))) := by
        rcases hFEquations with hNormal | hSpecial
        · exact Or.inl ⟨hNormal.1,hNormal.2.1,
            small_f_five_inverse (f (i+6)) (a (i+6)) (carry f (i+6))
              (carry f (i+7)) (backCarry f L (i+6)) (backCarry f L (i+7))
              hFColJ hABounds hNormal.2.2⟩
        · exact Or.inr ⟨hSpecial.1,hSpecial.2.1,
            small_f_seven_inverse (f (i+6)) (a (i+6)) (carry f (i+6))
              (carry f (i+7)) (backCarry f L (i+6)) (backCarry f L (i+7))
              hFColJ hABounds hSpecial.2.2⟩
      have hFJSmall : f (i+6)≤14 :=
        small_f_fourteen_bound (f (i+6)) (a (i+6)) hABounds.2 (by
          rcases hFPhaseNew with hNormal | hSpecial
          · rcases hNormal.2.2 with hLow | hHigh
            · exact Or.inl hLow.1
            · exact Or.inr (Or.inl hHigh.1)
          · rcases hSpecial.2.2 with hLow | hHigh
            · exact Or.inr (Or.inr (Or.inl hLow.1))
            · exact Or.inr (Or.inr (Or.inr hHigh.1)))
      have hNNe : i+7≠L := by
        intro hEq
        have hMirror : L-1-(i+6)=0 :=
          scalar_after_k_reflection L (i+1) hEq
        have hFEighteen : f (i+6)=18 :=
          (hf.2.2.2.1 (i+6) hJRoom).trans (by
            simpa only [hMirror] using hFZero)
        exact (small_sixteen_not_eighteen (f (i+6))
          (Nat.le_trans hFJSmall (by decide))) hFEighteen
      have hNRoom : i+7<L :=
        scalar_after_k_strict L (i+1) hJRoom hNNe
      exact ⟨hRetained,
        ⟨hDKOne,hUKFour,hRKNine,hQKNine,hSKNine,hVKNine,hAKSix,hEKEleven⟩,
        hNRoom,⟨hDJ,hUJ,hRJ,hQJ,hSJ,hVJ⟩,
        ⟨hLDJ,hLUJ,hLRJ,hLQJ,hLSJ,hLVJ⟩,
        ⟨hBDJ,hBUJ,hBRJ,hBQJ,hBSJ,hBVJ⟩,
        ⟨hLDN,hLUN,hLRN,hLQN,hLSN,hLVN⟩,
        ⟨hBDN,hBUN,hBRN,hBQN,hBSN,hBVN⟩,
        hEAPhase,hFPhaseNew,hFJSmall⟩
  · exact False.elim ((by decide : (0 : Nat)≠1) (hSHZero.symm.trans hOne.1))

#print axioms three_growing_zero_following_a9_v_nine_exceptional_matched_next

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalMatchedNext
