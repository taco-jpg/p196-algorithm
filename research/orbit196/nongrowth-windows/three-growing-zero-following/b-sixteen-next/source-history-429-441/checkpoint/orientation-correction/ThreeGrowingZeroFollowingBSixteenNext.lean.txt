import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBGuardedCorrelation

/-!
SOURCE_ONLY_UNCOMPILED. Exact original58 plus D_(i+3)=16.
The whole parent correlation is retained. SAME E_T6 supplies the necessary
successor lower bound before the D/U/R reduction; D/U/R alone are insufficient.
The Q_T9/S_T9 row is excluded. Four correlated rows remain at H=i+4.
H<L is derived through the literal terminal F18 boundary. No guardH is assumed.
Every growing-Q equation retains its actual backCarry q at H.
The low F_H branch derives i+5<L; the high branch retains that boundary.
No finite search, native run, accepted dependency reproof or global196 claim.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenNext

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

private theorem scalar_h_indices (L i : Nat) (h : i+2<L) :
    0<i+3 ∧ 0<i+4 ∧ i+3≤L ∧ i+3<L+1 ∧ i+3<L+2 ∧
    i+4<L+2 ∧ i+4<L+3 ∧ i+4<L+4 ∧
    (i+3)-1=i+2 ∧ (i+4)-1=i+3 := by
  omega

private theorem small_reflected_zero_bound (x b : Nat)
    (hUpper : x+b≤10*0+9) : x≤9 := by
  omega

private theorem small_large_back_one (x b n : Nat)
    (hX : 10≤x) (hBit : b≤1) (hUpper : x+n≤10*b+9) : b=1 := by
  omega

private theorem small_back_below_nine (x b n : Nat)
    (hx : x≤8) (hn : n≤1) (h : 10*b≤x+n) : b=0 := by
  omega

private theorem small_outer_bound (a c x o : Nat)
    (ho : o≤9) (hOuter : a+10*c=x+1) (hColumn : o+10*c=x) :
    a≤10 := by
  omega

private theorem scalar_t_room (L i : Nat)
    (h : i+3≤L) (hne : i+3≠L) : i+3<L := by
  omega

private theorem scalar_a_h_room (L i : Nat)
    (h : i+3<L) : i+4<L+1 := by
  omega

private theorem scalar_boundary_reflection (L i : Nat)
    (h : i+4=L) : L-1-(i+3)=0 := by
  omega

private theorem scalar_h_room (L i : Nat)
    (h : i+3<L) (hne : i+4≠L) : i+4<L := by
  omega

private theorem scalar_i_room (L i : Nat)
    (h : i+4<L) (hne : i+5≠L) : i+5<L := by
  omega

private theorem small_equal_offset (c b : Nat) (h : c=c+b) : b=0 := by
  omega

private theorem admissible_last (a : Nat → Nat) (L : Nat)
    (ha : Admissible (L+1) a) : a L=a 0 := by
  have h := ha.2.2.2.1 L (Nat.lt_succ_self L)
  simpa only [Nat.add_sub_cancel,Nat.sub_self] using h

private theorem small_six_from_ten (x : Nat) (h : 16=x+10) : x=6 := by
  omega

private theorem small_offset_one (n b : Nat) (h : n+1=n+b) : b=1 := by
  omega

private theorem small_same_q_low (x b : Nat) (h : x+9*b=x+9) : b=1 := by
  omega

private theorem small_reflected_one_lower (x b : Nat)
    (hb : b≤1) (h : 10≤x+b) : 9≤x := by
  omega

private theorem small_e_six_forward (x z n b c : Nat)
    (h : ScalarColumn x 0 n b c)
    (hm : z+10*n=x+6+b) : 6≤z := by
  rcases h with ⟨_,_,_,_,_,hlo,_,_,_⟩
  omega

private theorem small_a_sixteen_forward (x y n b c : Nat)
    (h : ScalarColumn x 1 n b c)
    (hm : y+10*(n+1)=x+16+1+b) : 6≤y ∧ y≤16 := by
  rcases h with ⟨_,_,_,hb,_,hlo,hhi,_,_⟩
  omega

private theorem small_e_six_below (x z n b c : Nat)
    (h : ScalarColumn x 0 n b c) (hx : 6≤x) (hz : z≤9)
    (hm : z+10*n=x+6+b) :
    7≤z ∧ z≤9 ∧ x=z+3 := by
  rcases h with ⟨_,_,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem small_e_six_large (x z n b c : Nat)
    (h : ScalarColumn x 0 n b c) (hx : x≤16) (hz : 14≤z)
    (hm : z+10*n=x+6+b) :
    (z=14 ∧ x=8) ∨ (z=15 ∧ x=9) ∨ (z=16 ∧ x=9) := by
  rcases h with ⟨_,_,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem small_double_back_minimum (x y n b : Nat)
    (hx : 9≤x) (hy : 9≤y) (hn : n≤1) (hb : b≤1)
    (hlo : 10*n≤x+1) (hhi : x+1≤10*n+9)
    (hm : y+10*(n+1)=2*x+1+b) : 14≤x := by
  omega

private theorem small_mid_e_range (x y : Nat)
    (hx : 7≤x ∧ x≤9) (h : y=x+3) : 8≤y ∧ y≤12 := by
  omega

private theorem small_not_sixteen (x : Nat) (h : x≤10) (hx : x=16) : False := by
  omega

private theorem small_a_sixteen_inverse (x y n b c : Nat)
    (h : ScalarColumn x 1 n b c) (hy : 8≤y ∧ y≤12)
    (hm : y+10*(n+1)=x+16+1+b) :
    (x+7=y ∧ n=0 ∧ b=0) ∨ (x=y+2 ∧ n=1 ∧ b=1) := by
  rcases h with ⟨hx,_,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem small_f_t_seven (x : Nat) (h : 16=x+9) : x=7 := by
  omega

private theorem small_f_eighteen_sixteen (x n b c : Nat)
    (h : ScalarColumn x 1 n b c)
    (hm : 16+10*(n+1)=x+18+1+b) :
    (x=7 ∧ n=0 ∧ b=0) ∨ (x=16 ∧ n=1 ∧ b=1) := by
  rcases h with ⟨hx,_,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem small_outer_sixteen (x n : Nat)
    (hx : x≤10) (h : x+10*n=16+1) : x=7 := by
  omega

private theorem small_a_not_seven (x y : Nat)
    (hy : 8≤y ∧ y≤12)
    (h : (x+7=y ∧ True) ∨ (x=y+2 ∧ True)) (hx : x=7) : False := by
  rcases h with h | h <;> omega

private theorem small_f_normalize_seven (a n f b : Nat)
    (h : a+10*(n+1)=f+16+1+b) : a+10*n=f+7+b := by
  omega

private theorem small_f_seven_minimum (x a l n b c : Nat)
    (h : ScalarColumn x l n b c)
    (hm : a+10*n=x+7+b) : 6≤a := by
  rcases h with ⟨_,hl,_,_,_,hlo,_,_,_⟩
  omega

private theorem small_a_large_choice (x y : Nat)
    (hy : y≤12) (hx : 6≤x)
    (h : (x+7=y ∧ True) ∨ (x=y+2 ∧ True)) : x=y+2 := by
  rcases h with h | h <;> omega

private theorem small_a_ten_fourteen (x y : Nat)
    (hy : 8≤y ∧ y≤12) (h : x=y+2) : 10≤x ∧ x≤14 := by
  omega

private theorem small_f_seven_inverse (x a l n b c : Nat)
    (h : ScalarColumn x l n b c) (ha : 10≤a ∧ a≤14)
    (hm : a+10*n=x+7+b) :
    (x+7=a ∧ n=0 ∧ b=0) ∨ (x=a+2 ∧ n=1 ∧ b=1) := by
  rcases h with ⟨hx,hl,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem small_six_to_small (x y n b : Nat)
    (hx : 6≤x ∧ x≤9) (hy : y≤9) (hn : n≤1) (hb : b≤1)
    (hlo : 10*n≤x+1) (hhi : x+1≤10*n+9)
    (hm : y+10*n=2*x+1+b) : x=9 ∧ y=9 := by
  omega

private theorem small_nine_zero_back_r (x n b : Nat)
    (hn : n≤1) (hb : b≤1) (hhi : 9+1≤10*n+9)
    (hm : x+10*n=2*9+1+b) : x=9 ∨ x=10 := by
  omega

private theorem small_r_nine_ten_q (r q n b : Nat)
    (hr : r=9 ∨ r=10) (hq : 9≤q) (hb : b≤1)
    (hlo : 10*n≤r) (hhi : r≤10*n+9)
    (hm : q+10*(n+1)=2*r+b) : r=9 ∧ q=9 := by
  rcases hr with hr | hr <;> omega

private theorem small_q_nine_s_zero (s n : Nat)
    (hn : n≤1) (hhi : 9+1≤10*n+9)
    (hm : s+10*(n+1)=9+9+1+1) : s=0 := by
  omega

private theorem small_zero_reflected_one (b : Nat)
    (hb : b≤1) (h : 10≤0+b) : False := by
  omega

private theorem small_zero_to_large_v (v n b c : Nat)
    (hn : 10*n≤0+1) (hb : b≤1) (hc : c≤1)
    (hm : v+10*n=2*0+1+b) (hr : 10≤v+c) : False := by
  omega

private theorem small_r_upper_u (u r n b : Nat)
    (hr : r≤9) (hn : n≤1)
    (hm : r+10*(n+1)=2*u+1+b) : u≤14 := by
  omega

private theorem small_r_lower_u (u r n b : Nat)
    (hu : 9≤u) (hr : 9≤r) (hb : b≤1)
    (hhi : u+1≤10*n+9)
    (hm : r+10*(n+1)=2*u+1+b) : 14≤u := by
  omega

private theorem small_mid_d_nine (d u n b : Nat)
    (hd : 7≤d ∧ d≤9) (hu : u≤14) (hn : n≤1) (hb : b≤1)
    (hlo : 10*n≤d+1) (hhi : d+1≤10*n+9)
    (hm : u+10*n=2*d+1+b) : d=9 ∧ (u=9 ∨ u=10) := by
  omega

private theorem small_mid_d_seven_eight (d u n b : Nat)
    (hd : 7≤d ∧ d≤9) (hu : 14≤u) (hn : n≤1) (hb : b≤1)
    (hlo : 10*n≤d+1) (hhi : d+1≤10*n+9)
    (hm : u+10*n=2*d+1+b) : d=7 ∨ d=8 := by
  omega

private theorem small_nine_ten_r_small (u r n b : Nat)
    (hu : u=9 ∨ u=10) (hb : b≤1) (hhi : u+1≤10*n+9)
    (hm : r+10*(n+1)=2*u+1+b) : r≤2 := by
  rcases hu with hu | hu <;> omega

private theorem small_r_two_q_five (r q n b : Nat)
    (hr : r≤2) (hb : b≤1) (hlo : 10*n≤r)
    (hm : q+10*n=2*r+b) : q≤5 := by
  omega

private theorem small_q_five_low (q n : Nat)
    (hq : q≤5) (hlo : 10*n≤q+1) : n=0 := by
  omega

private theorem small_q_ten_s (q s : Nat)
    (hm : s+10*(0+1)=q+10+1+0) : s=q+1 := by
  omega

private theorem small_q_fourteen_bounds (q s n b c : Nat)
    (h : ScalarColumn q 1 n b c)
    (hm : s+10*(n+1)=q+14+1+b) : 4≤s ∧ s≤14 := by
  rcases h with ⟨hq,_,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem small_large_d_sixteen (d u n b : Nat)
    (hd : 14≤d ∧ d≤16) (hu : 14≤u) (hn : n≤1) (hb : b≤1)
    (hlo : 10*n≤d+1) (hhi : d+1≤10*n+9)
    (hm : u+10*(n+1)=2*d+1+b) : d=16 ∧ u=14 := by
  omega

private theorem small_fourteen_r (r n b : Nat)
    (hn : n≤1) (hb : b≤1) (hhi : 14+1≤10*n+9)
    (hm : r+10*(n+1)=2*14+1+b) : r=9 ∨ r=10 := by
  omega

private theorem small_r_nine_ten_q_choices (r q n b : Nat)
    (hr : r=9 ∨ r=10) (hb : b≤1)
    (hlo : 10*n≤r) (hhi : r≤10*n+9)
    (hm : q+10*(n+1)=2*r+b) : q=0 ∨ q=1 ∨ q=8 ∨ q=9 := by
  rcases hr with hr | hr <;> omega

private theorem small_q_fifteen_choices (q s n b c : Nat)
    (h : ScalarColumn q 1 n b c) (hq : q=0 ∨ q=1 ∨ q=8 ∨ q=9)
    (hm : s+10*(n+1)=q+15+1+b) : s=5 ∨ s=6 ∨ s=7 ∨ s=14 := by
  rcases h with ⟨_,_,hn,hb,hc,hlo,hhi,hrlo,hrhi⟩
  rcases hq with hq | hq | hq | hq <;> omega

theorem three_growing_zero_following_b_sixteen_next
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
    (hDSixteen : d (i+3)=16) :
    (a (i+3)=d (i+3) ∧
    ((f (i+2)=9 ∧ backCarry f L (i+2)=0 ∧ carry f (i+3)=0 ∧
      i+3<L ∧ d (i+3)=f (i+3)+9 ∧
      (f (i+3)=6 ∨ f (i+3)=7 ∨ f (i+3)=8) ∧
      carry f (i+4)=0 ∧ i+4<L) ∨
     (f (i+2)=18 ∧ backCarry f L (i+2)=1 ∧ carry f (i+3)=1)) ∧
    (carry s (i+2)=1 ∧ carry s (i+3)=1 ∧
      backCarry s (L+4) (i+1)=1 ∧ backCarry s (L+4) (i+2)=1 ∧
      v (i+2)=3+backCarry s (L+4) (i+3) ∧ 3≤v (i+2) ∧ v (i+2)≤4 ∧
      carry v (i+2)=0 ∧ carry v (i+3)=0 ∧
      backCarry v (L+4) (i+1)=0 ∧ backCarry v (L+4) (i+2)=0) ∧
    (carry d (i+3)=0 ∧ carry u (i+3)=0 ∧ carry r (i+3)=0 ∧ carry q (i+3)=1 ∧
      backCarry d (L+3) (i+3)=1 ∧ backCarry u (L+3) (i+3)=1 ∧
      backCarry r (L+3) (i+3)=0 ∧ backCarry q (L+3) (i+2)=1) ∧
    ((d (i+3)=15 ∨ d (i+3)=16 ∨ d (i+3)=17) ∧
      carry d (i+4)=1 ∧ carry u (i+4)=1 ∧ carry r (i+4)=0 ∧
      u (i+3)+20=2*d (i+3)+backCarry d (L+3) (i+4) ∧
      r (i+3)+20=2*u (i+3)+backCarry u (L+3) (i+4) ∧
      q (i+3)=2*r (i+3)+backCarry r (L+3) (i+4) ∧
      backCarry q (L+3) (i+3)=carry q (i+4) ∧
      s (i+3)+9*carry q (i+4)=q (i+3)+9 ∧
      (q (i+3)=9 → backCarry q (L+3) (i+4)=1)) ∧
    ((d (i+3)=15 ∧ u (i+3)=10 ∧
      ((r (i+3)=0 ∧ ((q (i+3)=0 ∧ s (i+3)=9) ∨ (q (i+3)=1 ∧ s (i+3)=10))) ∨
       (r (i+3)=1 ∧ q (i+3)=2 ∧ s (i+3)=11))) ∨
     (d (i+3)=15 ∧ u (i+3)=11 ∧
      ((r (i+3)=2 ∧ q (i+3)=5 ∧ s (i+3)=14) ∨
       (r (i+3)=3 ∧ ((q (i+3)=6 ∧ s (i+3)=15) ∨ (q (i+3)=7 ∧ s (i+3)=16))))) ∨
     (d (i+3)=16 ∧ u (i+3)=12 ∧
      ((r (i+3)=4 ∧ q (i+3)=9 ∧ s (i+3)=9) ∨
       (r (i+3)=5 ∧ ((q (i+3)=10 ∧ s (i+3)=10) ∨ (q (i+3)=11 ∧ s (i+3)=11))))) ∨
     (d (i+3)=16 ∧ u (i+3)=13 ∧ r (i+3)=7 ∧
      ((q (i+3)=14 ∧ s (i+3)=14) ∨ (q (i+3)=15 ∧ s (i+3)=15))) ∨
     (d (i+3)=17 ∧ u (i+3)=14 ∧ r (i+3)=8 ∧ q (i+3)=16 ∧ s (i+3)=16)) ∧
    (carry s (i+4)=1 ∧
    v (i+3)+10*(1+backCarry s (L+4) (i+3))=2*s (i+3)+1+backCarry s (L+4) (i+4) ∧
    ((s (i+3)=9 ∧ backCarry s (L+4) (i+3)=0 ∧ backCarry s (L+4) (i+4)=0 ∧
      v (i+3)=9 ∧ carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=1 ∧
      backCarry v (L+4) (i+4)=1) ∨
     (s (i+3)=9 ∧ backCarry s (L+4) (i+3)=1 ∧ backCarry s (L+4) (i+4)=1 ∧
      v (i+3)=0 ∧ carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=0) ∨
     ((s (i+3)=10 ∨ s (i+3)=11) ∧ backCarry s (L+4) (i+3)=1 ∧
      1≤v (i+3) ∧ v (i+3)≤4 ∧ carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=0) ∨
     (s (i+3)=14 ∧ backCarry s (L+4) (i+3)=1 ∧
      v (i+3)=9+backCarry s (L+4) (i+4) ∧
      carry v (i+4)=backCarry s (L+4) (i+4) ∧ backCarry v (L+4) (i+3)=1 ∧
      (backCarry s (L+4) (i+4)=0 → backCarry v (L+4) (i+4)=1)) ∨
     ((s (i+3)=15 ∨ s (i+3)=16) ∧ backCarry s (L+4) (i+3)=1 ∧
      11≤v (i+3) ∧ v (i+3)≤14 ∧ carry v (i+4)=1 ∧ backCarry v (L+4) (i+3)=1)))) ∧

    i+4<L ∧
    (a (i+3)=16 ∧ e (i+3)=6) ∧
    ((f (i+3)=7 ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
     (f (i+3)=16 ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1)) ∧
    a (i+4)=e (i+4)+2 ∧
    ((f (i+4)+7=a (i+4) ∧ carry f (i+5)=0 ∧ backCarry f L (i+4)=0 ∧ i+5<L) ∨
     (f (i+4)=a (i+4)+2 ∧ carry f (i+5)=1 ∧ backCarry f L (i+4)=1)) ∧
    (carry a (i+4)=1 ∧ carry e (i+4)=0 ∧
     carry d (i+4)=1 ∧ carry u (i+4)=1 ∧ carry r (i+4)=0 ∧
     carry q (i+4)=1 ∧ carry s (i+4)=1) ∧
    ((u (i+3)=12 ∧ r (i+3)=5 ∧ q (i+3)=10 ∧ s (i+3)=10 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧
      d (i+4)=9 ∧ e (i+4)=12 ∧
      (u (i+4)=9 ∨ u (i+4)=10) ∧ r (i+4)≤2 ∧ q (i+4)≤5 ∧
      s (i+4)=q (i+4)+1) ∨
     (u (i+3)=12 ∧ r (i+3)=5 ∧ q (i+3)=11 ∧ s (i+3)=11 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=1 ∧
      ((d (i+4)=7 ∧ e (i+4)=10) ∨ (d (i+4)=8 ∧ e (i+4)=11))) ∨
     (u (i+3)=13 ∧ r (i+3)=7 ∧ q (i+3)=14 ∧ s (i+3)=14 ∧
      backCarry d (L+3) (i+4)=1 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧
      ((d (i+4)=14 ∧ e (i+4)=8) ∨
       ((d (i+4)=15 ∨ d (i+4)=16) ∧ e (i+4)=9)) ∧
      9≤u (i+4) ∧ u (i+4)≤14 ∧ r (i+4)≤9 ∧
      4≤s (i+4) ∧ s (i+4)≤14) ∨
     (u (i+3)=13 ∧ r (i+3)=7 ∧ q (i+3)=15 ∧ s (i+3)=15 ∧
      backCarry d (L+3) (i+4)=1 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=1 ∧
      d (i+4)=16 ∧ e (i+4)=9 ∧ u (i+4)=14 ∧
      (r (i+4)=9 ∨ r (i+4)=10) ∧
      (q (i+4)=0 ∨ q (i+4)=1 ∨ q (i+4)=8 ∨ q (i+4)=9) ∧
      (s (i+4)=5 ∨ s (i+4)=6 ∨ s (i+4)=7 ∨ s (i+4)=14))) ∧
    s (i+4)+10*(carry q (i+5)+1)=
      q (i+4)+q (i+3)+1+backCarry q (L+3) (i+4) := by

  have hParent :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBGuardedCorrelation.three_growing_zero_following_b_guarded_correlation
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
      u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      hQPrev hFutureLow hFutureBack hResidue
      v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue
      hQEleven hFollowingGuard
  have hParentFull := hParent
  rcases hParent with ⟨hAD,hFBridge,hSVIn,hIn,hMaps,hRows,hSVOut⟩
  have hTarget :
      (u (i+3)=12 ∧
        ((r (i+3)=4 ∧ q (i+3)=9 ∧ s (i+3)=9) ∨
         (r (i+3)=5 ∧ ((q (i+3)=10 ∧ s (i+3)=10) ∨
                        (q (i+3)=11 ∧ s (i+3)=11))))) ∨
      (u (i+3)=13 ∧ r (i+3)=7 ∧
        ((q (i+3)=14 ∧ s (i+3)=14) ∨ (q (i+3)=15 ∧ s (i+3)=15))) := by
    rcases hRows with h15a | h15b | h16a | h16b | h17
    · exact False.elim ((by decide : (16 : Nat)≠15) (hDSixteen.symm.trans h15a.1))
    · exact False.elim ((by decide : (16 : Nat)≠15) (hDSixteen.symm.trans h15b.1))
    · exact Or.inl h16a.2
    · exact Or.inr h16b.2
    · exact False.elim ((by decide : (16 : Nat)≠17) (hDSixteen.symm.trans h17.1))
  have hUCase : u (i+3)=12 ∨ u (i+3)=13 := by
    rcases hTarget with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hSTQT : s (i+3)=q (i+3) := by
    rcases hTarget with h12 | h13
    · rcases h12.2 with h4 | h5
      · exact h4.2.2.trans h4.2.1.symm
      · rcases h5.2 with h10 | h11
        · exact h10.2.trans h10.1.symm
        · exact h11.2.trans h11.1.symm
    · rcases h13.2.2 with h14 | h15
      · exact h14.2.trans h14.1.symm
      · exact h15.2.trans h15.1.symm
  have hAT : a (i+3)=16 := hAD.trans hDSixteen
  have hInverse :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingSuccessorInverse.three_growing_zero_following_successor_inverse_ports
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
      u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      hQPrev hFutureLow hFutureBack hResidue
  have hGrowT : e (i+3)=6 ∧ carry a (i+4)=1 ∧ carry e (i+4)=0 := by
    rcases hInverse.2.2 with hNine | hLarge
    · exact False.elim ((by decide : (16 : Nat)≠9)
        (hDSixteen.symm.trans hNine.2.2.1))
    · exact ⟨small_six_from_ten (e (i+3))
        (by simpa only [hAT] using hLarge.2.2.1.symm),
        hLarge.2.2.2.2.1,hLarge.2.2.2.2.2⟩
  rcases hGrowT with ⟨hET,hLAH,hLEH⟩
  have hRoomK : i+2<L :=
    (P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRoom.three_growing_nine_small_following_low_carries_and_room
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall).2.2
  rcases scalar_h_indices L i hRoomK with
    ⟨hTPos,hHPos,hTLe,hATRoom,hETRoom,hEHRoom,hDHR,hSHR,hTPred,hHPred⟩
  have hAcT := column_constraints a (L+1) (i+3) ha hATRoom
  have hEcT := column_constraints e (L+2) (i+3) he hETRoom
  have hBAT : backCarry a (L+1) (i+3)=1 :=
    small_large_back_one (a (i+3)) (backCarry a (L+1) (i+3))
      (backCarry a (L+1) (i+4))
      (by simpa only [hAT] using (by decide : (10 : Nat)≤16))
      hAcT.2.2.2.1 hAcT.2.2.2.2.2.2.2.2
  have hBET : backCarry e (L+2) (i+3)=0 :=
    small_back_below_nine (e (i+3)) (backCarry e (L+2) (i+3))
      (backCarry e (L+2) (i+4))
      (by simpa only [hET] using (by decide : (6 : Nat)≤8))
      hEcT.2.2.2.2.1 hEcT.2.2.2.2.2.2.2.1
  have hAOuter : a 0+10*carry f 1=f 0+1 := by
    have h := next_column_overflow_outer f L hf.1 hFG
    rw [hFA 0 hf.1] at h
    exact h
  have hFZero : carry f 0=0 := rfl
  have hAZeroBound : a 0≤10 :=
    small_outer_bound (a 0) (carry f 1) (f 0) (output f 0)
      (output_bounded f 0) hAOuter
      (by simpa only [hFZero,Nat.add_zero] using (column_equation f 0))
  have hALast : a L=a 0 := admissible_last a L ha
  have hTNe : i+3≠L := by
    intro hEq
    have hALastSixteen : a L=16 := by simpa only [hEq] using hAT
    exact small_not_sixteen (a 0) hAZeroBound (hALast.symm.trans hALastSixteen)
  have hTRoom : i+3<L := scalar_t_room L i hTLe hTNe
  have hAHR : i+4<L+1 := scalar_a_h_room L i hTRoom
  have hAcH := column_constraints a (L+1) (i+4) ha hAHR
  have hEcH := column_constraints e (L+2) (i+4) he hEHRoom
  have hDcH := column_constraints d (L+3) (i+4) hd hDHR
  have hUcH := column_constraints u (L+3) (i+4) hu hDHR
  have hRcH := column_constraints r (L+3) (i+4) hr hDHR
  have hQcH := column_constraints q (L+3) (i+4) hq hDHR
  have hScH := column_constraints s (L+4) (i+4) hs hSHR
  have hVcH := column_constraints v (L+4) (i+4) hv hSHR
  rcases hMaps with
    ⟨_hDRange,hLDH,hLUH,hLRH,hDUt,hURt,hRQt,hBQt,hQSt,hNineQt⟩
  rcases hSVOut with ⟨hLSH,hSVt,hSVcases⟩
  have hLQH : carry q (i+4)=1 :=
    small_same_q_low (q (i+3)) (carry q (i+4))
      (by simpa only [hSTQT] using hQSt)
  have hBQT : backCarry q (L+3) (i+3)=1 := hBQt.trans hLQH
  have hAMapH : e (i+4)+10*(carry a (i+5)+1)=
      a (i+4)+16+1+backCarry a (L+1) (i+4) := by
    have h := growing_balance a (L+1) (i+4) ha hHPos hAHR hAG
    rw [hAE (i+4) hAHR] at h
    simpa only [hHPred,hAT,hLAH,hBAT,Nat.add_assoc] using h
  have hEBounds : 6≤e (i+4) ∧ e (i+4)≤16 :=
    small_a_sixteen_forward (a (i+4)) (e (i+4))
      (carry a (i+5)) (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
      (by simpa only [hLAH] using hAcH) hAMapH
  have hEMapH : d (i+4)+10*carry e (i+5)=
      e (i+4)+6+backCarry e (L+2) (i+4) := by
    have h := growing_balance e (L+2) (i+4) he hHPos hEHRoom hEG
    rw [hED (i+4) hEHRoom] at h
    simpa only [hHPred,hET,hLEH,hBET,Nat.add_zero,Nat.add_assoc] using h
  have hDAtLeastSix : 6≤d (i+4) :=
    small_e_six_forward (e (i+4)) (d (i+4)) (carry e (i+5))
      (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
      (by simpa only [hLEH] using hEcH) hEMapH
  have hDMapH : u (i+4)+10*(carry d (i+5)+backCarry d (L+3) (i+4))=
      2*d (i+4)+1+backCarry d (L+3) (i+5) := by
    have h := nongrowing_balance d (L+3) (i+4) hd hDHR hDNG
    rw [hDU (i+4) hDHR] at h
    simpa only [hLDH,Nat.add_assoc] using h
  have hUMapH : r (i+4)+10*(carry u (i+5)+backCarry u (L+3) (i+4))=
      2*u (i+4)+1+backCarry u (L+3) (i+5) := by
    have h := nongrowing_balance u (L+3) (i+4) hu hDHR hUNG
    rw [hUR (i+4) hDHR] at h
    simpa only [hLUH,Nat.add_assoc] using h
  have hRMapH : q (i+4)+10*(carry r (i+5)+backCarry r (L+3) (i+4))=
      2*r (i+4)+backCarry r (L+3) (i+5) := by
    have h := nongrowing_balance r (L+3) (i+4) hr hDHR hRNG
    rw [hRQ (i+4) hDHR] at h
    simpa only [hLRH,Nat.add_zero,Nat.add_assoc] using h
  have hQMapH : s (i+4)+10*(carry q (i+5)+1)=
      q (i+4)+q (i+3)+1+backCarry q (L+3) (i+4) := by
    have h := growing_balance q (L+3) (i+4) hq hHPos hDHR hQG
    rw [hQS (i+4) hDHR] at h
    simpa only [hHPred,hBQT,hLQH,Nat.add_assoc] using h
  have hSMapH : v (i+4)+10*(carry s (i+5)+backCarry s (L+4) (i+4))=
      2*s (i+4)+1+backCarry s (L+4) (i+5) := by
    have h := nongrowing_balance s (L+4) (i+4) hs hSHR hSNG
    rw [hSV (i+4) hSHR] at h
    simpa only [hLSH,Nat.add_assoc] using h
  have hSmallH : u (i+3)=12 →
      backCarry d (L+3) (i+4)=0 ∧
      7≤d (i+4) ∧ d (i+4)≤9 ∧ e (i+4)=d (i+4)+3 := by
    intro hUT
    have hBDH : backCarry d (L+3) (i+4)=0 :=
      small_equal_offset 32 (backCarry d (L+3) (i+4))
        (by simpa only [hUT,hDSixteen] using hDUt)
    have hDUpper : d (i+4)≤9 :=
      small_reflected_zero_bound (d (i+4)) (backCarry d (L+3) (i+5))
        (by simpa only [hBDH] using hDcH.2.2.2.2.2.2.2.2)
    exact ⟨hBDH,small_e_six_below (e (i+4)) (d (i+4))
      (carry e (i+5)) (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
      (by simpa only [hLEH] using hEcH) hEBounds.1 hDUpper hEMapH⟩
  have hLargeH : u (i+3)=13 → r (i+3)=7 →
      backCarry d (L+3) (i+4)=1 ∧ backCarry u (L+3) (i+4)=1 ∧
      ((d (i+4)=14 ∧ e (i+4)=8) ∨
       (d (i+4)=15 ∧ e (i+4)=9) ∨ (d (i+4)=16 ∧ e (i+4)=9)) := by
    intro hUT hRT
    have hBDH : backCarry d (L+3) (i+4)=1 :=
      small_offset_one 32 (backCarry d (L+3) (i+4))
        (by simpa only [hUT,hDSixteen] using hDUt)
    have hBUH : backCarry u (L+3) (i+4)=1 :=
      small_offset_one 26 (backCarry u (L+3) (i+4))
        (by simpa only [hRT,hUT] using hURt)
    have hDLower : 9≤d (i+4) :=
      small_reflected_one_lower (d (i+4)) (backCarry d (L+3) (i+5))
        hDcH.2.2.2.2.1
        (by simpa only [hBDH] using hDcH.2.2.2.2.2.2.2.1)
    have hULower : 9≤u (i+4) :=
      small_reflected_one_lower (u (i+4)) (backCarry u (L+3) (i+5))
        hUcH.2.2.2.2.1
        (by simpa only [hBUH] using hUcH.2.2.2.2.2.2.2.1)
    have hDFourteen : 14≤d (i+4) :=
      small_double_back_minimum (d (i+4)) (u (i+4))
        (carry d (i+5)) (backCarry d (L+3) (i+5))
        hDLower hULower hDcH.2.2.1 hDcH.2.2.2.2.1
        (by simpa only [hLDH] using hDcH.2.2.2.2.2.1)
        (by simpa only [hLDH] using hDcH.2.2.2.2.2.2.1)
        (by simpa only [hBDH] using hDMapH)
    exact ⟨hBDH,hBUH,small_e_six_large (e (i+4)) (d (i+4))
      (carry e (i+5)) (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
      (by simpa only [hLEH] using hEcH) hEBounds.2 hDFourteen hEMapH⟩
  have hERange : 8≤e (i+4) ∧ e (i+4)≤12 := by
    rcases hTarget with h12 | h13
    · rcases hSmallH h12.1 with ⟨_,hLo,hHi,hEq⟩
      exact small_mid_e_range (d (i+4)) (e (i+4)) ⟨hLo,hHi⟩ hEq
    · rcases (hLargeH h13.1 h13.2.1).2.2 with h14 | h15 | h16
      · simpa only [h14.2] using (by decide : (8 : Nat)≤8 ∧ 8≤12)
      · simpa only [h15.2] using (by decide : (8 : Nat)≤9 ∧ 9≤12)
      · simpa only [h16.2] using (by decide : (8 : Nat)≤9 ∧ 9≤12)
  have hAChoices := small_a_sixteen_inverse (a (i+4)) (e (i+4))
      (carry a (i+5)) (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
      (by simpa only [hLAH] using hAcH) hERange hAMapH
  have hAChoiceEq : (a (i+4)+7=e (i+4) ∧ True) ∨
      (a (i+4)=e (i+4)+2 ∧ True) := by
    rcases hAChoices with h | h
    · exact Or.inl ⟨h.1,True.intro⟩
    · exact Or.inr ⟨h.1,True.intro⟩
  have hFcT := column_constraints f L (i+3) hf hTRoom
  have hFMapT := growing_balance f L (i+3) hf hTPos hTRoom hFG
  rw [hFA (i+3) hTRoom] at hFMapT
  have hFPhases :
      (f (i+3)=7 ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
      (f (i+3)=16 ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1) := by
    rcases hFBridge with hNine | hEighteen
    · rcases hNine with ⟨_hFK,_hBFK,_hLFT,_hRoomT,hFPlus,_hFCases,hLFH,_hRoomH⟩
      have hFT : f (i+3)=7 :=
        small_f_t_seven (f (i+3)) (by simpa only [hDSixteen] using hFPlus)
      have hBFT : backCarry f L (i+3)=0 :=
        small_back_below_nine (f (i+3)) (backCarry f L (i+3))
          (backCarry f L (i+4))
          (by simpa only [hFT] using (by decide : (7 : Nat)≤8))
          hFcT.2.2.2.2.1 hFcT.2.2.2.2.2.2.2.1
      exact Or.inl ⟨hFT,hLFH,hBFT⟩
    · rcases hEighteen with ⟨hFK,hBFK,hLFT⟩
      exact small_f_eighteen_sixteen (f (i+3))
        (carry f (i+4)) (backCarry f L (i+3)) (backCarry f L (i+4))
        (by simpa only [hLFT] using hFcT)
        (by simpa only [hTPred,hAT,hFK,hBFK,hLFT,Nat.add_assoc] using hFMapT)
  have hHNe : i+4≠L := by
    intro hEq
    have hAHZero : a (i+4)=a 0 := by simpa only [hEq] using hALast
    have hFTSixteen : f (i+3)=16 := by
      rcases hFPhases with hSeven | hSixteen
      · have hEndZero : carry f L=0 := by simpa only [hEq] using hSeven.2.1
        exact False.elim (Nat.one_ne_zero (hFG.symm.trans hEndZero))
      · exact hSixteen.1
    have hReflect := hf.2.2.2.1 (i+3) hTRoom
    rw [scalar_boundary_reflection L i hEq] at hReflect
    have hFZeroSixteen : f 0=16 := hReflect.symm.trans hFTSixteen
    have hAZeroSeven : a 0=7 :=
      small_outer_sixteen (a 0) (carry f 1) hAZeroBound
        (by simpa only [hFZeroSixteen] using hAOuter)
    exact small_a_not_seven (a (i+4)) (e (i+4))
      hERange hAChoiceEq (hAHZero.trans hAZeroSeven)
  have hHRoom : i+4<L := scalar_h_room L i hTRoom hHNe
  have hFcH := column_constraints f L (i+4) hf hHRoom
  have hFMapH : a (i+4)+10*carry f (i+5)=
      f (i+4)+7+backCarry f L (i+4) := by
    have h := growing_balance f L (i+4) hf hHPos hHRoom hFG
    rw [hFA (i+4) hHRoom] at h
    rcases hFPhases with hSeven | hSixteen
    · rcases hSeven with ⟨hFT,hLFH,hBFT⟩
      simpa only [hHPred,hFT,hLFH,hBFT,Nat.add_zero,Nat.add_assoc] using h
    · rcases hSixteen with ⟨hFT,hLFH,hBFT⟩
      exact small_f_normalize_seven (a (i+4)) (carry f (i+5))
        (f (i+4)) (backCarry f L (i+4))
        (by simpa only [hHPred,hFT,hLFH,hBFT,Nat.add_assoc] using h)
  have hAMinimum : 6≤a (i+4) :=
    small_f_seven_minimum (f (i+4)) (a (i+4)) (carry f (i+4))
      (carry f (i+5)) (backCarry f L (i+4)) (backCarry f L (i+5))
      hFcH hFMapH
  have hAH : a (i+4)=e (i+4)+2 :=
    small_a_large_choice (a (i+4)) (e (i+4)) hERange.2 hAMinimum hAChoiceEq
  have hABounds : 10≤a (i+4) ∧ a (i+4)≤14 :=
    small_a_ten_fourteen (a (i+4)) (e (i+4)) hERange hAH
  have hFNext := small_f_seven_inverse (f (i+4)) (a (i+4)) (carry f (i+4))
      (carry f (i+5)) (backCarry f L (i+4)) (backCarry f L (i+5))
      hFcH hABounds hFMapH
  have hFOutput :
      (f (i+4)+7=a (i+4) ∧ carry f (i+5)=0 ∧ backCarry f L (i+4)=0 ∧ i+5<L) ∨
      (f (i+4)=a (i+4)+2 ∧ carry f (i+5)=1 ∧ backCarry f L (i+4)=1) := by
    rcases hFNext with hLow | hHigh
    · have hKNe : i+5≠L := by
        intro hEq
        have hEndZero : carry f L=0 := by simpa only [hEq] using hLow.2.1
        exact Nat.one_ne_zero (hFG.symm.trans hEndZero)
      exact Or.inl ⟨hLow.1,hLow.2.1,hLow.2.2,scalar_i_room L i hHRoom hKNe⟩
    · exact Or.inr hHigh

  have hRowsH : ((u (i+3)=12 ∧ r (i+3)=5 ∧ q (i+3)=10 ∧ s (i+3)=10 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧
      d (i+4)=9 ∧ e (i+4)=12 ∧
      (u (i+4)=9 ∨ u (i+4)=10) ∧ r (i+4)≤2 ∧ q (i+4)≤5 ∧
      s (i+4)=q (i+4)+1) ∨
     (u (i+3)=12 ∧ r (i+3)=5 ∧ q (i+3)=11 ∧ s (i+3)=11 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=1 ∧
      ((d (i+4)=7 ∧ e (i+4)=10) ∨ (d (i+4)=8 ∧ e (i+4)=11))) ∨
     (u (i+3)=13 ∧ r (i+3)=7 ∧ q (i+3)=14 ∧ s (i+3)=14 ∧
      backCarry d (L+3) (i+4)=1 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧
      ((d (i+4)=14 ∧ e (i+4)=8) ∨
       ((d (i+4)=15 ∨ d (i+4)=16) ∧ e (i+4)=9)) ∧
      9≤u (i+4) ∧ u (i+4)≤14 ∧ r (i+4)≤9 ∧
      4≤s (i+4) ∧ s (i+4)≤14) ∨
     (u (i+3)=13 ∧ r (i+3)=7 ∧ q (i+3)=15 ∧ s (i+3)=15 ∧
      backCarry d (L+3) (i+4)=1 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=1 ∧
      d (i+4)=16 ∧ e (i+4)=9 ∧ u (i+4)=14 ∧
      (r (i+4)=9 ∨ r (i+4)=10) ∧
      (q (i+4)=0 ∨ q (i+4)=1 ∨ q (i+4)=8 ∨ q (i+4)=9) ∧
      (s (i+4)=5 ∨ s (i+4)=6 ∨ s (i+4)=7 ∨ s (i+4)=14))) := by
    rcases hTarget with h12 | h13
    · rcases h12 with ⟨hUT,hCases⟩
      rcases hSmallH hUT with ⟨hBDH,hDLow,hDHigh,hEEqual⟩
      rcases hCases with h4 | h5
      · rcases h4 with ⟨hRT,hQT,hST⟩
        have hBUH : backCarry u (L+3) (i+4)=0 :=
          small_equal_offset 24 (backCarry u (L+3) (i+4))
            (by simpa only [hRT,hUT] using hURt)
        have hBRH : backCarry r (L+3) (i+4)=1 :=
          small_offset_one 8 (backCarry r (L+3) (i+4))
            (by simpa only [hQT,hRT] using hRQt)
        have hBQH : backCarry q (L+3) (i+4)=1 := hNineQt hQT
        have hUUpper : u (i+4)≤9 :=
          small_reflected_zero_bound (u (i+4)) (backCarry u (L+3) (i+5))
            (by simpa only [hBUH] using hUcH.2.2.2.2.2.2.2.2)
        rcases small_six_to_small (d (i+4)) (u (i+4)) (carry d (i+5))
            (backCarry d (L+3) (i+5)) ⟨hDAtLeastSix,hDHigh⟩ hUUpper
            hDcH.2.2.1 hDcH.2.2.2.2.1
            (by simpa only [hLDH] using hDcH.2.2.2.2.2.1)
            (by simpa only [hLDH] using hDcH.2.2.2.2.2.2.1)
            (by simpa only [hBDH,Nat.add_zero] using hDMapH) with ⟨_hDH,hUH⟩
        have hRChoice : r (i+4)=9 ∨ r (i+4)=10 :=
          small_nine_zero_back_r (r (i+4)) (carry u (i+5))
            (backCarry u (L+3) (i+5)) hUcH.2.2.1 hUcH.2.2.2.2.1
            (by simpa only [hUH,hLUH] using hUcH.2.2.2.2.2.2.1)
            (by simpa only [hUH,hBUH,Nat.add_zero] using hUMapH)
        have hQLower : 9≤q (i+4) :=
          small_reflected_one_lower (q (i+4)) (backCarry q (L+3) (i+5))
            hQcH.2.2.2.2.1
            (by simpa only [hBQH] using hQcH.2.2.2.2.2.2.2.1)
        rcases small_r_nine_ten_q (r (i+4)) (q (i+4))
            (carry r (i+5)) (backCarry r (L+3) (i+5))
            hRChoice hQLower hRcH.2.2.2.2.1
            (by simpa only [hLRH,Nat.add_zero] using hRcH.2.2.2.2.2.1)
            (by simpa only [hLRH,Nat.add_zero] using hRcH.2.2.2.2.2.2.1)
            (by simpa only [hBRH] using hRMapH) with ⟨_hRH,hQH⟩
        have hSH : s (i+4)=0 :=
          small_q_nine_s_zero (s (i+4)) (carry q (i+5)) hQcH.2.2.1
            (by simpa only [hQH,hLQH] using hQcH.2.2.2.2.2.2.1)
            (by simpa only [hQH,hQT,hBQH] using hQMapH)
        have hBad : False := by
          rcases hSVcases with h9a | h9b | h1011 | h14 | h1516
          · rcases h9a with ⟨_,_,hBSH,_,_,_,hBVH⟩
            exact small_zero_to_large_v (v (i+4)) (carry s (i+5))
              (backCarry s (L+4) (i+5)) (backCarry v (L+4) (i+5))
              (by simpa only [hSH,hLSH] using hScH.2.2.2.2.2.1)
              hScH.2.2.2.2.1 hVcH.2.2.2.2.1
              (by simpa only [hSH,hBSH,Nat.add_zero] using hSMapH)
              (by simpa only [hBVH] using hVcH.2.2.2.2.2.2.2.1)
          · rcases h9b with ⟨_,_,hBSH,_,_,_⟩
            exact small_zero_reflected_one (backCarry s (L+4) (i+5))
              hScH.2.2.2.2.1
              (by simpa only [hSH,hBSH] using hScH.2.2.2.2.2.2.2.1)
          · rcases h1011.1 with h10 | h11
            · exact (by decide : (9 : Nat)≠10) (hST.symm.trans h10)
            · exact (by decide : (9 : Nat)≠11) (hST.symm.trans h11)
          · exact (by decide : (9 : Nat)≠14) (hST.symm.trans h14.1)
          · rcases h1516.1 with h15 | h16
            · exact (by decide : (9 : Nat)≠15) (hST.symm.trans h15)
            · exact (by decide : (9 : Nat)≠16) (hST.symm.trans h16)
        exact False.elim hBad
      · rcases h5 with ⟨hRT,hQCases⟩
        have hBUH : backCarry u (L+3) (i+4)=1 :=
          small_offset_one 24 (backCarry u (L+3) (i+4))
            (by simpa only [hRT,hUT] using hURt)
        rcases hQCases with h10 | h11
        · rcases h10 with ⟨hQT,hST⟩
          have hBRH : backCarry r (L+3) (i+4)=0 :=
            small_equal_offset 10 (backCarry r (L+3) (i+4))
              (by simpa only [hQT,hRT] using hRQt)
          have hRUpper : r (i+4)≤9 :=
            small_reflected_zero_bound (r (i+4)) (backCarry r (L+3) (i+5))
              (by simpa only [hBRH] using hRcH.2.2.2.2.2.2.2.2)
          have hUUpper : u (i+4)≤14 :=
            small_r_upper_u (u (i+4)) (r (i+4)) (carry u (i+5))
              (backCarry u (L+3) (i+5)) hRUpper hUcH.2.2.1
              (by simpa only [hBUH] using hUMapH)
          rcases small_mid_d_nine (d (i+4)) (u (i+4)) (carry d (i+5))
              (backCarry d (L+3) (i+5)) ⟨hDLow,hDHigh⟩ hUUpper
              hDcH.2.2.1 hDcH.2.2.2.2.1
              (by simpa only [hLDH] using hDcH.2.2.2.2.2.1)
              (by simpa only [hLDH] using hDcH.2.2.2.2.2.2.1)
              (by simpa only [hBDH,Nat.add_zero] using hDMapH) with ⟨hDH,hUChoice⟩
          have hEH : e (i+4)=12 := by simpa only [hDH] using hEEqual
          have hRTwo : r (i+4)≤2 :=
            small_nine_ten_r_small (u (i+4)) (r (i+4)) (carry u (i+5))
              (backCarry u (L+3) (i+5)) hUChoice hUcH.2.2.2.2.1
              (by simpa only [hLUH] using hUcH.2.2.2.2.2.2.1)
              (by simpa only [hBUH] using hUMapH)
          have hQFive : q (i+4)≤5 :=
            small_r_two_q_five (r (i+4)) (q (i+4)) (carry r (i+5))
              (backCarry r (L+3) (i+5)) hRTwo hRcH.2.2.2.2.1
              (by simpa only [hLRH,Nat.add_zero] using hRcH.2.2.2.2.2.1)
              (by simpa only [hBRH,Nat.add_zero] using hRMapH)
          have hBQH : backCarry q (L+3) (i+4)=0 :=
            small_back_below_nine (q (i+4)) (backCarry q (L+3) (i+4))
              (backCarry q (L+3) (i+5))
              (Nat.le_trans hQFive (by decide : (5 : Nat)≤8))
              hQcH.2.2.2.2.1 hQcH.2.2.2.2.2.2.2.1
          have hLQK : carry q (i+5)=0 :=
            small_q_five_low (q (i+4)) (carry q (i+5)) hQFive
              (by simpa only [hLQH] using hQcH.2.2.2.2.2.1)
          have hSH : s (i+4)=q (i+4)+1 :=
            small_q_ten_s (q (i+4)) (s (i+4))
              (by simpa only [hLQK,hQT,hBQH] using hQMapH)
          exact Or.inl ⟨hUT,hRT,hQT,hST,hBDH,hBUH,hBRH,hDH,hEH,hUChoice,hRTwo,hQFive,hSH⟩
        · rcases h11 with ⟨hQT,hST⟩
          have hBRH : backCarry r (L+3) (i+4)=1 :=
            small_offset_one 10 (backCarry r (L+3) (i+4))
              (by simpa only [hQT,hRT] using hRQt)
          have hRLower : 9≤r (i+4) :=
            small_reflected_one_lower (r (i+4)) (backCarry r (L+3) (i+5))
              hRcH.2.2.2.2.1
              (by simpa only [hBRH] using hRcH.2.2.2.2.2.2.2.1)
          have hULower : 9≤u (i+4) :=
            small_reflected_one_lower (u (i+4)) (backCarry u (L+3) (i+5))
              hUcH.2.2.2.2.1
              (by simpa only [hBUH] using hUcH.2.2.2.2.2.2.2.1)
          have hUFourteen : 14≤u (i+4) :=
            small_r_lower_u (u (i+4)) (r (i+4)) (carry u (i+5))
              (backCarry u (L+3) (i+5)) hULower hRLower hUcH.2.2.2.2.1
              (by simpa only [hLUH] using hUcH.2.2.2.2.2.2.1)
              (by simpa only [hBUH] using hUMapH)
          have hDChoice : d (i+4)=7 ∨ d (i+4)=8 :=
            small_mid_d_seven_eight (d (i+4)) (u (i+4)) (carry d (i+5))
              (backCarry d (L+3) (i+5)) ⟨hDLow,hDHigh⟩ hUFourteen
              hDcH.2.2.1 hDcH.2.2.2.2.1
              (by simpa only [hLDH] using hDcH.2.2.2.2.2.1)
              (by simpa only [hLDH] using hDcH.2.2.2.2.2.2.1)
              (by simpa only [hBDH,Nat.add_zero] using hDMapH)
          have hDE : (d (i+4)=7 ∧ e (i+4)=10) ∨ (d (i+4)=8 ∧ e (i+4)=11) := by
            rcases hDChoice with h7 | h8
            · exact Or.inl ⟨h7,by simpa only [h7] using hEEqual⟩
            · exact Or.inr ⟨h8,by simpa only [h8] using hEEqual⟩
          exact Or.inr (Or.inl ⟨hUT,hRT,hQT,hST,hBDH,hBUH,hBRH,hDE⟩)
    · rcases h13 with ⟨hUT,hRT,hQCases⟩
      rcases hLargeH hUT hRT with ⟨hBDH,hBUH,hDEChoices⟩
      have hULower : 9≤u (i+4) :=
        small_reflected_one_lower (u (i+4)) (backCarry u (L+3) (i+5))
          hUcH.2.2.2.2.1
          (by simpa only [hBUH] using hUcH.2.2.2.2.2.2.2.1)
      rcases hQCases with h14 | h15
      · rcases h14 with ⟨hQT,hST⟩
        have hBRH : backCarry r (L+3) (i+4)=0 :=
          small_equal_offset 14 (backCarry r (L+3) (i+4))
            (by simpa only [hQT,hRT] using hRQt)
        have hRUpper : r (i+4)≤9 :=
          small_reflected_zero_bound (r (i+4)) (backCarry r (L+3) (i+5))
            (by simpa only [hBRH] using hRcH.2.2.2.2.2.2.2.2)
        have hUUpper : u (i+4)≤14 :=
          small_r_upper_u (u (i+4)) (r (i+4)) (carry u (i+5))
            (backCarry u (L+3) (i+5)) hRUpper hUcH.2.2.1
            (by simpa only [hBUH] using hUMapH)
        have hDE :
            (d (i+4)=14 ∧ e (i+4)=8) ∨
            ((d (i+4)=15 ∨ d (i+4)=16) ∧ e (i+4)=9) := by
          rcases hDEChoices with h14 | h15 | h16
          · exact Or.inl h14
          · exact Or.inr ⟨Or.inl h15.1,h15.2⟩
          · exact Or.inr ⟨Or.inr h16.1,h16.2⟩
        have hSBounds : 4≤s (i+4) ∧ s (i+4)≤14 :=
          small_q_fourteen_bounds (q (i+4)) (s (i+4)) (carry q (i+5))
            (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5))
            (by simpa only [hLQH] using hQcH)
            (by simpa only [hQT] using hQMapH)
        exact Or.inr (Or.inr (Or.inl
          ⟨hUT,hRT,hQT,hST,hBDH,hBUH,hBRH,hDE,hULower,hUUpper,hRUpper,hSBounds⟩))
      · rcases h15 with ⟨hQT,hST⟩
        have hBRH : backCarry r (L+3) (i+4)=1 :=
          small_offset_one 14 (backCarry r (L+3) (i+4))
            (by simpa only [hQT,hRT] using hRQt)
        have hRLower : 9≤r (i+4) :=
          small_reflected_one_lower (r (i+4)) (backCarry r (L+3) (i+5))
            hRcH.2.2.2.2.1
            (by simpa only [hBRH] using hRcH.2.2.2.2.2.2.2.1)
        have hUFourteen : 14≤u (i+4) :=
          small_r_lower_u (u (i+4)) (r (i+4)) (carry u (i+5))
            (backCarry u (L+3) (i+5)) hULower hRLower hUcH.2.2.2.2.1
            (by simpa only [hLUH] using hUcH.2.2.2.2.2.2.1)
            (by simpa only [hBUH] using hUMapH)
        have hDRange : 14≤d (i+4) ∧ d (i+4)≤16 := by
          rcases hDEChoices with h14 | h15 | h16
          · simpa only [h14.1] using (by decide : (14 : Nat)≤14 ∧ 14≤16)
          · simpa only [h15.1] using (by decide : (14 : Nat)≤15 ∧ 15≤16)
          · simpa only [h16.1] using (by decide : (14 : Nat)≤16 ∧ 16≤16)
        rcases small_large_d_sixteen (d (i+4)) (u (i+4)) (carry d (i+5))
            (backCarry d (L+3) (i+5)) hDRange hUFourteen hDcH.2.2.1 hDcH.2.2.2.2.1
            (by simpa only [hLDH] using hDcH.2.2.2.2.2.1)
            (by simpa only [hLDH] using hDcH.2.2.2.2.2.2.1)
            (by simpa only [hBDH] using hDMapH) with ⟨hDH,hUH⟩
        have hEH : e (i+4)=9 := by
          rcases hDEChoices with h14 | h15 | h16
          · exact False.elim ((by decide : (16 : Nat)≠14) (hDH.symm.trans h14.1))
          · exact False.elim ((by decide : (16 : Nat)≠15) (hDH.symm.trans h15.1))
          · exact h16.2
        have hRChoice : r (i+4)=9 ∨ r (i+4)=10 :=
          small_fourteen_r (r (i+4)) (carry u (i+5))
            (backCarry u (L+3) (i+5)) hUcH.2.2.1 hUcH.2.2.2.2.1
            (by simpa only [hUH,hLUH] using hUcH.2.2.2.2.2.2.1)
            (by simpa only [hUH,hBUH] using hUMapH)
        have hQChoice : q (i+4)=0 ∨ q (i+4)=1 ∨ q (i+4)=8 ∨ q (i+4)=9 :=
          small_r_nine_ten_q_choices (r (i+4)) (q (i+4))
            (carry r (i+5)) (backCarry r (L+3) (i+5))
            hRChoice hRcH.2.2.2.2.1
            (by simpa only [hLRH,Nat.add_zero] using hRcH.2.2.2.2.2.1)
            (by simpa only [hLRH,Nat.add_zero] using hRcH.2.2.2.2.2.2.1)
            (by simpa only [hBRH] using hRMapH)
        have hSChoice : s (i+4)=5 ∨ s (i+4)=6 ∨ s (i+4)=7 ∨ s (i+4)=14 :=
          small_q_fifteen_choices (q (i+4)) (s (i+4)) (carry q (i+5))
            (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5))
            (by simpa only [hLQH] using hQcH) hQChoice
            (by simpa only [hQT] using hQMapH)
        exact Or.inr (Or.inr (Or.inr
          ⟨hUT,hRT,hQT,hST,hBDH,hBUH,hBRH,hDH,hEH,hUH,hRChoice,hQChoice,hSChoice⟩))
  exact ⟨hParentFull,hHRoom,⟨hAT,hET⟩,hFPhases,hAH,hFOutput,
    ⟨hLAH,hLEH,hLDH,hLUH,hLRH,hLQH,hLSH⟩,hRowsH,hQMapH⟩

#print axioms three_growing_zero_following_b_sixteen_next

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenNext
