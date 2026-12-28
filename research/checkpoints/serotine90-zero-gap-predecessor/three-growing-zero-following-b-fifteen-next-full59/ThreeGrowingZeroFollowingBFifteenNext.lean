import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBGuardedCorrelation

/-!
SOURCE_ONLY_UNCOMPILED.
A separate SAME-frame D_T=15 transition, T=i+3 and H=i+4.
The existing six T rows are reused. The reflected Q bit at H is retained:
small Q_T does not imply backCarry Q H=0.
No following guard or F18 room is silently supplied.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBFifteenNext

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

private theorem small_large_back_one (x b n : Nat)
    (hX : 10≤x) (hBit : b≤1) (hUpper : x+n≤10*b+9) : b=1 := by
  omega

private theorem small_reflected_zero_bound (x b : Nat)
    (hUpper : x+b≤10*0+9) : x≤9 := by
  omega

private theorem scalar_h_indices (L i : Nat) (h : i+2<L) :
    0<i+3 ∧ 0<i+4 ∧ i+3≤L ∧ i+3<L+1 ∧ i+3<L+2 ∧
    i+4<L+2 ∧ i+4<L+3 ∧ i+4<L+4 ∧
    (i+3)-1=i+2 ∧ (i+4)-1=i+3 := by
  omega

private theorem scalar_t_room (L i : Nat)
    (h : i+3≤L) (hne : i+3≠L) : i+3<L := by
  omega

private theorem scalar_a_h_room (L i : Nat)
    (h : i+3<L) : i+4<L+1 := by
  omega

private theorem scalar_h_room (L i : Nat)
    (h : i+3<L) (hne : i+4≠L) : i+4<L := by
  omega

private theorem scalar_boundary_reflection (L i : Nat)
    (h : i+4=L) : L-1-(i+3)=0 := by
  omega

private theorem small_outer_bound (a c x o : Nat)
    (ho : o≤9) (hOuter : a+10*c=x+1) (hColumn : o+10*c=x) :
    a≤10 := by
  omega

private theorem small_back_below_nine (x b n : Nat)
    (hx : x≤8) (hn : n≤1) (h : 10*b≤x+n) : b=0 := by
  omega

private theorem admissible_last (a : Nat → Nat) (L : Nat)
    (ha : Admissible (L+1) a) : a L=a 0 := by
  have h := ha.2.2.2.1 L (Nat.lt_succ_self L)
  simpa only [Nat.add_sub_cancel,Nat.sub_self] using h

private theorem small_equal_offset (c b : Nat) (h : c=c+b) : b=0 := by
  omega

private theorem small_offset_one (c b : Nat) (h : c+1=c+b) : b=1 := by
  omega

private theorem small_e_t_five (e : Nat) (h : e+10=15) : e=5 := by
  omega

private theorem small_not_fifteen (a : Nat) (ha : a≤10) (h : a=15) : False := by
  omega

private theorem small_q_t_bound (q : Nat)
    (h : q=0 ∨ q=1 ∨ q=2 ∨ q=5 ∨ q=6 ∨ q=7) : q≤7 := by
  omega

private theorem small_q_t_out (q c : Nat) (hq : q≤7)
    (h : 10*c≤q+1) : c=0 := by
  omega

private theorem small_reflected_one_lower (x n : Nat)
    (hn : n≤1) (h : 10≤x+n) : 9≤x := by
  omega

private theorem small_a_fifteen_e_bounds (a e c b n : Nat)
    (hCol : ScalarColumn a 1 c b n)
    (hMap : e+10*(c+1)=a+15+1+b) : 5≤e ∧ e≤15 := by
  rcases hCol with ⟨ha,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_e_five_d_bounds (e d c b n : Nat)
    (hCol : ScalarColumn e 0 c b n)
    (he : 5≤e ∧ e≤15)
    (hMap : d+10*c=e+5+b) : 6≤d ∧ d≤15 := by
  rcases hCol with ⟨hE,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_u_one_r_small (u r c n : Nat)
    (hCol : ScalarColumn u 1 c 1 n) (hr : r≤9)
    (hMap : r+10*(c+1)=2*u+1+n) : 9≤u ∧ u≤14 := by
  rcases hCol with ⟨hu,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_u_zero_r_large (u r c n : Nat)
    (hCol : ScalarColumn u 1 c 0 n) (hr : 9≤r)
    (hMap : r+10*c=2*u+1+n) : 4≤u ∧ u≤9 := by
  rcases hCol with ⟨hu,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_u_one_r_large (u r c n : Nat)
    (hCol : ScalarColumn u 1 c 1 n) (hr : 9≤r)
    (hMap : r+10*(c+1)=2*u+1+n) : 14≤u := by
  rcases hCol with ⟨hu,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_d_zero_u_small (d u c n : Nat)
    (hCol : ScalarColumn d 1 c 0 n) (hd : 6≤d) (hu : u≤9)
    (hMap : u+10*c=2*d+1+n) : d=9 ∧ u=9 := by
  rcases hCol with ⟨hD,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_d_zero_u_middle (d u c n : Nat)
    (hCol : ScalarColumn d 1 c 0 n) (hd : 6≤d) (hu : 9≤u ∧ u≤14)
    (hMap : u+10*c=2*d+1+n) :
    (d=6 ∧ (u=13 ∨ u=14)) ∨ (d=9 ∧ u=9) := by
  rcases hCol with ⟨hD,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_d_one_u_small (d u c n : Nat)
    (hCol : ScalarColumn d 1 c 1 n) (hu : 4≤u ∧ u≤9)
    (hMap : u+10*(c+1)=2*d+1+n) :
    d=11 ∨ d=12 ∨ d=13 ∨ d=14 := by
  rcases hCol with ⟨hD,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_d_one_u_middle (d u c n : Nat)
    (hCol : ScalarColumn d 1 c 1 n) (hd : d≤15) (hu : 9≤u ∧ u≤14)
    (hMap : u+10*(c+1)=2*d+1+n) : d=14 ∨ d=15 := by
  rcases hCol with ⟨hD,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_d_one_u_large_false (d u c n : Nat)
    (hCol : ScalarColumn d 1 c 1 n) (hd : d≤15) (hu : 14≤u)
    (hMap : u+10*(c+1)=2*d+1+n) : False := by
  rcases hCol with ⟨hD,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_nine_u_back_zero (r c n : Nat)
    (hCol : ScalarColumn 9 1 c 0 n)
    (hMap : r+10*c=2*9+1+n) : r=9 := by
  rcases hCol with ⟨_hu,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_nine_u_back_one (r c n : Nat)
    (hCol : ScalarColumn 9 1 c 1 n)
    (hMap : r+10*(c+1)=2*9+1+n) : r=0 := by
  rcases hCol with ⟨_hu,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_nine_r_back_zero (q c n : Nat)
    (hCol : ScalarColumn 9 0 c 0 n)
    (hMap : q+10*c=2*9+n) : q=18 := by
  rcases hCol with ⟨_hr,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_nine_r_back_one (q c n : Nat)
    (hCol : ScalarColumn 9 0 c 1 n)
    (hMap : q+10*(c+1)=2*9+n) : q=9 := by
  rcases hCol with ⟨_hr,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_zero_r (q c n : Nat)
    (hCol : ScalarColumn 0 0 c 0 n)
    (hMap : q+10*c=n) : q=0 ∨ q=1 := by
  rcases hCol with ⟨_hr,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_q_eighteen_s_nine (s c b n : Nat)
    (hCol : ScalarColumn 18 0 c b n)
    (hMap : s+10*c=18+b) : s=9 := by
  rcases hCol with ⟨_hq,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_q_nine_s_ten_eleven (s c b n : Nat)
    (hCol : ScalarColumn 9 0 c b n)
    (hMap : s+10*c=9+1+b) : s=10 ∨ s=11 := by
  rcases hCol with ⟨_hq,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_q_zero_one_s_two_three (q s c b n : Nat)
    (hCol : ScalarColumn q 0 c b n) (hq : q=0 ∨ q=1)
    (hMap : s+10*c=q+2+b) : s=2 ∨ s=3 := by
  rcases hCol with ⟨hQ,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_s_nine_v_zero_nine (v c b n : Nat)
    (hCol : ScalarColumn 9 1 c b n)
    (hMap : v+10*(c+b)=2*9+1+n) : v=0 ∨ v=9 := by
  rcases hCol with ⟨_hs,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_s_ten_eleven_v_bounds (s v c b n : Nat)
    (hCol : ScalarColumn s 1 c b n) (hs : s=10 ∨ s=11)
    (hMap : v+10*(c+b)=2*s+1+n) : 1≤v ∧ v≤4 := by
  rcases hCol with ⟨hS,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_s_two_three_v_bounds (s v c b n : Nat)
    (hCol : ScalarColumn s 1 c b n) (hs : s=2 ∨ s=3)
    (hMap : v+10*(c+b)=2*s+1+n) : 5≤v ∧ v≤8 := by
  rcases hCol with ⟨hS,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_guard_two_three_false (s b c : Nat)
    (hs : s=2 ∨ s=3)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard s (1+b) c) : False := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  omega

private theorem assemble_b15_reflected_bits
    (u r q s bd bu br : Nat)
    (hD : u+20=30+bd) (hU : r+20=2*u+bu) (hR : q=2*r+br)
    (hRows :
      (u=10 ∧ ((r=0 ∧ ((q=0 ∧ s=9) ∨ (q=1 ∧ s=10))) ∨
        (r=1 ∧ q=2 ∧ s=11))) ∨
      (u=11 ∧ ((r=2 ∧ q=5 ∧ s=14) ∨
        (r=3 ∧ ((q=6 ∧ s=15) ∨ (q=7 ∧ s=16)))))) :
    (q=0 ∧ s=9 ∧ bd=0 ∧ bu=0 ∧ br=0) ∨
    (q=1 ∧ s=10 ∧ bd=0 ∧ bu=0 ∧ br=1) ∨
    (q=2 ∧ s=11 ∧ bd=0 ∧ bu=1 ∧ br=0) ∨
    (q=5 ∧ s=14 ∧ bd=1 ∧ bu=0 ∧ br=1) ∨
    (q=6 ∧ s=15 ∧ bd=1 ∧ bu=1 ∧ br=0) ∨
    (q=7 ∧ s=16 ∧ bd=1 ∧ bu=1 ∧ br=1) := by
  rcases hRows with hTen | hEleven
  · rcases hTen with ⟨hU10,hRows⟩
    have hBD : bd=0 := small_equal_offset 30 bd (by simpa only [hU10] using hD)
    rcases hRows with hZero | hOne
    · rcases hZero with ⟨hR0,hQ0 | hQ1⟩
      · rcases hQ0 with ⟨hQ,hS⟩
        exact Or.inl ⟨hQ,hS,hBD,
          small_equal_offset 20 bu (by simpa only [hR0,hU10] using hU),
          small_equal_offset 0 br (by simpa only [hQ,hR0] using hR)⟩
      · rcases hQ1 with ⟨hQ,hS⟩
        exact Or.inr (Or.inl ⟨hQ,hS,hBD,
          small_equal_offset 20 bu (by simpa only [hR0,hU10] using hU),
          small_offset_one 0 br (by simpa only [hQ,hR0] using hR)⟩)
    · rcases hOne with ⟨hR1,hQ,hS⟩
      exact Or.inr (Or.inr (Or.inl ⟨hQ,hS,hBD,
        small_offset_one 20 bu (by simpa only [hR1,hU10] using hU),
        small_equal_offset 2 br (by simpa only [hQ,hR1] using hR)⟩))
  · rcases hEleven with ⟨hU11,hRows⟩
    have hBD : bd=1 := small_offset_one 30 bd (by simpa only [hU11] using hD)
    rcases hRows with hTwo | hThree
    · rcases hTwo with ⟨hR2,hQ,hS⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hQ,hS,hBD,
        small_equal_offset 22 bu (by simpa only [hR2,hU11] using hU),
        small_offset_one 4 br (by simpa only [hQ,hR2] using hR)⟩)))
    · rcases hThree with ⟨hR3,hQ6 | hQ7⟩
      · rcases hQ6 with ⟨hQ,hS⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hQ,hS,hBD,
          small_offset_one 22 bu (by simpa only [hR3,hU11] using hU),
          small_equal_offset 6 br (by simpa only [hQ,hR3] using hR)⟩))))
      · rcases hQ7 with ⟨hQ,hS⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hQ,hS,hBD,
          small_offset_one 22 bu (by simpa only [hR3,hU11] using hU),
          small_offset_one 6 br (by simpa only [hQ,hR3] using hR)⟩))))

private theorem small_d_union (d : Nat)
    (h : d=9 ∨ (d=6 ∨ d=9) ∨ (d=11 ∨ d=12 ∨ d=13 ∨ d=14) ∨
      (d=14 ∨ d=15)) :
    d=6 ∨ d=9 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 := by
  omega

private theorem small_d_not_eight (d : Nat)
    (h : d=6 ∨ d=9 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15) :
    d≠8 := by
  omega

private theorem small_f_t_six (f : Nat) (h : 15=f+9) : f=6 := by
  omega

private theorem small_f_fifteen_phase (f c b n : Nat)
    (hCol : ScalarColumn f 1 c b n)
    (hMap : 15+10*(c+1)=f+18+1+b) :
    (f=6 ∧ c=0 ∧ b=0) ∨ (f=15 ∧ c=1 ∧ b=1) := by
  rcases hCol with ⟨hf,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_outer_fifteen (a c : Nat)
    (ha : a≤10) (h : a+10*c=16) : a=6 := by
  omega

private theorem small_a_six_e_twelve (e c b n : Nat)
    (hCol : ScalarColumn 6 1 c b n)
    (hMap : e+10*(c+1)=6+15+1+b) : e=12 := by
  rcases hCol with ⟨_ha,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_e_twelve_d_eight (d c b n : Nat)
    (hCol : ScalarColumn 12 0 c b n)
    (hMap : d+10*c=12+5+b) : d=8 := by
  rcases hCol with ⟨_he,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_normalize (a c f b : Nat)
    (h : a+10*(c+1)=f+15+1+b) : a+10*c=f+6+b := by
  omega

private theorem small_f_a_bounds (a f c b : Nat)
    (hf : f≤18) (hc : c≤1) (hb : b≤1)
    (hLow : 10*c≤f+1) (hUpper : f≤10*c+9)
    (hMap : a+10*c=f+6+b) : 5≤a ∧ a≤16 := by
  omega

private theorem small_low_relax (f l c : Nat)
    (hl : l≤1) (h : 10*c≤f+l) : 10*c≤f+1 := by
  omega

private theorem small_upper_relax (f l c : Nat)
    (h : f+l≤10*c+9) : f≤10*c+9 := by
  omega

private theorem small_e_d_six (e c b n : Nat)
    (hCol : ScalarColumn e 0 c b n) (he : 5≤e ∧ e≤15)
    (hMap : 6+10*c=e+5+b) : e=10 := by
  rcases hCol with ⟨hE,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_e_d_nine (e c b n : Nat)
    (hCol : ScalarColumn e 0 c b n) (he : 5≤e ∧ e≤15)
    (hMap : 9+10*c=e+5+b) : e=13 := by
  rcases hCol with ⟨hE,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_e_d_eleven (e c b n : Nat)
    (hCol : ScalarColumn e 0 c b n) (he : 5≤e ∧ e≤15)
    (hMap : 11+10*c=e+5+b) : e=6 ∨ e=15 := by
  rcases hCol with ⟨hE,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_e_d_twelve (e c b n : Nat)
    (hCol : ScalarColumn e 0 c b n) (he : 5≤e ∧ e≤15)
    (hMap : 12+10*c=e+5+b) : e=7 := by
  rcases hCol with ⟨hE,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_e_d_thirteen (e c b n : Nat)
    (hCol : ScalarColumn e 0 c b n) (he : 5≤e ∧ e≤15)
    (hMap : 13+10*c=e+5+b) : e=8 := by
  rcases hCol with ⟨hE,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_e_d_fourteen (e c b n : Nat)
    (hCol : ScalarColumn e 0 c b n) (he : 5≤e ∧ e≤15)
    (hMap : 14+10*c=e+5+b) : e=9 ∧ b=0 := by
  rcases hCol with ⟨hE,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_e_d_fifteen (e c b n : Nat)
    (hCol : ScalarColumn e 0 c b n) (he : 5≤e ∧ e≤15)
    (hMap : 15+10*c=e+5+b) : e=9 ∧ b=1 := by
  rcases hCol with ⟨hE,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_a_e_ten (a c b n : Nat)
    (hCol : ScalarColumn a 1 c b n) (ha : 5≤a ∧ a≤16)
    (hMap : 10+10*(c+1)=a+15+1+b) : a=13 := by
  rcases hCol with ⟨hA,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_a_e_thirteen (a c b n : Nat)
    (hCol : ScalarColumn a 1 c b n) (ha : 5≤a ∧ a≤16)
    (hMap : 13+10*(c+1)=a+15+1+b) : a=7 ∨ a=16 := by
  rcases hCol with ⟨hA,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_a_e_seven (a c b n : Nat)
    (hCol : ScalarColumn a 1 c b n) (ha : 5≤a ∧ a≤16)
    (hMap : 7+10*(c+1)=a+15+1+b) : a=10 := by
  rcases hCol with ⟨hA,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_a_e_eight (a c b n : Nat)
    (hCol : ScalarColumn a 1 c b n) (ha : 5≤a ∧ a≤16)
    (hMap : 8+10*(c+1)=a+15+1+b) : a=11 := by
  rcases hCol with ⟨hA,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_a_e_nine (a c b n : Nat)
    (hCol : ScalarColumn a 1 c b n) (ha : 5≤a ∧ a≤16)
    (hMap : 9+10*(c+1)=a+15+1+b) : a=12 := by
  rcases hCol with ⟨hA,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_a_e_six_fifteen (a e c b n : Nat)
    (hCol : ScalarColumn a 1 c b n) (ha : 5≤a ∧ a≤16)
    (he : e=6 ∨ e=15)
    (hMap : e+10*(c+1)=a+15+1+b) : e=6 ∧ a=9 := by
  rcases hCol with ⟨hA,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_a_seven (f l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hMap : 7+10*c=f+6+b) : f=1 ∨ f=10 := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_a_sixteen (f l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hMap : 16+10*c=f+6+b) : f=9 := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_a_nine (f l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hMap : 9+10*c=f+6+b) : f=3 ∨ f=12 := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_a_ten (f l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hMap : 10+10*c=f+6+b) : f=4 ∨ f=13 := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_a_eleven (f l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hMap : 11+10*c=f+6+b) : f=5 ∨ f=14 := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_a_twelve (f l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hMap : 12+10*c=f+6+b) : f=6 ∨ f=15 := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_a_thirteen (f l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hMap : 13+10*c=f+6+b) : f=7 ∨ f=16 := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem scalar_t_q_room (L i : Nat) (h : i+2<L) : i+3<L+3 := by
  omega


theorem three_growing_zero_following_b_fifteen_next_restriction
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
    (hDFifteen : d (i+3)=15) :
    i+4<L ∧ (a (i+3)=15 ∧ e (i+3)=5) ∧
    ((f (i+3)=6 ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
     (f (i+3)=15 ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1)) ∧
    ((q (i+3)=0 ∧ s (i+3)=9 ∧ d (i+4)=9 ∧ u (i+4)=9 ∧
      r (i+4)=9 ∧ q (i+4)=18 ∧ s (i+4)=9 ∧ (v (i+4)=0 ∨ v (i+4)=9)) ∨
     (q (i+3)=1 ∧ s (i+3)=10 ∧ d (i+4)=9 ∧ u (i+4)=9 ∧
      r (i+4)=9 ∧ q (i+4)=9 ∧ (s (i+4)=10 ∨ s (i+4)=11) ∧
      1≤v (i+4) ∧ v (i+4)≤4) ∨
     (q (i+3)=2 ∧ s (i+3)=11 ∧
      ((d (i+4)=6 ∧ (u (i+4)=13 ∨ u (i+4)=14)) ∨
       (d (i+4)=9 ∧ u (i+4)=9 ∧ r (i+4)=0 ∧ (q (i+4)=0 ∨ q (i+4)=1) ∧
        (s (i+4)=2 ∨ s (i+4)=3) ∧ 5≤v (i+4) ∧ v (i+4)≤8))) ∨
     (q (i+3)=5 ∧ s (i+3)=14 ∧
      (d (i+4)=11 ∨ d (i+4)=12 ∨ d (i+4)=13 ∨ d (i+4)=14)) ∨
     (q (i+3)=6 ∧ s (i+3)=15 ∧ (d (i+4)=14 ∨ d (i+4)=15))) ∧
    ((d (i+4)=6 ∧ e (i+4)=10 ∧ a (i+4)=13 ∧ (f (i+4)=7 ∨ f (i+4)=16)) ∨
     (d (i+4)=9 ∧ e (i+4)=13 ∧
      ((a (i+4)=7 ∧ (f (i+4)=1 ∨ f (i+4)=10)) ∨ (a (i+4)=16 ∧ f (i+4)=9))) ∨
     (d (i+4)=11 ∧ e (i+4)=6 ∧ a (i+4)=9 ∧ (f (i+4)=3 ∨ f (i+4)=12)) ∨
     (d (i+4)=12 ∧ e (i+4)=7 ∧ a (i+4)=10 ∧ (f (i+4)=4 ∨ f (i+4)=13)) ∨
     (d (i+4)=13 ∧ e (i+4)=8 ∧ a (i+4)=11 ∧ (f (i+4)=5 ∨ f (i+4)=14)) ∨
     (d (i+4)=14 ∧ e (i+4)=9 ∧ a (i+4)=12 ∧
      (f (i+4)=6 ∨ f (i+4)=15) ∧ backCarry e (L+2) (i+4)=0) ∨
     (d (i+4)=15 ∧ e (i+4)=9 ∧ a (i+4)=12 ∧
      (f (i+4)=6 ∨ f (i+4)=15) ∧ backCarry e (L+2) (i+4)=1)) ∧
    (s (i+4)+10*carry q (i+5)=q (i+4)+q (i+3)+backCarry q (L+3) (i+4) ∧
     v (i+4)+10*(carry s (i+5)+backCarry s (L+4) (i+4))=
       2*s (i+4)+1+backCarry s (L+4) (i+5)) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) →
      q (i+3)=2 → d (i+4)=6) := by
  have hParent :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBGuardedCorrelation.three_growing_zero_following_b_guarded_correlation
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard
  rcases hParent with ⟨hAD,hFBridge,_hSVIn,hIn,hMaps,hRows,hSVOut⟩
  have hTarget :
      (u (i+3)=10 ∧ ((r (i+3)=0 ∧
        ((q (i+3)=0 ∧ s (i+3)=9) ∨ (q (i+3)=1 ∧ s (i+3)=10))) ∨
        (r (i+3)=1 ∧ q (i+3)=2 ∧ s (i+3)=11))) ∨
      (u (i+3)=11 ∧ ((r (i+3)=2 ∧ q (i+3)=5 ∧ s (i+3)=14) ∨
        (r (i+3)=3 ∧ ((q (i+3)=6 ∧ s (i+3)=15) ∨
          (q (i+3)=7 ∧ s (i+3)=16))))) := by
    rcases hRows with h15a | h15b | h16a | h16b | h17
    · exact Or.inl h15a.2
    · exact Or.inr h15b.2
    · exact False.elim ((by decide : (15 : Nat)≠16) (hDFifteen.symm.trans h16a.1))
    · exact False.elim ((by decide : (15 : Nat)≠16) (hDFifteen.symm.trans h16b.1))
    · exact False.elim ((by decide : (15 : Nat)≠17) (hDFifteen.symm.trans h17.1))
  have hAT : a (i+3)=15 := hAD.trans hDFifteen
  have hInverse :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingSuccessorInverse.three_growing_zero_following_successor_inverse_ports
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue
  have hGrowT : e (i+3)=5 ∧ carry a (i+4)=1 ∧ carry e (i+4)=0 := by
    rcases hInverse.2.2 with hNine | hLarge
    · exact False.elim ((by decide : (15 : Nat)≠9)
        (hDFifteen.symm.trans hNine.2.2.1))
    · exact ⟨small_e_t_five (e (i+3))
        (by simpa only [hAT] using hLarge.2.2.1),
        hLarge.2.2.2.2.1,hLarge.2.2.2.2.2⟩
  rcases hGrowT with ⟨hET,hLAH,hLEH⟩
  have hRoomK : i+2<L :=
    (P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRoom.three_growing_nine_small_following_low_carries_and_room
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall).2.2
  rcases scalar_h_indices L i hRoomK with
    ⟨hTPos,hHPos,hTLe,hATRoom,hETRoom,hEHRoom,hDHR,hSHR,hTPred,hHPred⟩
  have hAcT := column_constraints a (L+1) (i+3) ha hATRoom
  have hEcT := column_constraints e (L+2) (i+3) he hETRoom
  have hBAT : backCarry a (L+1) (i+3)=1 :=
    small_large_back_one (a (i+3)) (backCarry a (L+1) (i+3))
      (backCarry a (L+1) (i+4))
      (by simpa only [hAT] using (by decide : (10 : Nat)≤15))
      hAcT.2.2.2.1 hAcT.2.2.2.2.2.2.2.2
  have hBET : backCarry e (L+2) (i+3)=0 :=
    small_back_below_nine (e (i+3)) (backCarry e (L+2) (i+3))
      (backCarry e (L+2) (i+4))
      (by simpa only [hET] using (by decide : (5 : Nat)≤8))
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
    have hLastFifteen : a L=15 := by simpa only [hEq] using hAT
    exact small_not_fifteen (a 0) hAZeroBound (hALast.symm.trans hLastFifteen)
  have hTRoom : i+3<L := scalar_t_room L i hTLe hTNe
  have hAHR : i+4<L+1 := scalar_a_h_room L i hTRoom
  have hAcH := column_constraints a (L+1) (i+4) ha hAHR
  have hEcH := column_constraints e (L+2) (i+4) he hEHRoom
  have hDcH := column_constraints d (L+3) (i+4) hd hDHR
  have hUcH := column_constraints u (L+3) (i+4) hu hDHR
  have hRcH := column_constraints r (L+3) (i+4) hr hDHR
  have hQcH := column_constraints q (L+3) (i+4) hq hDHR
  have hScH := column_constraints s (L+4) (i+4) hs hSHR
  have hAMapH : e (i+4)+10*(carry a (i+5)+1)=
      a (i+4)+15+1+backCarry a (L+1) (i+4) := by
    have h := growing_balance a (L+1) (i+4) ha hHPos hAHR hAG
    rw [hAE (i+4) hAHR] at h
    simpa only [hHPred,hAT,hLAH,hBAT,Nat.add_assoc] using h
  have hEMapH : d (i+4)+10*carry e (i+5)=
      e (i+4)+5+backCarry e (L+2) (i+4) := by
    have h := growing_balance e (L+2) (i+4) he hHPos hEHRoom hEG
    rw [hED (i+4) hEHRoom] at h
    simpa only [hHPred,hET,hLEH,hBET,Nat.add_zero,Nat.add_assoc] using h
  have hEBounds : 5≤e (i+4) ∧ e (i+4)≤15 :=
    small_a_fifteen_e_bounds (a (i+4)) (e (i+4))
      (carry a (i+5)) (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
      (by simpa only [hLAH] using hAcH) hAMapH
  have hDBounds : 6≤d (i+4) ∧ d (i+4)≤15 :=
    small_e_five_d_bounds (e (i+4)) (d (i+4))
      (carry e (i+5)) (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
      (by simpa only [hLEH] using hEcH) hEBounds hEMapH
  rcases hIn with
    ⟨_hLDT,_hLUT,_hLRT,hLQT,_hBDT,_hBUT,_hBRT,_hBQK⟩
  rcases hMaps with
    ⟨_hDRange,hLDH,hLUH,hLRH,hDUt,hURt,hRQt,hBQt,_hQSt,_hNineQt⟩
  rcases hSVOut with ⟨hLSH,_hSVt,_hSVcases⟩
  have hBits := assemble_b15_reflected_bits
    (u (i+3)) (r (i+3)) (q (i+3)) (s (i+3))
    (backCarry d (L+3) (i+4)) (backCarry u (L+3) (i+4))
    (backCarry r (L+3) (i+4))
    (by simpa only [hDFifteen] using hDUt) hURt hRQt hTarget
  have hQCases : q (i+3)=0 ∨ q (i+3)=1 ∨ q (i+3)=2 ∨
      q (i+3)=5 ∨ q (i+3)=6 ∨ q (i+3)=7 := by
    rcases hBits with h0 | h1 | h2 | h5 | h6 | h7
    · exact Or.inl h0.1
    · exact Or.inr (Or.inl h1.1)
    · exact Or.inr (Or.inr (Or.inl h2.1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6.1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7.1))))
  have hQcT := column_constraints q (L+3) (i+3) hq (scalar_t_q_room L i hRoomK)
  have hLQH : carry q (i+4)=0 :=
    small_q_t_out (q (i+3)) (carry q (i+4))
      (small_q_t_bound (q (i+3)) hQCases)
      (by simpa only [hLQT] using hQcT.2.2.2.2.2.1)
  have hBQT : backCarry q (L+3) (i+3)=0 := hBQt.trans hLQH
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
  have hQMapH : s (i+4)+10*carry q (i+5)=
      q (i+4)+q (i+3)+backCarry q (L+3) (i+4) := by
    have h := growing_balance q (L+3) (i+4) hq hHPos hDHR hQG
    rw [hQS (i+4) hDHR] at h
    simpa only [hHPred,hLQH,hBQT,Nat.add_zero,Nat.add_assoc] using h
  have hSMapH : v (i+4)+10*(carry s (i+5)+backCarry s (L+4) (i+4))=
      2*s (i+4)+1+backCarry s (L+4) (i+5) := by
    have h := nongrowing_balance s (L+4) (i+4) hs hSHR hSNG
    rw [hSV (i+4) hSHR] at h
    simpa only [hLSH,Nat.add_assoc] using h
  have hTransition :
    ((q (i+3)=0 ∧ s (i+3)=9 ∧ d (i+4)=9 ∧ u (i+4)=9 ∧
      r (i+4)=9 ∧ q (i+4)=18 ∧ s (i+4)=9 ∧ (v (i+4)=0 ∨ v (i+4)=9)) ∨
     (q (i+3)=1 ∧ s (i+3)=10 ∧ d (i+4)=9 ∧ u (i+4)=9 ∧
      r (i+4)=9 ∧ q (i+4)=9 ∧ (s (i+4)=10 ∨ s (i+4)=11) ∧
      1≤v (i+4) ∧ v (i+4)≤4) ∨
     (q (i+3)=2 ∧ s (i+3)=11 ∧
      ((d (i+4)=6 ∧ (u (i+4)=13 ∨ u (i+4)=14)) ∨
       (d (i+4)=9 ∧ u (i+4)=9 ∧ r (i+4)=0 ∧ (q (i+4)=0 ∨ q (i+4)=1) ∧
        (s (i+4)=2 ∨ s (i+4)=3) ∧ 5≤v (i+4) ∧ v (i+4)≤8))) ∨
     (q (i+3)=5 ∧ s (i+3)=14 ∧
      (d (i+4)=11 ∨ d (i+4)=12 ∨ d (i+4)=13 ∨ d (i+4)=14)) ∨
     (q (i+3)=6 ∧ s (i+3)=15 ∧ (d (i+4)=14 ∨ d (i+4)=15))) := by
    rcases hBits with h0 | h1 | h2 | h5 | h6 | h7
    · rcases h0 with ⟨hQT,hST,hBD,hBU,hBR⟩
      have hUSmall : u (i+4)≤9 :=
        small_reflected_zero_bound (u (i+4)) (backCarry u (L+3) (i+5))
          (by simpa only [hBU] using hUcH.2.2.2.2.2.2.2.2)
      rcases small_d_zero_u_small (d (i+4)) (u (i+4))
          (carry d (i+5)) (backCarry d (L+3) (i+5))
          (by simpa only [hLDH,hBD] using hDcH) hDBounds.1 hUSmall
          (by simpa only [hBD,Nat.add_zero] using hDMapH) with ⟨hDH,hUH⟩
      have hRH : r (i+4)=9 :=
        small_nine_u_back_zero (r (i+4)) (carry u (i+5)) (backCarry u (L+3) (i+5))
          (by simpa only [hUH,hLUH,hBU] using hUcH)
          (by simpa only [hUH,hBU,Nat.add_zero] using hUMapH)
      have hQH : q (i+4)=18 :=
        small_nine_r_back_zero (q (i+4)) (carry r (i+5)) (backCarry r (L+3) (i+5))
          (by simpa only [hRH,hLRH,hBR] using hRcH)
          (by simpa only [hRH,hBR,Nat.add_zero] using hRMapH)
      have hSH : s (i+4)=9 :=
        small_q_eighteen_s_nine (s (i+4)) (carry q (i+5))
          (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5))
          (by simpa only [hQH,hLQH] using hQcH)
          (by simpa only [hQH,hQT,Nat.add_zero] using hQMapH)
      have hVH : v (i+4)=0 ∨ v (i+4)=9 :=
        small_s_nine_v_zero_nine (v (i+4)) (carry s (i+5))
          (backCarry s (L+4) (i+4)) (backCarry s (L+4) (i+5))
          (by simpa only [hSH,hLSH] using hScH)
          (by simpa only [hSH] using hSMapH)
      exact Or.inl ⟨hQT,hST,hDH,hUH,hRH,hQH,hSH,hVH⟩
    · rcases h1 with ⟨hQT,hST,hBD,hBU,hBR⟩
      have hUSmall : u (i+4)≤9 :=
        small_reflected_zero_bound (u (i+4)) (backCarry u (L+3) (i+5))
          (by simpa only [hBU] using hUcH.2.2.2.2.2.2.2.2)
      rcases small_d_zero_u_small (d (i+4)) (u (i+4))
          (carry d (i+5)) (backCarry d (L+3) (i+5))
          (by simpa only [hLDH,hBD] using hDcH) hDBounds.1 hUSmall
          (by simpa only [hBD,Nat.add_zero] using hDMapH) with ⟨hDH,hUH⟩
      have hRH : r (i+4)=9 :=
        small_nine_u_back_zero (r (i+4)) (carry u (i+5)) (backCarry u (L+3) (i+5))
          (by simpa only [hUH,hLUH,hBU] using hUcH)
          (by simpa only [hUH,hBU,Nat.add_zero] using hUMapH)
      have hQH : q (i+4)=9 :=
        small_nine_r_back_one (q (i+4)) (carry r (i+5)) (backCarry r (L+3) (i+5))
          (by simpa only [hRH,hLRH,hBR] using hRcH)
          (by simpa only [hRH,hBR] using hRMapH)
      have hSH : s (i+4)=10 ∨ s (i+4)=11 :=
        small_q_nine_s_ten_eleven (s (i+4)) (carry q (i+5))
          (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5))
          (by simpa only [hQH,hLQH] using hQcH)
          (by simpa only [hQH,hQT] using hQMapH)
      have hVH : 1≤v (i+4) ∧ v (i+4)≤4 :=
        small_s_ten_eleven_v_bounds (s (i+4)) (v (i+4)) (carry s (i+5))
          (backCarry s (L+4) (i+4)) (backCarry s (L+4) (i+5))
          (by simpa only [hLSH] using hScH) hSH hSMapH
      exact Or.inr (Or.inl ⟨hQT,hST,hDH,hUH,hRH,hQH,hSH,hVH.1,hVH.2⟩)
    · rcases h2 with ⟨hQT,hST,hBD,hBU,hBR⟩
      have hRSmall : r (i+4)≤9 :=
        small_reflected_zero_bound (r (i+4)) (backCarry r (L+3) (i+5))
          (by simpa only [hBR] using hRcH.2.2.2.2.2.2.2.2)
      have hUBounds : 9≤u (i+4) ∧ u (i+4)≤14 :=
        small_u_one_r_small (u (i+4)) (r (i+4))
          (carry u (i+5)) (backCarry u (L+3) (i+5))
          (by simpa only [hLUH,hBU] using hUcH) hRSmall
          (by simpa only [hBU] using hUMapH)
      have hDCase :=
        small_d_zero_u_middle (d (i+4)) (u (i+4))
          (carry d (i+5)) (backCarry d (L+3) (i+5))
          (by simpa only [hLDH,hBD] using hDcH) hDBounds.1 hUBounds
          (by simpa only [hBD,Nat.add_zero] using hDMapH)
      rcases hDCase with hSix | hNine
      · exact Or.inr (Or.inr (Or.inl ⟨hQT,hST,Or.inl hSix⟩))
      · rcases hNine with ⟨hDH,hUH⟩
        have hRH : r (i+4)=0 :=
          small_nine_u_back_one (r (i+4)) (carry u (i+5))
            (backCarry u (L+3) (i+5))
            (by simpa only [hUH,hLUH,hBU] using hUcH)
            (by simpa only [hUH,hBU] using hUMapH)
        have hQH : q (i+4)=0 ∨ q (i+4)=1 :=
          small_zero_r (q (i+4)) (carry r (i+5)) (backCarry r (L+3) (i+5))
            (by simpa only [hRH,hLRH,hBR] using hRcH)
            (by simpa only [hRH,hBR,Nat.add_zero,Nat.zero_mul] using hRMapH)
        have hSH : s (i+4)=2 ∨ s (i+4)=3 :=
          small_q_zero_one_s_two_three (q (i+4)) (s (i+4))
            (carry q (i+5)) (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5))
            (by simpa only [hLQH] using hQcH) hQH
            (by simpa only [hQT] using hQMapH)
        have hVH : 5≤v (i+4) ∧ v (i+4)≤8 :=
          small_s_two_three_v_bounds (s (i+4)) (v (i+4))
            (carry s (i+5)) (backCarry s (L+4) (i+4)) (backCarry s (L+4) (i+5))
            (by simpa only [hLSH] using hScH) hSH hSMapH
        exact Or.inr (Or.inr (Or.inl
          ⟨hQT,hST,Or.inr ⟨hDH,hUH,hRH,hQH,hSH,hVH.1,hVH.2⟩⟩))
    · rcases h5 with ⟨hQT,hST,hBD,hBU,hBR⟩
      have hRLarge : 9≤r (i+4) :=
        small_reflected_one_lower (r (i+4)) (backCarry r (L+3) (i+5))
          hRcH.2.2.2.2.1
          (by simpa only [hBR] using hRcH.2.2.2.2.2.2.2.1)
      have hUBounds : 4≤u (i+4) ∧ u (i+4)≤9 :=
        small_u_zero_r_large (u (i+4)) (r (i+4))
          (carry u (i+5)) (backCarry u (L+3) (i+5))
          (by simpa only [hLUH,hBU] using hUcH) hRLarge
          (by simpa only [hBU,Nat.add_zero] using hUMapH)
      have hDH : d (i+4)=11 ∨ d (i+4)=12 ∨ d (i+4)=13 ∨ d (i+4)=14 :=
        small_d_one_u_small (d (i+4)) (u (i+4))
          (carry d (i+5)) (backCarry d (L+3) (i+5))
          (by simpa only [hLDH,hBD] using hDcH) hUBounds
          (by simpa only [hBD] using hDMapH)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hQT,hST,hDH⟩)))
    · rcases h6 with ⟨hQT,hST,hBD,hBU,hBR⟩
      have hRSmall : r (i+4)≤9 :=
        small_reflected_zero_bound (r (i+4)) (backCarry r (L+3) (i+5))
          (by simpa only [hBR] using hRcH.2.2.2.2.2.2.2.2)
      have hUBounds : 9≤u (i+4) ∧ u (i+4)≤14 :=
        small_u_one_r_small (u (i+4)) (r (i+4))
          (carry u (i+5)) (backCarry u (L+3) (i+5))
          (by simpa only [hLUH,hBU] using hUcH) hRSmall
          (by simpa only [hBU] using hUMapH)
      have hDH : d (i+4)=14 ∨ d (i+4)=15 :=
        small_d_one_u_middle (d (i+4)) (u (i+4))
          (carry d (i+5)) (backCarry d (L+3) (i+5))
          (by simpa only [hLDH,hBD] using hDcH) hDBounds.2 hUBounds
          (by simpa only [hBD] using hDMapH)
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hQT,hST,hDH⟩)))
    · rcases h7 with ⟨_hQT,_hST,hBD,hBU,hBR⟩
      have hRLarge : 9≤r (i+4) :=
        small_reflected_one_lower (r (i+4)) (backCarry r (L+3) (i+5))
          hRcH.2.2.2.2.1
          (by simpa only [hBR] using hRcH.2.2.2.2.2.2.2.1)
      have hULarge : 14≤u (i+4) :=
        small_u_one_r_large (u (i+4)) (r (i+4))
          (carry u (i+5)) (backCarry u (L+3) (i+5))
          (by simpa only [hLUH,hBU] using hUcH) hRLarge
          (by simpa only [hBU] using hUMapH)
      exact False.elim
        (small_d_one_u_large_false (d (i+4)) (u (i+4))
          (carry d (i+5)) (backCarry d (L+3) (i+5))
          (by simpa only [hLDH,hBD] using hDcH) hDBounds.2 hULarge
          (by simpa only [hBD] using hDMapH))
  have hDUnion : d (i+4)=6 ∨ d (i+4)=9 ∨ d (i+4)=11 ∨
      d (i+4)=12 ∨ d (i+4)=13 ∨ d (i+4)=14 ∨ d (i+4)=15 :=
    small_d_union (d (i+4)) (by
      rcases hTransition with h0 | h1 | h2 | h5 | h6
      · exact Or.inl h0.2.2.1
      · exact Or.inl h1.2.2.1
      · rcases h2.2.2 with hSix | hNine
        · exact Or.inr (Or.inl (Or.inl hSix.1))
        · exact Or.inr (Or.inl (Or.inr hNine.1))
      · exact Or.inr (Or.inr (Or.inl h5.2.2))
      · exact Or.inr (Or.inr (Or.inr h6.2.2)))
  have hDNotEight : d (i+4)≠8 := small_d_not_eight (d (i+4)) hDUnion
  have hFcT := column_constraints f L (i+3) hf hTRoom
  have hFPhase :
    ((f (i+3)=6 ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
     (f (i+3)=15 ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1)) := by
    rcases hFBridge with hNine | hEighteen
    · have hFT : f (i+3)=6 :=
        small_f_t_six (f (i+3))
          (by simpa only [hDFifteen] using hNine.2.2.2.2.1)
      have hBFT : backCarry f L (i+3)=0 :=
        small_back_below_nine (f (i+3)) (backCarry f L (i+3))
          (backCarry f L (i+4))
          (by simpa only [hFT] using (by decide : (6 : Nat)≤8))
          hFcT.2.2.2.2.1 hFcT.2.2.2.2.2.2.2.1
      exact Or.inl ⟨hFT,hNine.2.2.2.2.2.2.1,hBFT⟩
    · rcases hEighteen with ⟨hFK,hBFK,hLFT⟩
      have hFMapT : 15+10*(carry f (i+4)+1)=
          f (i+3)+18+1+backCarry f L (i+3) := by
        have h := growing_balance f L (i+3) hf hTPos hTRoom hFG
        rw [hFA (i+3) hTRoom] at h
        simpa only [hTPred,hAT,hFK,hBFK,hLFT,Nat.add_assoc] using h
      exact small_f_fifteen_phase (f (i+3)) (carry f (i+4))
        (backCarry f L (i+3)) (backCarry f L (i+4))
        (by simpa only [hLFT] using hFcT) hFMapT
  have hHNe : i+4≠L := by
    intro hEq
    rcases hFPhase with hSix | hFifteen
    · have hLowZero : carry f L=0 := by simpa only [hEq] using hSix.2.1
      exact (by decide : (1 : Nat)≠0) (hFG.symm.trans hLowZero)
    · have hSymm := hf.2.2.2.1 (i+3) hTRoom
      rw [scalar_boundary_reflection L i hEq] at hSymm
      have hFZeroFifteen : f 0=15 := hSymm.symm.trans hFifteen.1
      have hAZeroSix : a 0=6 :=
        small_outer_fifteen (a 0) (carry f 1) hAZeroBound
          (by simpa only [hFZeroFifteen] using hAOuter)
      have hAHSix : a (i+4)=6 := by
        rw [hEq,hALast,hAZeroSix]
      have hEHTwelve : e (i+4)=12 :=
        small_a_six_e_twelve (e (i+4)) (carry a (i+5))
          (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
          (by simpa only [hAHSix,hLAH] using hAcH)
          (by simpa only [hAHSix] using hAMapH)
      have hDHEight : d (i+4)=8 :=
        small_e_twelve_d_eight (d (i+4)) (carry e (i+5))
          (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
          (by simpa only [hEHTwelve,hLEH] using hEcH)
          (by simpa only [hEHTwelve] using hEMapH)
      exact hDNotEight hDHEight
  have hHR : i+4<L := scalar_h_room L i hTRoom hHNe
  have hFcH := column_constraints f L (i+4) hf hHR
  have hFMapH : a (i+4)+10*carry f (i+5)=
      f (i+4)+6+backCarry f L (i+4) := by
    have h := growing_balance f L (i+4) hf hHPos hHR hFG
    rw [hFA (i+4) hHR] at h
    rcases hFPhase with hSix | hFifteen
    · simpa only [hHPred,hSix.1,hSix.2.1,hSix.2.2,
        Nat.add_zero,Nat.add_assoc] using h
    · apply small_f_normalize (a (i+4)) (carry f (i+5))
        (f (i+4)) (backCarry f L (i+4))
      simpa only [hHPred,hFifteen.1,hFifteen.2.1,hFifteen.2.2,
        Nat.add_assoc] using h
  have hABounds : 5≤a (i+4) ∧ a (i+4)≤16 :=
    small_f_a_bounds (a (i+4)) (f (i+4))
      (carry f (i+5)) (backCarry f L (i+4))
      hFcH.1 hFcH.2.2.1 hFcH.2.2.2.1
      (small_low_relax (f (i+4)) (carry f (i+4)) (carry f (i+5))
        hFcH.2.1 hFcH.2.2.2.2.2.1)
      (small_upper_relax (f (i+4)) (carry f (i+4)) (carry f (i+5))
        hFcH.2.2.2.2.2.2.1)
      hFMapH
  have hGrowProfile :
    ((d (i+4)=6 ∧ e (i+4)=10 ∧ a (i+4)=13 ∧ (f (i+4)=7 ∨ f (i+4)=16)) ∨
     (d (i+4)=9 ∧ e (i+4)=13 ∧
      ((a (i+4)=7 ∧ (f (i+4)=1 ∨ f (i+4)=10)) ∨ (a (i+4)=16 ∧ f (i+4)=9))) ∨
     (d (i+4)=11 ∧ e (i+4)=6 ∧ a (i+4)=9 ∧ (f (i+4)=3 ∨ f (i+4)=12)) ∨
     (d (i+4)=12 ∧ e (i+4)=7 ∧ a (i+4)=10 ∧ (f (i+4)=4 ∨ f (i+4)=13)) ∨
     (d (i+4)=13 ∧ e (i+4)=8 ∧ a (i+4)=11 ∧ (f (i+4)=5 ∨ f (i+4)=14)) ∨
     (d (i+4)=14 ∧ e (i+4)=9 ∧ a (i+4)=12 ∧
      (f (i+4)=6 ∨ f (i+4)=15) ∧ backCarry e (L+2) (i+4)=0) ∨
     (d (i+4)=15 ∧ e (i+4)=9 ∧ a (i+4)=12 ∧
      (f (i+4)=6 ∨ f (i+4)=15) ∧ backCarry e (L+2) (i+4)=1)) := by
    rcases hDUnion with hSix | hNine | hEleven | hTwelve | hThirteen | hFourteen | hFifteen
    · have hEH : e (i+4)=10 :=
        small_e_d_six (e (i+4)) (carry e (i+5))
          (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
          (by simpa only [hLEH] using hEcH) hEBounds
          (by simpa only [hSix] using hEMapH)
      have hAH : a (i+4)=13 :=
        small_a_e_ten (a (i+4)) (carry a (i+5))
          (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
          (by simpa only [hLAH] using hAcH) hABounds
          (by simpa only [hEH] using hAMapH)
      have hFH : f (i+4)=7 ∨ f (i+4)=16 :=
        small_f_a_thirteen (f (i+4)) (carry f (i+4)) (carry f (i+5))
          (backCarry f L (i+4)) (backCarry f L (i+5)) hFcH
          (by simpa only [hAH] using hFMapH)
      exact Or.inl ⟨hSix,hEH,hAH,hFH⟩
    · have hEH : e (i+4)=13 :=
        small_e_d_nine (e (i+4)) (carry e (i+5))
          (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
          (by simpa only [hLEH] using hEcH) hEBounds
          (by simpa only [hNine] using hEMapH)
      have hAH : a (i+4)=7 ∨ a (i+4)=16 :=
        small_a_e_thirteen (a (i+4)) (carry a (i+5))
          (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
          (by simpa only [hLAH] using hAcH) hABounds
          (by simpa only [hEH] using hAMapH)
      rcases hAH with hSeven | hSixteen
      · have hFH : f (i+4)=1 ∨ f (i+4)=10 :=
          small_f_a_seven (f (i+4)) (carry f (i+4)) (carry f (i+5))
            (backCarry f L (i+4)) (backCarry f L (i+5)) hFcH
            (by simpa only [hSeven] using hFMapH)
        exact Or.inr (Or.inl ⟨hNine,hEH,Or.inl ⟨hSeven,hFH⟩⟩)
      · have hFH : f (i+4)=9 :=
          small_f_a_sixteen (f (i+4)) (carry f (i+4)) (carry f (i+5))
            (backCarry f L (i+4)) (backCarry f L (i+5)) hFcH
            (by simpa only [hSixteen] using hFMapH)
        exact Or.inr (Or.inl ⟨hNine,hEH,Or.inr ⟨hSixteen,hFH⟩⟩)
    · have hEH : e (i+4)=6 ∨ e (i+4)=15 :=
        small_e_d_eleven (e (i+4)) (carry e (i+5))
          (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
          (by simpa only [hLEH] using hEcH) hEBounds
          (by simpa only [hEleven] using hEMapH)
      rcases small_a_e_six_fifteen (a (i+4)) (e (i+4))
          (carry a (i+5)) (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
          (by simpa only [hLAH] using hAcH) hABounds hEH hAMapH with ⟨hESix,hANine⟩
      have hFH : f (i+4)=3 ∨ f (i+4)=12 :=
        small_f_a_nine (f (i+4)) (carry f (i+4)) (carry f (i+5))
          (backCarry f L (i+4)) (backCarry f L (i+5)) hFcH
          (by simpa only [hANine] using hFMapH)
      exact Or.inr (Or.inr (Or.inl ⟨hEleven,hESix,hANine,hFH⟩))
    · have hEH : e (i+4)=7 :=
        small_e_d_twelve (e (i+4)) (carry e (i+5))
          (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
          (by simpa only [hLEH] using hEcH) hEBounds
          (by simpa only [hTwelve] using hEMapH)
      have hAH : a (i+4)=10 :=
        small_a_e_seven (a (i+4)) (carry a (i+5))
          (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
          (by simpa only [hLAH] using hAcH) hABounds
          (by simpa only [hEH] using hAMapH)
      have hFH : f (i+4)=4 ∨ f (i+4)=13 :=
        small_f_a_ten (f (i+4)) (carry f (i+4)) (carry f (i+5))
          (backCarry f L (i+4)) (backCarry f L (i+5)) hFcH
          (by simpa only [hAH] using hFMapH)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hTwelve,hEH,hAH,hFH⟩)))
    · have hEH : e (i+4)=8 :=
        small_e_d_thirteen (e (i+4)) (carry e (i+5))
          (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
          (by simpa only [hLEH] using hEcH) hEBounds
          (by simpa only [hThirteen] using hEMapH)
      have hAH : a (i+4)=11 :=
        small_a_e_eight (a (i+4)) (carry a (i+5))
          (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
          (by simpa only [hLAH] using hAcH) hABounds
          (by simpa only [hEH] using hAMapH)
      have hFH : f (i+4)=5 ∨ f (i+4)=14 :=
        small_f_a_eleven (f (i+4)) (carry f (i+4)) (carry f (i+5))
          (backCarry f L (i+4)) (backCarry f L (i+5)) hFcH
          (by simpa only [hAH] using hFMapH)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hThirteen,hEH,hAH,hFH⟩))))
    · rcases small_e_d_fourteen (e (i+4)) (carry e (i+5))
          (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
          (by simpa only [hLEH] using hEcH) hEBounds
          (by simpa only [hFourteen] using hEMapH) with ⟨hEH,hBEH⟩
      have hAH : a (i+4)=12 :=
        small_a_e_nine (a (i+4)) (carry a (i+5))
          (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
          (by simpa only [hLAH] using hAcH) hABounds
          (by simpa only [hEH] using hAMapH)
      have hFH : f (i+4)=6 ∨ f (i+4)=15 :=
        small_f_a_twelve (f (i+4)) (carry f (i+4)) (carry f (i+5))
          (backCarry f L (i+4)) (backCarry f L (i+5)) hFcH
          (by simpa only [hAH] using hFMapH)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨hFourteen,hEH,hAH,hFH,hBEH⟩)))))
    · rcases small_e_d_fifteen (e (i+4)) (carry e (i+5))
          (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
          (by simpa only [hLEH] using hEcH) hEBounds
          (by simpa only [hFifteen] using hEMapH) with ⟨hEH,hBEH⟩
      have hAH : a (i+4)=12 :=
        small_a_e_nine (a (i+4)) (carry a (i+5))
          (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
          (by simpa only [hLAH] using hAcH) hABounds
          (by simpa only [hEH] using hAMapH)
      have hFH : f (i+4)=6 ∨ f (i+4)=15 :=
        small_f_a_twelve (f (i+4)) (carry f (i+4)) (carry f (i+5))
          (backCarry f L (i+4)) (backCarry f L (i+5)) hFcH
          (by simpa only [hAH] using hFMapH)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨hFifteen,hEH,hAH,hFH,hBEH⟩)))))
  have hGuardRestriction :
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) →
      q (i+3)=2 → d (i+4)=6) := by
    intro hGuardH hQTwo
    rcases hTransition with h0 | h1 | h2 | h5 | h6
    · exact False.elim ((by decide : (0 : Nat)≠2) (h0.1.symm.trans hQTwo))
    · exact False.elim ((by decide : (1 : Nat)≠2) (h1.1.symm.trans hQTwo))
    · rcases h2.2.2 with hSix | hNine
      · exact hSix.1
      · exact False.elim
          (small_guard_two_three_false (s (i+4)) (backCarry s (L+4) (i+5))
            (carry v (i+4)+backCarry v (L+4) (i+5)) hNine.2.2.2.2.1
            (by simpa only [hLSH] using hGuardH))
    · exact False.elim ((by decide : (5 : Nat)≠2) (h5.1.symm.trans hQTwo))
    · exact False.elim ((by decide : (6 : Nat)≠2) (h6.1.symm.trans hQTwo))
  exact ⟨hHR,⟨hAT,hET⟩,hFPhase,hTransition,hGrowProfile,
    ⟨hQMapH,hSMapH⟩,hGuardRestriction⟩

#print axioms three_growing_zero_following_b_fifteen_next_restriction

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBFifteenNext
