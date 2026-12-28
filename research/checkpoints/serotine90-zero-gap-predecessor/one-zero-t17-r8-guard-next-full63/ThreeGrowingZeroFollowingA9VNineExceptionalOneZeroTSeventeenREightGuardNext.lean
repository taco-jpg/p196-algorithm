import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenNext

/-!
SOURCE_ONLY_UNCOMPILED. Root179 / CurrentGaps433.
Original63 and the whole3a3eed next-T17 result are preserved.
D_T17, R_T8 and the guard at T=i+7 are returned conditional inlets.
The guarded branch has thirteen SAME D/U/R/Q/S rows at X=i+8,
with exact S/V correlations, E/A ports and both retained F offsets.
D_X9 is deliberately retained with its next-column obstruction ports.
No guardX, guardY, native admission or original196 occurrence is claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenREightGuardNext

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

private theorem scalar_growing_index (L i : Nat)
    (hi0 : 0 < i) (hi : i < L) :
    L - i + 1 = L - (i - 1) := by
  omega

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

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

private theorem scalar_nongrowing_index (L i : Nat) :
    L - 1 - i = L - (i + 1) := by
  omega

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind := scalar_nongrowing_index L i
  rw [hind] at he
  exact he

private theorem next_t_indices (L i : Nat) (hT : i+7<L) :
    0<i+7 ∧ i+7<L+1 ∧ i+7<L+2 ∧ i+7<L+3 ∧ i+7<L+4 ∧
    i+7-1=i+6 := by
  omega

private theorem next_n_indices (L i : Nat) (hN : i+8<L) :
    0<i+8 ∧ i+8<L+1 ∧ i+8<L+2 ∧ i+8<L+3 ∧ i+8<L+4 ∧
    i+8-1=i+7 := by
  omega

private theorem small_cancel_ten (x y c : Nat)
    (h : x+10*(c+1)=y+10) : x+10*c=y := by
  omega

private theorem small_normalize_twelve (y x c b : Nat)
    (h : y+10*(c+1)=x+12+1+b) : y+10*c=x+3+b := by
  omega

private theorem small_normalize_fourteen (y x c b : Nat)
    (h : y+10*(c+1)=x+14+1+b) : y+10*c=x+5+b := by
  omega

private theorem small_back_one_lower (x n : Nat)
    (hn : n≤1) (h : 10≤x+n) : 9≤x := by
  omega

private theorem r8_guard_value (s : Nat)
    (hs : s=8 ∨ s=9) (hGuard : s%5≠3) : s=9 := by
  omega

private theorem r8_guard_bits (b c : Nat)
    (hb : b≤1) (hc : c≤1)
    (h : b=2 ∨ (b=1 ∧ 1≤c)) : b=1 ∧ c=1 := by
  omega

private theorem r8_nine_column (c b : Nat)
    (h : ScalarColumn 9 0 c b 1) : c=0 ∧ b=1 := by
  rcases h with ⟨_,_,_,hb,_,hLow,_,_,hUpper⟩
  omega

private theorem r8_nine_back_column (c b : Nat)
    (h : ScalarColumn 9 0 c 1 b) : c=0 ∧ b=1 := by
  rcases h with ⟨_,_,_,_,hb,hLow,_,hBack,_⟩
  omega

private theorem r8_q_eighteen (q : Nat) (h : 9+9=q) : q=18 := by
  omega

private theorem r8_r_back_one (b : Nat) (h : 18=2*8+1+b) : b=1 := by
  omega

private theorem r8_nine_image (v : Nat) (h : v+10=2*9+1) : v=9 := by
  omega

private theorem r8_s_v_range (s v c b : Nat)
    (hS : ScalarColumn s 0 c 1 b) (hV : 9≤v)
    (hMap : v+10*(c+1)=2*s+b) :
    (s=9 ∧ v=9 ∧ c=0 ∧ b=1) ∨
    (14≤s ∧ s≤18 ∧ c=1 ∧ v+20=2*s+b) := by
  rcases hS with ⟨hs,_,hc,_,hb,hLow,hUpper,hBack,_⟩
  omega

private theorem r8_q_s_cases (q s c b n : Nat)
    (hQ : ScalarColumn q 1 c b n)
    (hS : s=9 ∨ 14≤s)
    (hMap : s+10*(c+1)=q+18+1+b) :
    (q=0 ∧ s=9 ∧ c=0 ∧ b=0) ∨
    (5≤q ∧ q≤8 ∧ s=q+9 ∧ c=0 ∧ b=0) ∨
    ((q=9 ∨ 14≤q) ∧ s=q ∧ c=1 ∧ b=1) := by
  rcases hQ with ⟨hq,_,hc,hb,hn,hLow,hUpper,hBack,hBackUpper⟩
  rcases hS with hNine | hHigh <;> omega

private theorem r8_r_q_rows (r q s c b : Nat)
    (hR : ScalarColumn r 0 c 1 b)
    (hQS : (q=0 ∧ s=9) ∨ (5≤q ∧ q≤8 ∧ s=q+9) ∨
      ((q=9 ∨ 14≤q) ∧ s=q))
    (hMap : q+10*(c+1)=2*r+b) :
    (r=9 ∧ q=9 ∧ s=9) ∨
    (r=10 ∧ q=0 ∧ s=9) ∨
    (r=12 ∧ q=5 ∧ s=14) ∨
    (r=13 ∧ q=6 ∧ s=15) ∨
    (r=13 ∧ q=7 ∧ s=16) ∨
    (r=14 ∧ q=8 ∧ s=17) ∨
    (r=14 ∧ q=9 ∧ s=9) ∨
    (r=17 ∧ q=14 ∧ s=14) ∨
    (r=17 ∧ q=15 ∧ s=15) ∨
    (r=18 ∧ q=16 ∧ s=16) ∨
    (r=18 ∧ q=17 ∧ s=17) := by
  rcases hR with ⟨hr,_,hc,_,hb,hLow,hUpper,hBack,_⟩
  rcases hQS with hZero | hLowQ | hHighQ <;> omega

private theorem r8_r_values (r q s : Nat)
    (h : (r=9 ∧ q=9 ∧ s=9) ∨
    (r=10 ∧ q=0 ∧ s=9) ∨
    (r=12 ∧ q=5 ∧ s=14) ∨
    (r=13 ∧ q=6 ∧ s=15) ∨
    (r=13 ∧ q=7 ∧ s=16) ∨
    (r=14 ∧ q=8 ∧ s=17) ∨
    (r=14 ∧ q=9 ∧ s=9) ∨
    (r=17 ∧ q=14 ∧ s=14) ∨
    (r=17 ∧ q=15 ∧ s=15) ∨
    (r=18 ∧ q=16 ∧ s=16) ∨
    (r=18 ∧ q=17 ∧ s=17)) :
    r=9 ∨ r=10 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=17 ∨ r=18 := by
  omega

private theorem r8_u_r_rows (u r c b : Nat)
    (hU : ScalarColumn u 1 c 0 b)
    (hR : r=9 ∨ r=10 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=17 ∨ r=18)
    (hMap : r+10*c=2*u+1+b) :
    (u=4 ∧ (r=9 ∨ r=10)) ∨ (u=5 ∧ r=12) ∨
    (u=6 ∧ (r=13 ∨ r=14)) ∨ (u=8 ∧ (r=17 ∨ r=18)) ∨
    (u=9 ∧ r=9) := by
  rcases hU with ⟨_,_,hc,_,hb,hLow,hUpper,_,hBackUpper⟩
  omega

private theorem r8_u_values (u r : Nat)
    (h : (u=4 ∧ (r=9 ∨ r=10)) ∨ (u=5 ∧ r=12) ∨
      (u=6 ∧ (r=13 ∨ r=14)) ∨ (u=8 ∧ (r=17 ∨ r=18)) ∨
      (u=9 ∧ r=9)) : u=4 ∨ u=5 ∨ u=6 ∨ u=8 ∨ u=9 := by
  omega

private theorem r8_d_u_rows (d u c b : Nat)
    (hD : ScalarColumn d 1 c 0 b)
    (hU : u=4 ∨ u=5 ∨ u=6 ∨ u=8 ∨ u=9)
    (hMap : u+10*c=2*d+1+b) :
    (d=1 ∧ u=4) ∨ (d=2 ∧ (u=5 ∨ u=6)) ∨
    (d=3 ∧ u=8) ∨ (d=4 ∧ u=9) ∨ (d=9 ∧ u=9) := by
  rcases hD with ⟨_,_,hc,_,hb,hLow,hUpper,_,hBackUpper⟩
  omega

private theorem r8_correlated_rows (d u r q s : Nat)
    (hDU : (d=1 ∧ u=4) ∨ (d=2 ∧ (u=5 ∨ u=6)) ∨
      (d=3 ∧ u=8) ∨ (d=4 ∧ u=9) ∨ (d=9 ∧ u=9))
    (hUR : (u=4 ∧ (r=9 ∨ r=10)) ∨ (u=5 ∧ r=12) ∨
      (u=6 ∧ (r=13 ∨ r=14)) ∨ (u=8 ∧ (r=17 ∨ r=18)) ∨
      (u=9 ∧ r=9))
    (hRQS : (r=9 ∧ q=9 ∧ s=9) ∨
    (r=10 ∧ q=0 ∧ s=9) ∨
    (r=12 ∧ q=5 ∧ s=14) ∨
    (r=13 ∧ q=6 ∧ s=15) ∨
    (r=13 ∧ q=7 ∧ s=16) ∨
    (r=14 ∧ q=8 ∧ s=17) ∨
    (r=14 ∧ q=9 ∧ s=9) ∨
    (r=17 ∧ q=14 ∧ s=14) ∨
    (r=17 ∧ q=15 ∧ s=15) ∨
    (r=18 ∧ q=16 ∧ s=16) ∨
    (r=18 ∧ q=17 ∧ s=17)) :
    (d=1 ∧ u=4 ∧ r=9 ∧ q=9 ∧ s=9) ∨
    (d=1 ∧ u=4 ∧ r=10 ∧ q=0 ∧ s=9) ∨
    (d=2 ∧ u=5 ∧ r=12 ∧ q=5 ∧ s=14) ∨
    (d=2 ∧ u=6 ∧ r=13 ∧ q=6 ∧ s=15) ∨
    (d=2 ∧ u=6 ∧ r=13 ∧ q=7 ∧ s=16) ∨
    (d=2 ∧ u=6 ∧ r=14 ∧ q=8 ∧ s=17) ∨
    (d=2 ∧ u=6 ∧ r=14 ∧ q=9 ∧ s=9) ∨
    (d=3 ∧ u=8 ∧ r=17 ∧ q=14 ∧ s=14) ∨
    (d=3 ∧ u=8 ∧ r=17 ∧ q=15 ∧ s=15) ∨
    (d=3 ∧ u=8 ∧ r=18 ∧ q=16 ∧ s=16) ∨
    (d=3 ∧ u=8 ∧ r=18 ∧ q=17 ∧ s=17) ∨
    (d=4 ∧ u=9 ∧ r=9 ∧ q=9 ∧ s=9) ∨
    (d=9 ∧ u=9 ∧ r=9 ∧ q=9 ∧ s=9) := by
  rcases hDU with hOne | hTwo | hThree | hFour | hNine <;> omega

private theorem r8_d_values (d u : Nat)
    (h : (d=1 ∧ u=4) ∨ (d=2 ∧ (u=5 ∨ u=6)) ∨
      (d=3 ∧ u=8) ∨ (d=4 ∧ u=9) ∨ (d=9 ∧ u=9)) :
    d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=9 := by
  omega

private theorem r8_s_values (r q s : Nat)
    (h : (r=9 ∧ q=9 ∧ s=9) ∨
    (r=10 ∧ q=0 ∧ s=9) ∨
    (r=12 ∧ q=5 ∧ s=14) ∨
    (r=13 ∧ q=6 ∧ s=15) ∨
    (r=13 ∧ q=7 ∧ s=16) ∨
    (r=14 ∧ q=8 ∧ s=17) ∨
    (r=14 ∧ q=9 ∧ s=9) ∨
    (r=17 ∧ q=14 ∧ s=14) ∨
    (r=17 ∧ q=15 ∧ s=15) ∨
    (r=18 ∧ q=16 ∧ s=16) ∨
    (r=18 ∧ q=17 ∧ s=17)) :
    s=9 ∨ s=14 ∨ s=15 ∨ s=16 ∨ s=17 := by
  omega

private theorem r8_q_upper (r q s : Nat)
    (h : (r=9 ∧ q=9 ∧ s=9) ∨
    (r=10 ∧ q=0 ∧ s=9) ∨
    (r=12 ∧ q=5 ∧ s=14) ∨
    (r=13 ∧ q=6 ∧ s=15) ∨
    (r=13 ∧ q=7 ∧ s=16) ∨
    (r=14 ∧ q=8 ∧ s=17) ∨
    (r=14 ∧ q=9 ∧ s=9) ∨
    (r=17 ∧ q=14 ∧ s=14) ∨
    (r=17 ∧ q=15 ∧ s=15) ∨
    (r=18 ∧ q=16 ∧ s=16) ∨
    (r=18 ∧ q=17 ∧ s=17)) : q≤17 := by
  omega

private theorem r8_e_ports (d e c n : Nat)
    (hE : ScalarColumn e 0 c 1 n)
    (hD : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=9)
    (hMap : d+10*c=e) :
    (d=9 ∧ e=9 ∧ c=0) ∨
    ((d=1 ∨ d=2 ∨ d=3 ∨ d=4) ∧ e=d+10 ∧ c=1) := by
  rcases hE with ⟨he,_,hc,_,hn,_,_,hBack,_⟩
  omega

private theorem r8_output_lower (x y c l b k : Nat)
    (hl : l≤1) (hLow : 10*c≤x+l)
    (hMap : y+10*c=x+k+b) : k≤y+1 := by
  omega

private theorem r8_a_lower (a k : Nat)
    (hk : 3≤k) (h : k≤a+1) : 2≤a := by
  omega

private theorem r8_a_nine (a c b n : Nat)
    (hA : ScalarColumn a 0 c b n) (ha : 2≤a)
    (hMap : 9+10*c=a+8+b) :
    a=10 ∧ c=1 ∧ b=1 := by
  rcases hA with ⟨_,_,hc,hb,hn,hLow,hUpper,hBack,hBackUpper⟩
  omega

private theorem r8_a_high (a e c b n : Nat)
    (hA : ScalarColumn a 0 c b n) (he : 11≤e ∧ e≤14)
    (hMap : e+10*c=a+8+b) :
    (a+8=e ∧ c=0 ∧ b=0) ∨ (a=e+1 ∧ c=1 ∧ b=1) := by
  rcases hA with ⟨_,_,hc,hb,hn,hLow,hUpper,hBack,hBackUpper⟩
  omega

private theorem r8_e_small_bounds (d e : Nat)
    (hd : d=1 ∨ d=2 ∨ d=3 ∨ d=4)
    (he : e=d+10) : 11≤e ∧ e≤14 := by
  omega

private theorem r8_s_v_profiles (s v c b k n : Nat)
    (hS : ScalarColumn s 0 c 1 b)
    (hV : ScalarColumn v 0 k 1 n)
    (hs : s=9 ∨ s=14 ∨ s=15 ∨ s=16 ∨ s=17)
    (hMap : v+10*(c+1)=2*s+b) :
    (s=9 ∧ v=9 ∧ b=1 ∧ n=1 ∧ c=0 ∧ k=0) ∨
    (s=14 ∧ v=9 ∧ b=1 ∧ n=1 ∧ c=1 ∧ k=0) ∨
    (s=15 ∧ v=10+b ∧ c=1 ∧ k=1) ∨
    (s=16 ∧ v=12+b ∧ c=1 ∧ k=1) ∨
    (s=17 ∧ v=14+b ∧ c=1 ∧ k=1) := by
  rcases hS with ⟨_,_,hc,_,hb,hSLow,hSUpper,hSBack,_⟩
  rcases hV with ⟨_,_,hk,_,hn,hVLow,hVUpper,hVBack,_⟩
  rcases hs with hNine | hFourteen | hFifteen | hSixteen | hSeventeen <;> omega

private theorem r8_d_nine_row (d u r q s : Nat)
    (hd : d=9) (h : (d=1 ∧ u=4 ∧ r=9 ∧ q=9 ∧ s=9) ∨
    (d=1 ∧ u=4 ∧ r=10 ∧ q=0 ∧ s=9) ∨
    (d=2 ∧ u=5 ∧ r=12 ∧ q=5 ∧ s=14) ∨
    (d=2 ∧ u=6 ∧ r=13 ∧ q=6 ∧ s=15) ∨
    (d=2 ∧ u=6 ∧ r=13 ∧ q=7 ∧ s=16) ∨
    (d=2 ∧ u=6 ∧ r=14 ∧ q=8 ∧ s=17) ∨
    (d=2 ∧ u=6 ∧ r=14 ∧ q=9 ∧ s=9) ∨
    (d=3 ∧ u=8 ∧ r=17 ∧ q=14 ∧ s=14) ∨
    (d=3 ∧ u=8 ∧ r=17 ∧ q=15 ∧ s=15) ∨
    (d=3 ∧ u=8 ∧ r=18 ∧ q=16 ∧ s=16) ∨
    (d=3 ∧ u=8 ∧ r=18 ∧ q=17 ∧ s=17) ∨
    (d=4 ∧ u=9 ∧ r=9 ∧ q=9 ∧ s=9) ∨
    (d=9 ∧ u=9 ∧ r=9 ∧ q=9 ∧ s=9)) :
    u=9 ∧ r=9 ∧ q=9 ∧ s=9 := by
  omega

private theorem r8_s_nine_ports (v c b : Nat)
    (hS : ScalarColumn 9 0 c 1 b)
    (hMap : v+10*(c+1)=2*9+b) :
    v=9 ∧ c=0 ∧ b=1 := by
  rcases hS with ⟨_,_,_,_,hb,hLow,_,hBack,_⟩
  omega

private theorem r8_q_nine_ports (c b n : Nat)
    (hQ : ScalarColumn 9 1 c b n)
    (hMap : 9+10*(c+1)=9+18+1+b) : c=1 ∧ b=1 := by
  rcases hQ with ⟨_,_,hc,hb,_,_,hUpper,_,_⟩
  omega

theorem three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r_eight_guard_next (f a e d : Nat → Nat) (L i : Nat)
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
    (hSHOne : s (i+4)=1) (hSKZero : s (i+5)=0) :
    (((((((i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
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
      s (i+5)=0 ∧ v (i+5)=0 ∧ a (i+5)=6 ∧ e (i+5)=11) ∧
    backCarry v (L+4) (i+5)=0 ∧ i+7<L ∧
    (d (i+6)=9 ∧ u (i+6)=9 ∧ r (i+6)=9 ∧ q (i+6)=9 ∧ s (i+6)=0) ∧
    v (i+6)=backCarry s (L+4) (i+7) ∧ v (i+6)≤1 ∧
    (carry d (i+6)=0 ∧ carry u (i+6)=0 ∧ carry r (i+6)=1 ∧
      carry q (i+6)=1 ∧ carry s (i+6)=0 ∧ carry v (i+6)=0) ∧
    (backCarry d (L+3) (i+6)=1 ∧ backCarry u (L+3) (i+6)=1 ∧
      backCarry r (L+3) (i+6)=0 ∧ backCarry q (L+3) (i+6)=1 ∧
      backCarry s (L+4) (i+6)=0 ∧ backCarry v (L+4) (i+6)=0) ∧
    (carry d (i+7)=0 ∧ carry u (i+7)=0 ∧ carry r (i+7)=1 ∧
      carry q (i+7)=1 ∧ carry s (i+7)=0 ∧ carry v (i+7)=0) ∧
    (backCarry d (L+3) (i+7)=1 ∧ backCarry u (L+3) (i+7)=1 ∧
      backCarry r (L+3) (i+7)=0 ∧ backCarry q (L+3) (i+7)=1) ∧
    (backCarry s (L+4) (i+7)≤1 ∧ backCarry v (L+4) (i+7)≤1) ∧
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
             (f (i+6)=a (i+6)+2 ∧ carry f (i+7)=1 ∧ backCarry f L (i+6)=1)))) ∧ f (i+6)≤14) ∧
    (9≤d (i+7) ∧ 9≤u (i+7) ∧ u (i+7)≤14 ∧
      r (i+7)≤9 ∧ 9≤q (i+7) ∧ q (i+7)≤18 ∧ s (i+7)≤9) ∧
    carry q (i+8)=1 ∧
    (backCarry d (L+3) (i+8)≤1 ∧ backCarry u (L+3) (i+8)≤1 ∧
      backCarry r (L+3) (i+8)≤1 ∧ backCarry q (L+3) (i+8)≤1) ∧
    (u (i+7)+10*(carry d (i+8)+1)=
        2*d (i+7)+backCarry d (L+3) (i+8) ∧
      r (i+7)+10*(carry u (i+8)+1)=
        2*u (i+7)+backCarry u (L+3) (i+8) ∧
      q (i+7)+10*carry r (i+8)=
        2*r (i+7)+1+backCarry r (L+3) (i+8) ∧
      s (i+7)+9=q (i+7)) ∧
    (d (i+7)=9 ∨ d (i+7)=14 ∨ d (i+7)=16 ∨ d (i+7)=17) ∧
    ((d (i+7)=9 ∧ u (i+7)=9 ∧ r (i+7)=9 ∧ q (i+7)=9 ∧ s (i+7)=0 ∧
       carry d (i+8)=0 ∧ carry u (i+8)=0 ∧ carry r (i+8)=1 ∧
       backCarry d (L+3) (i+8)=1 ∧ backCarry u (L+3) (i+8)=1 ∧
       backCarry r (L+3) (i+8)=0 ∧ backCarry q (L+3) (i+8)=1) ∨
     (d (i+7)=14 ∧ u (i+7)=9 ∧ r (i+7)=9 ∧ q (i+7)=9 ∧ s (i+7)=0 ∧
       carry d (i+8)=1 ∧ carry u (i+8)=0 ∧ carry r (i+8)=1 ∧
       backCarry d (L+3) (i+8)=1 ∧ backCarry u (L+3) (i+8)=1 ∧
       backCarry r (L+3) (i+8)=0 ∧ backCarry q (L+3) (i+8)=1) ∨
     (d (i+7)=16 ∧ (u (i+7)=12 ∨ u (i+7)=13) ∧
       4≤r (i+7) ∧ r (i+7)≤7 ∧ 9≤q (i+7) ∧ q (i+7)≤16 ∧ s (i+7)≤7 ∧
       carry d (i+8)=1 ∧ carry u (i+8)=1 ∧ carry r (i+8)=0) ∨
     (d (i+7)=17 ∧ u (i+7)=14 ∧
       carry d (i+8)=1 ∧ carry u (i+8)=1 ∧ backCarry d (L+3) (i+8)=0 ∧
       ((r (i+7)=8 ∧ (q (i+7)=17 ∨ q (i+7)=18) ∧
           (s (i+7)=8 ∨ s (i+7)=9) ∧ carry r (i+8)=0 ∧
           backCarry u (L+3) (i+8)=0) ∨
        (r (i+7)=9 ∧ q (i+7)=9 ∧ s (i+7)=0 ∧ carry r (i+8)=1 ∧
           backCarry u (L+3) (i+8)=1 ∧ backCarry r (L+3) (i+8)=0 ∧
           backCarry q (L+3) (i+8)=1))))) ∧
    ((d (i+7)=14 ∨ d (i+7)=16 ∨ d (i+7)=17) →
      e (i+6)=7 ∧ a (i+6)=10) ∧
    (d (i+7)=14 → e (i+7)=7 ∧ (a (i+7)=6 ∨ a (i+7)=15)) ∧
    ((d (i+7)=16 ∨ d (i+7)=17) → e (i+7)=9 ∧ a (i+7)=8)) ∧
    (d (i+7)=17 → i+8<L ∧ e (i+7)=9 ∧ a (i+7)=8 ∧
    (carry e (i+7)=0 ∧ carry e (i+8)=0 ∧
      backCarry e (L+2) (i+7)=1 ∧ backCarry e (L+2) (i+8)=1) ∧
    (carry a (i+7)=1 ∧ carry a (i+8)=0 ∧ backCarry a (L+1) (i+7)=0) ∧
    ((a (i+4)=5 ∧
      ((f (i+7)=3 ∧ carry f (i+8)=0 ∧ backCarry f L (i+7)=0) ∨
       (f (i+7)=12 ∧ carry f (i+8)=1 ∧ backCarry f L (i+7)=1))) ∨
     (a (i+4)=14 ∧
      ((f (i+7)=5 ∧ carry f (i+8)=0 ∧ backCarry f L (i+7)=0) ∨
       (f (i+7)=14 ∧ carry f (i+8)=1 ∧ backCarry f L (i+7)=1)))) ∧
    (r (i+7)=9 → i+9<L ∧
    ((d (i+8)=5 ∧ e (i+8)=15 ∧ a (i+8)=7) ∨
     (d (i+8)=6 ∧ e (i+8)=16 ∧ a (i+8)=8)) ∧
    (carry e (i+9)=1 ∧ carry a (i+9)=0 ∧ backCarry a (L+1) (i+8)=0) ∧
    (carry d (i+9)=0 ∧ carry u (i+9)=1 ∧ carry q (i+9)=1) ∧
    (11≤u (i+8) ∧ u (i+8)≤14 ∧ 4≤r (i+8) ∧ r (i+8)≤9 ∧
      9≤q (i+8) ∧ q (i+8)≤18 ∧ s (i+8)≤9) ∧
    (backCarry d (L+3) (i+8)=0 ∧ backCarry u (L+3) (i+8)=1 ∧
      backCarry r (L+3) (i+8)=0 ∧ backCarry q (L+3) (i+8)=1) ∧
    (carry s (i+8)=0 ∧ carry v (i+8)=0 ∧
      backCarry s (L+4) (i+7)=0 ∧ backCarry v (L+4) (i+7)=0 ∧
      v (i+7)=backCarry s (L+4) (i+8) ∧ carry s (i+9)=0) ∧
    (u (i+8)=2*d (i+8)+1+backCarry d (L+3) (i+9) ∧
      r (i+8)+20=2*u (i+8)+1+backCarry u (L+3) (i+9) ∧
      q (i+8)+10*carry r (i+9)=2*r (i+8)+1+backCarry r (L+3) (i+9) ∧
      s (i+8)+9=q (i+8) ∧
      v (i+8)+10*backCarry s (L+4) (i+8)=
        2*s (i+8)+backCarry s (L+4) (i+9)) ∧
    ((a (i+4)=5 ∧
      ((f (i+8)+3=a (i+8) ∧ carry f (i+9)=0 ∧ backCarry f L (i+8)=0) ∨
       (f (i+8)=a (i+8)+6 ∧ carry f (i+9)=1 ∧ backCarry f L (i+8)=1))) ∨
     (a (i+4)=14 ∧
      ((f (i+8)+5=a (i+8) ∧ carry f (i+9)=0 ∧ backCarry f L (i+8)=0) ∨
       (f (i+8)=a (i+8)+4 ∧ carry f (i+9)=1 ∧ backCarry f L (i+8)=1)))) ∧ f (i+8)≤14))) ∧
    (d (i+7)=17 → i+8<L ∧
    (r (i+7)=8 → (s (i+7)=8 ∨ s (i+7)=9) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) → i+8<L ∧ q (i+7)=18 ∧ s (i+7)=9 ∧ v (i+7)=9 ∧
    (carry s (i+8)=0 ∧ carry v (i+8)=0 ∧
      backCarry s (L+4) (i+7)=1 ∧ backCarry v (L+4) (i+7)=1 ∧
      backCarry s (L+4) (i+8)=1 ∧ backCarry v (L+4) (i+8)=1) ∧
    (carry d (i+8)=1 ∧ carry u (i+8)=1 ∧ carry r (i+8)=0 ∧ carry q (i+8)=1 ∧
      backCarry d (L+3) (i+8)=0 ∧ backCarry u (L+3) (i+8)=0 ∧
      backCarry r (L+3) (i+8)=1) ∧
    (d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3 ∨ d (i+8)=4 ∨ d (i+8)=9) ∧
    ((d (i+8)=1 ∧ u (i+8)=4 ∧ r (i+8)=9 ∧ q (i+8)=9 ∧ s (i+8)=9) ∨
      (d (i+8)=1 ∧ u (i+8)=4 ∧ r (i+8)=10 ∧ q (i+8)=0 ∧ s (i+8)=9) ∨
      (d (i+8)=2 ∧ u (i+8)=5 ∧ r (i+8)=12 ∧ q (i+8)=5 ∧ s (i+8)=14) ∨
      (d (i+8)=2 ∧ u (i+8)=6 ∧ r (i+8)=13 ∧ q (i+8)=6 ∧ s (i+8)=15) ∨
      (d (i+8)=2 ∧ u (i+8)=6 ∧ r (i+8)=13 ∧ q (i+8)=7 ∧ s (i+8)=16) ∨
      (d (i+8)=2 ∧ u (i+8)=6 ∧ r (i+8)=14 ∧ q (i+8)=8 ∧ s (i+8)=17) ∨
      (d (i+8)=2 ∧ u (i+8)=6 ∧ r (i+8)=14 ∧ q (i+8)=9 ∧ s (i+8)=9) ∨
      (d (i+8)=3 ∧ u (i+8)=8 ∧ r (i+8)=17 ∧ q (i+8)=14 ∧ s (i+8)=14) ∨
      (d (i+8)=3 ∧ u (i+8)=8 ∧ r (i+8)=17 ∧ q (i+8)=15 ∧ s (i+8)=15) ∨
      (d (i+8)=3 ∧ u (i+8)=8 ∧ r (i+8)=18 ∧ q (i+8)=16 ∧ s (i+8)=16) ∨
      (d (i+8)=3 ∧ u (i+8)=8 ∧ r (i+8)=18 ∧ q (i+8)=17 ∧ s (i+8)=17) ∨
      (d (i+8)=4 ∧ u (i+8)=9 ∧ r (i+8)=9 ∧ q (i+8)=9 ∧ s (i+8)=9) ∨
      (d (i+8)=9 ∧ u (i+8)=9 ∧ r (i+8)=9 ∧ q (i+8)=9 ∧ s (i+8)=9)) ∧
    ((d (i+8)=9 ∧ e (i+8)=9 ∧ a (i+8)=10 ∧ carry e (i+9)=0 ∧
        carry a (i+9)=1 ∧ backCarry a (L+1) (i+8)=1) ∨
      ((d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3 ∨ d (i+8)=4) ∧
        e (i+8)=d (i+8)+10 ∧ carry e (i+9)=1 ∧
        ((a (i+8)+8=e (i+8) ∧ carry a (i+9)=0 ∧ backCarry a (L+1) (i+8)=0) ∨
         (a (i+8)=e (i+8)+1 ∧ carry a (i+9)=1 ∧ backCarry a (L+1) (i+8)=1)))) ∧
    ((a (i+4)=5 ∧ a (i+8)+10*carry f (i+9)=
          f (i+8)+3+backCarry f L (i+8)) ∨
      (a (i+4)=14 ∧ a (i+8)+10*carry f (i+9)=
          f (i+8)+5+backCarry f L (i+8))) ∧
    ((s (i+8)=9 ∧ v (i+8)=9 ∧ backCarry s (L+4) (i+9)=1 ∧
       backCarry v (L+4) (i+9)=1 ∧ carry s (i+9)=0 ∧ carry v (i+9)=0) ∨
      (s (i+8)=14 ∧ v (i+8)=9 ∧ backCarry s (L+4) (i+9)=1 ∧
       backCarry v (L+4) (i+9)=1 ∧ carry s (i+9)=1 ∧ carry v (i+9)=0) ∨
      (s (i+8)=15 ∧ v (i+8)=10+backCarry s (L+4) (i+9) ∧
       carry s (i+9)=1 ∧ carry v (i+9)=1) ∨
      (s (i+8)=16 ∧ v (i+8)=12+backCarry s (L+4) (i+9) ∧
       carry s (i+9)=1 ∧ carry v (i+9)=1) ∨
      (s (i+8)=17 ∧ v (i+8)=14+backCarry s (L+4) (i+9) ∧
       carry s (i+9)=1 ∧ carry v (i+9)=1)) ∧
    (u (i+8)+10*carry d (i+9)=2*d (i+8)+1+backCarry d (L+3) (i+9) ∧
      r (i+8)+10*carry u (i+9)=2*u (i+8)+1+backCarry u (L+3) (i+9) ∧
      q (i+8)+10*(carry r (i+9)+1)=2*r (i+8)+backCarry r (L+3) (i+9) ∧
      s (i+8)+10*(carry q (i+9)+1)=q (i+8)+18+1+backCarry q (L+3) (i+8) ∧
      v (i+8)+10*(carry s (i+9)+1)=2*s (i+8)+backCarry s (L+4) (i+9)) ∧
    q (i+8)≤17 ∧
    (d (i+8)=9 → u (i+8)=9 ∧ r (i+8)=9 ∧ q (i+8)=9 ∧ s (i+8)=9 ∧ v (i+8)=9 ∧
      carry r (i+9)=0 ∧ backCarry r (L+3) (i+9)=1 ∧ carry q (i+9)=1 ∧
      backCarry q (L+3) (i+8)=1 ∧ backCarry s (L+4) (i+9)=1)))) := by
  have hWhole := P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenNext.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_next
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional
      hNextGuard hSHOne hSKZero
  have hRetained := hWhole
  refine ⟨hRetained, ?_⟩
  intro hDT
  have hCommon := hWhole.2 hDT
  rcases hCommon with ⟨hNRoom,hET,hAT,hEBits,hABits,hFPhaseT,_hNineContinuation⟩
  rcases hEBits with ⟨_hLET,hLEN,hBET,hBEN⟩
  rcases hABits with ⟨_hLAT,hLAN,hBAT⟩
  refine ⟨hNRoom, ?_⟩
  intro hRTEight
  have hOldT := hWhole.1.1
  rcases hOldT with
    ⟨hPrior,_hTBounds,hLQNext,_hNextBits,hTMaps,_hDValues,hTRows⟩
  rcases hPrior with
    ⟨_hOld,_hKFixed,_hBVK,hTRoom,_hJFixed,_hVJ,_hVJSmall,
      _hJLows,_hJBacks,hTLows,hTBacks,_hSVBits,_hEAPhase,_hFPhase,_hFSmall⟩
  have hTBacksQ : backCarry q (L+3) (i+7)=1 := hTBacks.2.2.2
  have hLST : carry s (i+7)=0 := hTLows.2.2.2.2.1
  have hLVT : carry v (i+7)=0 := hTLows.2.2.2.2.2
  have hR8Inlets :
      u (i+7)=14 ∧ carry d (i+8)=1 ∧ carry u (i+8)=1 ∧
      backCarry d (L+3) (i+8)=0 ∧ (s (i+7)=8 ∨ s (i+7)=9) ∧
      carry r (i+8)=0 ∧ backCarry u (L+3) (i+8)=0 := by
    rcases hTRows with hNine | hFourteen | hSixteen | hSeventeen
    · exact False.elim ((by decide : (17 : Nat)≠9) (hDT.symm.trans hNine.1))
    · exact False.elim ((by decide : (17 : Nat)≠14) (hDT.symm.trans hFourteen.1))
    · exact False.elim ((by decide : (17 : Nat)≠16) (hDT.symm.trans hSixteen.1))
    · rcases hSeventeen with ⟨_hD,hU,hLDN,hLUN,hBDN,hRBranches⟩
      rcases hRBranches with hEight | hNine
      · exact ⟨hU,hLDN,hLUN,hBDN,hEight.2.2.1,hEight.2.2.2.1,hEight.2.2.2.2⟩
      · exact False.elim ((by decide : (8 : Nat)≠9) (hRTEight.symm.trans hNine.1))
  rcases hR8Inlets with ⟨_hUT,hLDN,hLUN,hBDN,hSTValues,hLRN,hBUN⟩
  refine ⟨hSTValues, ?_⟩
  intro hGuardT
  have hNotThree := _root_.Direct196Nongrowth.double_guard_excludes_three
      (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) hGuardT
  have hST := r8_guard_value (s (i+7)) hSTValues hNotThree
  have hQT : q (i+7)=18 :=
    r8_q_eighteen (q (i+7)) (by simpa only [hST] using hTMaps.2.2.2)
  have hGuardNine := (_root_.Direct196Nongrowth.double_guard_nine
      (backCarry s (L+4) (i+8)) (backCarry v (L+4) (i+8))).mp
      (by simpa only [hST,hLST,hLVT,Nat.zero_add] using hGuardT)
  have hGuardBits := r8_guard_bits
      (backCarry s (L+4) (i+8)) (backCarry v (L+4) (i+8))
      (back_bit s (L+4) (i+8) hs) (back_bit v (L+4) (i+8) hv) hGuardNine
  rcases hGuardBits with ⟨hBSN,hBVN⟩
  have hBRN : backCarry r (L+3) (i+8)=1 :=
    r8_r_back_one (backCarry r (L+3) (i+8))
      (by simpa only [hQT,hRTEight,hLRN,Nat.mul_zero,Nat.add_zero] using hTMaps.2.2.1)
  rcases next_t_indices L i hTRoom with
    ⟨_hTPos,_hATRoom,_hETRoom,_hDTRoom,hSTRoom,_hTPred⟩
  have hScT : ScalarColumn (s (i+7)) (carry s (i+7)) (carry s (i+8))
      (backCarry s (L+4) (i+7)) (backCarry s (L+4) (i+8)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints s (L+4) (i+7) hs hSTRoom
  have hVcT : ScalarColumn (v (i+7)) (carry v (i+7)) (carry v (i+8))
      (backCarry v (L+4) (i+7)) (backCarry v (L+4) (i+8)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints v (L+4) (i+7) hv hSTRoom
  have hSPorts := r8_nine_column (carry s (i+8)) (backCarry s (L+4) (i+7))
      (by simpa only [hST,hLST,hBSN] using hScT)
  rcases hSPorts with ⟨hLSN,hBST⟩
  have hSMapT := nongrowing_balance s (L+4) (i+7) hs hSTRoom hSNG
  rw [hSV (i+7) hSTRoom] at hSMapT
  have hVT := r8_nine_image (v (i+7))
      (by simpa only [hST,hLST,hLSN,hBST,hBSN,Nat.add_assoc,Nat.zero_add,Nat.add_zero] using hSMapT)
  have hVPorts := r8_nine_column (carry v (i+8)) (backCarry v (L+4) (i+7))
      (by simpa only [hVT,hLVT,hBVN] using hVcT)
  rcases hVPorts with ⟨hLVN,hBVT⟩
  rcases next_n_indices L i hNRoom with
    ⟨hNPos,hANRoom,hENRoom,hDNRoom,hSNRoom,hNPred⟩
  have hFcN : ScalarColumn (f (i+8)) (carry f (i+8)) (carry f (i+9))
      (backCarry f L (i+8)) (backCarry f L (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints f L (i+8) hf hNRoom
  have hAcN : ScalarColumn (a (i+8)) (carry a (i+8)) (carry a (i+9))
      (backCarry a (L+1) (i+8)) (backCarry a (L+1) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints a (L+1) (i+8) ha hANRoom
  have hEcN : ScalarColumn (e (i+8)) (carry e (i+8)) (carry e (i+9))
      (backCarry e (L+2) (i+8)) (backCarry e (L+2) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints e (L+2) (i+8) he hENRoom
  have hDcN : ScalarColumn (d (i+8)) (carry d (i+8)) (carry d (i+9))
      (backCarry d (L+3) (i+8)) (backCarry d (L+3) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints d (L+3) (i+8) hd hDNRoom
  have hUcN : ScalarColumn (u (i+8)) (carry u (i+8)) (carry u (i+9))
      (backCarry u (L+3) (i+8)) (backCarry u (L+3) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints u (L+3) (i+8) hu hDNRoom
  have hRcN : ScalarColumn (r (i+8)) (carry r (i+8)) (carry r (i+9))
      (backCarry r (L+3) (i+8)) (backCarry r (L+3) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints r (L+3) (i+8) hr hDNRoom
  have hQcN : ScalarColumn (q (i+8)) (carry q (i+8)) (carry q (i+9))
      (backCarry q (L+3) (i+8)) (backCarry q (L+3) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints q (L+3) (i+8) hq hDNRoom
  have hScN : ScalarColumn (s (i+8)) (carry s (i+8)) (carry s (i+9))
      (backCarry s (L+4) (i+8)) (backCarry s (L+4) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints s (L+4) (i+8) hs hSNRoom
  have hVcN : ScalarColumn (v (i+8)) (carry v (i+8)) (carry v (i+9))
      (backCarry v (L+4) (i+8)) (backCarry v (L+4) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints v (L+4) (i+8) hv hSNRoom
  have hFMN : a (i+8)+10*(carry f (i+9)+backCarry f L (i+7))=
      f (i+8)+f (i+7)+carry f (i+8)+backCarry f L (i+8) := by
    have h := growing_balance f L (i+8) hf hNPos hNRoom hFG
    rw [hFA (i+8) hNRoom] at h
    simpa only [hNPred,Nat.add_assoc] using h
  have hAMN : e (i+8)+10*(carry a (i+9)+backCarry a (L+1) (i+7))=
      a (i+8)+a (i+7)+carry a (i+8)+backCarry a (L+1) (i+8) := by
    have h := growing_balance a (L+1) (i+8) ha hNPos hANRoom hAG
    rw [hAE (i+8) hANRoom] at h
    simpa only [hNPred,Nat.add_assoc] using h
  have hEMN : d (i+8)+10*(carry e (i+9)+backCarry e (L+2) (i+7))=
      e (i+8)+e (i+7)+carry e (i+8)+backCarry e (L+2) (i+8) := by
    have h := growing_balance e (L+2) (i+8) he hNPos hENRoom hEG
    rw [hED (i+8) hENRoom] at h
    simpa only [hNPred,Nat.add_assoc] using h
  have hQMN : s (i+8)+10*(carry q (i+9)+backCarry q (L+3) (i+7))=
      q (i+8)+q (i+7)+carry q (i+8)+backCarry q (L+3) (i+8) := by
    have h := growing_balance q (L+3) (i+8) hq hNPos hDNRoom hQG
    rw [hQS (i+8) hDNRoom] at h
    simpa only [hNPred,Nat.add_assoc] using h
  have hDMN : u (i+8)+10*(carry d (i+9)+backCarry d (L+3) (i+8))=
      2*d (i+8)+carry d (i+8)+backCarry d (L+3) (i+9) := by
    have h := nongrowing_balance d (L+3) (i+8) hd hDNRoom hDNG
    rw [hDU (i+8) hDNRoom] at h
    simpa only [Nat.add_assoc] using h
  have hUMN : r (i+8)+10*(carry u (i+9)+backCarry u (L+3) (i+8))=
      2*u (i+8)+carry u (i+8)+backCarry u (L+3) (i+9) := by
    have h := nongrowing_balance u (L+3) (i+8) hu hDNRoom hUNG
    rw [hUR (i+8) hDNRoom] at h
    simpa only [Nat.add_assoc] using h
  have hRMN : q (i+8)+10*(carry r (i+9)+backCarry r (L+3) (i+8))=
      2*r (i+8)+carry r (i+8)+backCarry r (L+3) (i+9) := by
    have h := nongrowing_balance r (L+3) (i+8) hr hDNRoom hRNG
    rw [hRQ (i+8) hDNRoom] at h
    simpa only [Nat.add_assoc] using h
  have hSMN : v (i+8)+10*(carry s (i+9)+backCarry s (L+4) (i+8))=
      2*s (i+8)+carry s (i+8)+backCarry s (L+4) (i+9) := by
    have h := nongrowing_balance s (L+4) (i+8) hs hSNRoom hSNG
    rw [hSV (i+8) hSNRoom] at h
    simpa only [Nat.add_assoc] using h
  have hEMap : d (i+8)+10*carry e (i+9)=e (i+8) :=
    small_cancel_ten (d (i+8)) (e (i+8)) (carry e (i+9))
      (by simpa only [hET,hLEN,hBET,hBEN,Nat.add_zero,Nat.add_assoc] using hEMN)
  have hDMap : u (i+8)+10*carry d (i+9)=
      2*d (i+8)+1+backCarry d (L+3) (i+9) := by
    simpa only [hLDN,hBDN,Nat.add_zero] using hDMN
  have hUMap : r (i+8)+10*carry u (i+9)=
      2*u (i+8)+1+backCarry u (L+3) (i+9) := by
    simpa only [hLUN,hBUN,Nat.add_zero] using hUMN
  have hRMap : q (i+8)+10*(carry r (i+9)+1)=
      2*r (i+8)+backCarry r (L+3) (i+9) := by
    simpa only [hLRN,hBRN,Nat.add_zero] using hRMN
  have hQMap : s (i+8)+10*(carry q (i+9)+1)=
      q (i+8)+18+1+backCarry q (L+3) (i+8) := by
    simpa only [hQT,hLQNext,hTBacksQ] using hQMN
  have hSMap : v (i+8)+10*(carry s (i+9)+1)=
      2*s (i+8)+backCarry s (L+4) (i+9) := by
    simpa only [hLSN,hBSN,Nat.add_zero] using hSMN
  have hVLower : 9≤v (i+8) :=
    small_back_one_lower (v (i+8)) (backCarry v (L+4) (i+9))
      hVcN.2.2.2.2.1
      (by simpa only [hBVN,Nat.mul_one] using hVcN.2.2.2.2.2.2.2.1)
  have hSVRange := r8_s_v_range
      (s (i+8)) (v (i+8)) (carry s (i+9)) (backCarry s (L+4) (i+9))
      (by simpa only [hLSN,hBSN] using hScN) hVLower hSMap
  have hSRange : s (i+8)=9 ∨ 14≤s (i+8) := by
    rcases hSVRange with hNine | hHigh
    · exact Or.inl hNine.1
    · exact Or.inr hHigh.1
  have hQSCases := r8_q_s_cases
      (q (i+8)) (s (i+8)) (carry q (i+9))
      (backCarry q (L+3) (i+8)) (backCarry q (L+3) (i+9))
      (by simpa only [hLQNext] using hQcN) hSRange hQMap
  have hQSPairs :
      (q (i+8)=0 ∧ s (i+8)=9) ∨
      (5≤q (i+8) ∧ q (i+8)≤8 ∧ s (i+8)=q (i+8)+9) ∨
      ((q (i+8)=9 ∨ 14≤q (i+8)) ∧ s (i+8)=q (i+8)) := by
    rcases hQSCases with hZero | hLow | hHigh
    · exact Or.inl ⟨hZero.1,hZero.2.1⟩
    · exact Or.inr (Or.inl ⟨hLow.1,hLow.2.1,hLow.2.2.1⟩)
    · exact Or.inr (Or.inr ⟨hHigh.1,hHigh.2.1⟩)
  have hRQS := r8_r_q_rows
      (r (i+8)) (q (i+8)) (s (i+8))
      (carry r (i+9)) (backCarry r (L+3) (i+9))
      (by simpa only [hLRN,hBRN] using hRcN) hQSPairs hRMap
  have hRValues := r8_r_values (r (i+8)) (q (i+8)) (s (i+8)) hRQS
  have hURRows := r8_u_r_rows
      (u (i+8)) (r (i+8)) (carry u (i+9)) (backCarry u (L+3) (i+9))
      (by simpa only [hLUN,hBUN] using hUcN) hRValues hUMap
  have hUValues := r8_u_values (u (i+8)) (r (i+8)) hURRows
  have hDURows := r8_d_u_rows
      (d (i+8)) (u (i+8)) (carry d (i+9)) (backCarry d (L+3) (i+9))
      (by simpa only [hLDN,hBDN] using hDcN) hUValues hDMap
  have hRows := r8_correlated_rows
      (d (i+8)) (u (i+8)) (r (i+8)) (q (i+8)) (s (i+8))
      hDURows hURRows hRQS
  have hDValues := r8_d_values (d (i+8)) (u (i+8)) hDURows
  have hSValues := r8_s_values (r (i+8)) (q (i+8)) (s (i+8)) hRQS
  have hQUpper := r8_q_upper (r (i+8)) (q (i+8)) (s (i+8)) hRQS
  have hSVProfiles := r8_s_v_profiles
      (s (i+8)) (v (i+8)) (carry s (i+9)) (backCarry s (L+4) (i+9))
      (carry v (i+9)) (backCarry v (L+4) (i+9))
      (by simpa only [hLSN,hBSN] using hScN)
      (by simpa only [hLVN,hBVN] using hVcN) hSValues hSMap
  have hFOffsets :
      (a (i+4)=5 ∧ a (i+8)+10*carry f (i+9)=
        f (i+8)+3+backCarry f L (i+8)) ∨
      (a (i+4)=14 ∧ a (i+8)+10*carry f (i+9)=
        f (i+8)+5+backCarry f L (i+8)) := by
    rcases hFPhaseT with hFive | hSeven
    · refine Or.inl ⟨hFive.1,?_⟩
      rcases hFive.2 with hLow | hHigh
      · simpa only [hLow.1,hLow.2.1,hLow.2.2,Nat.add_zero] using hFMN
      · exact small_normalize_twelve (a (i+8)) (f (i+8))
          (carry f (i+9)) (backCarry f L (i+8))
          (by simpa only [hHigh.1,hHigh.2.1,hHigh.2.2] using hFMN)
    · refine Or.inr ⟨hSeven.1,?_⟩
      rcases hSeven.2 with hLow | hHigh
      · simpa only [hLow.1,hLow.2.1,hLow.2.2,Nat.add_zero] using hFMN
      · exact small_normalize_fourteen (a (i+8)) (f (i+8))
          (carry f (i+9)) (backCarry f L (i+8))
          (by simpa only [hHigh.1,hHigh.2.1,hHigh.2.2] using hFMN)
  have hALower : 2≤a (i+8) := by
    rcases hFOffsets with hThree | hFive
    · exact r8_a_lower (a (i+8)) 3 (Nat.le_refl 3)
        (r8_output_lower (f (i+8)) (a (i+8)) (carry f (i+9))
          (carry f (i+8)) (backCarry f L (i+8)) 3
          hFcN.2.1 hFcN.2.2.2.2.2.1 hThree.2)
    · exact r8_a_lower (a (i+8)) 5 (by decide)
        (r8_output_lower (f (i+8)) (a (i+8)) (carry f (i+9))
          (carry f (i+8)) (backCarry f L (i+8)) 5
          hFcN.2.1 hFcN.2.2.2.2.2.1 hFive.2)
  have hEPorts := r8_e_ports
      (d (i+8)) (e (i+8)) (carry e (i+9)) (backCarry e (L+2) (i+9))
      (by simpa only [hLEN,hBEN] using hEcN) hDValues hEMap
  have hAMap : e (i+8)+10*carry a (i+9)=
      a (i+8)+8+backCarry a (L+1) (i+8) := by
    simpa only [hAT,hLAN,hBAT,Nat.add_zero] using hAMN
  have hEAPorts :
      (d (i+8)=9 ∧ e (i+8)=9 ∧ a (i+8)=10 ∧ carry e (i+9)=0 ∧
        carry a (i+9)=1 ∧ backCarry a (L+1) (i+8)=1) ∨
      ((d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3 ∨ d (i+8)=4) ∧
        e (i+8)=d (i+8)+10 ∧ carry e (i+9)=1 ∧
        ((a (i+8)+8=e (i+8) ∧ carry a (i+9)=0 ∧ backCarry a (L+1) (i+8)=0) ∨
         (a (i+8)=e (i+8)+1 ∧ carry a (i+9)=1 ∧ backCarry a (L+1) (i+8)=1))) := by
    rcases hEPorts with hNine | hSmall
    · have hANine := r8_a_nine
        (a (i+8)) (carry a (i+9))
        (backCarry a (L+1) (i+8)) (backCarry a (L+1) (i+9))
        (by simpa only [hLAN] using hAcN) hALower
        (by simpa only [hNine.2.1] using hAMap)
      exact Or.inl ⟨hNine.1,hNine.2.1,hANine.1,hNine.2.2,hANine.2.1,hANine.2.2⟩
    · have hEBounds := r8_e_small_bounds (d (i+8)) (e (i+8)) hSmall.1 hSmall.2.1
      have hAHigh := r8_a_high
        (a (i+8)) (e (i+8)) (carry a (i+9))
        (backCarry a (L+1) (i+8)) (backCarry a (L+1) (i+9))
        (by simpa only [hLAN] using hAcN) hEBounds hAMap
      exact Or.inr ⟨hSmall.1,hSmall.2.1,hSmall.2.2,hAHigh⟩
  refine ⟨hNRoom,hQT,hST,hVT,⟨hLSN,hLVN,hBST,hBVT,hBSN,hBVN⟩,
    ⟨hLDN,hLUN,hLRN,hLQNext,hBDN,hBUN,hBRN⟩,
    hDValues,hRows,hEAPorts,hFOffsets,hSVProfiles,
    ⟨hDMap,hUMap,hRMap,hQMap,hSMap⟩,hQUpper,?_⟩
  intro hDNine
  have hNineRow := r8_d_nine_row
      (d (i+8)) (u (i+8)) (r (i+8)) (q (i+8)) (s (i+8)) hDNine hRows
  rcases hNineRow with ⟨hUNine,hRNine,hQNine,hSNine⟩
  have hSNinePorts := r8_s_nine_ports
      (v (i+8)) (carry s (i+9)) (backCarry s (L+4) (i+9))
      (by simpa only [hSNine,hLSN,hBSN] using hScN)
      (by simpa only [hSNine] using hSMap)
  have hRNinePorts := r8_nine_back_column
      (carry r (i+9)) (backCarry r (L+3) (i+9))
      (by simpa only [hRNine,hLRN,hBRN] using hRcN)
  have hQNinePorts := r8_q_nine_ports
      (carry q (i+9)) (backCarry q (L+3) (i+8)) (backCarry q (L+3) (i+9))
      (by simpa only [hQNine,hLQNext] using hQcN)
      (by simpa only [hSNine,hQNine] using hQMap)
  exact ⟨hUNine,hRNine,hQNine,hSNine,hSNinePorts.1,
    hRNinePorts.1,hRNinePorts.2,hQNinePorts.1,hQNinePorts.2,hSNinePorts.2.2⟩

#print axioms three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r_eight_guard_next
end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenREightGuardNext
