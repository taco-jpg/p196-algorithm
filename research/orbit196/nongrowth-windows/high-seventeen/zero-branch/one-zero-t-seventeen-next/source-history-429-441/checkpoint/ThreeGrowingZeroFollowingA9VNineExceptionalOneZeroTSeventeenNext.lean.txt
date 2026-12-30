import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroNextColumnUpstream

/-!
SOURCE_ONLY_UNCOMPILED. Root179 / ZeroGapReview437.
Original63 is literal; the whole81421 upstream result is retained.
T=i+7, X=i+8. Under D_T17 the SAME growing columns give the stated E/A/F
ports and strict X<L by f0=18 and symmetry. The R_T9 branch then gives
D_X5/E_X15/A_X7 or D_X6/E_X16/A_X8, with exact downstream equations,
all compatible F phases and free next reflected bits retained.
No guardT or guardX is added. The retained R_T8 branch is not narrowed.
No native, finite-search, ray, induction, or global-closure claim is made.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenNext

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


private theorem small_a_next_upper (x y n b k : Nat)
    (hb : b≤1) (hCol : x≤10*n+9)
    (hMap : y+10*n=x+k+b) : y≤k+10 := by
  omega


private theorem small_upper_fifteen (y k : Nat)
    (hk : k≤5) (hy : y≤k+10) : y≤15 := by
  omega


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

private theorem small_terminal_index (L j : Nat) (h : j+1=L) :
    L-1-j=0 := by
  omega

private theorem small_strict_next (L j : Nat) (hj : j<L)
    (hne : j+1≠L) : j+1<L := by
  omega

private theorem small_fourteen_not_eighteen (x : Nat)
    (hx : x≤14) (he : x=18) : False := by
  omega

private theorem strict_next_room (f : Nat → Nat) (L j : Nat)
    (hf : Admissible L f) (hj : j<L)
    (hFirst : f 0=18) (hBound : f j≤14) : j+1<L := by
  apply small_strict_next L j hj
  intro hBoundary
  have hMirror := hf.2.2.2.1 j hj
  have hIndex := small_terminal_index L j hBoundary
  have hValue : f j=18 := by
    simpa only [hIndex,hFirst] using hMirror
  exact small_fourteen_not_eighteen (f j) hBound hValue

private theorem small_e_t_ports (c b n : Nat)
    (hCol : ScalarColumn 9 0 c b n)
    (hMap : 17+10*c=9+7+b) : c=0 ∧ b=1 ∧ n=1 := by
  rcases hCol with ⟨_hx,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_a_t_ports (c b n : Nat)
    (hCol : ScalarColumn 8 1 c b n)
    (hMap : 9+10*(c+1)=8+10+1+b) : c=0 ∧ b=0 := by
  rcases hCol with ⟨_hx,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_previous_five (x : Nat) (h : x+5=10) : x=5 := by
  omega

private theorem small_previous_three (x : Nat) (h : x+7=10) : x=3 := by
  omega

private theorem small_normalize_fourteen (y x c b : Nat)
    (h : y+10*(c+1)=x+14+1+b) : y+10*c=x+5+b := by
  omega

private theorem small_normalize_twelve (y x c b : Nat)
    (h : y+10*(c+1)=x+12+1+b) : y+10*c=x+3+b := by
  omega

private theorem small_f_eight_offset_five (x l c b n : Nat)
    (hCol : ScalarColumn x l c b n)
    (hMap : 8+10*c=x+5+b) :
    (x=3 ∧ c=0 ∧ b=0) ∨ (x=12 ∧ c=1 ∧ b=1) := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_eight_offset_three (x l c b n : Nat)
    (hCol : ScalarColumn x l c b n)
    (hMap : 8+10*c=x+3+b) :
    (x=5 ∧ c=0 ∧ b=0) ∨ (x=14 ∧ c=1 ∧ b=1) := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_cancel_ten (x y c : Nat)
    (h : x+10*(c+1)=y+10) : x+10*c=y := by
  omega

private theorem small_back_one_lower (x n : Nat)
    (hn : n≤1) (h : 10≤x+n) : 9≤x := by
  omega

private theorem small_low_one (x c : Nat)
    (hx : 9≤x) (hc : c≤1) (hUpper : x+1≤10*c+9) : c=1 := by
  omega

private theorem small_r_q_lower (r q c b : Nat)
    (hCol : ScalarColumn r 1 c 0 b)
    (hq : 9≤q) (hMap : q+10*c=2*r+1+b) : 4≤r ∧ r≤9 := by
  rcases hCol with ⟨hr,_hl,hc,_hb,hb,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_u_next_bounds (u r c b : Nat)
    (hCol : ScalarColumn u 1 c 1 b)
    (hr : 4≤r ∧ r≤9)
    (hMap : r+10*(c+1)=2*u+1+b) :
    11≤u ∧ u≤14 ∧ c=1 := by
  rcases hCol with ⟨hu,_hl,hc,_hb,hb,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_d_next_values (d u c b : Nat)
    (hCol : ScalarColumn d 1 c 0 b)
    (hu : 11≤u ∧ u≤14)
    (hMap : u+10*c=2*d+1+b) : (d=5 ∨ d=6) ∧ c=0 := by
  rcases hCol with ⟨hd,_hl,hc,_hb,hb,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_e_next_values (e d c n : Nat)
    (hCol : ScalarColumn e 0 c 1 n)
    (hd : d=5 ∨ d=6) (hMap : d+10*c=e) :
    ((d=5 ∧ e=15) ∨ (d=6 ∧ e=16)) ∧ c=1 := by
  rcases hCol with ⟨he,_hl,hc,_hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  rcases hd with h5 | h6 <;> omega

private theorem small_drop_low (x l c : Nat)
    (h : x+l≤10*c+9) : x≤10*c+9 := by
  omega

private theorem small_a_next_values (a e c b n : Nat)
    (hCol : ScalarColumn a 0 c b n)
    (he : e=15 ∨ e=16) (ha : a≤15)
    (hMap : e+10*c=a+8+b) :
    ((e=15 ∧ a=7) ∨ (e=16 ∧ a=8)) ∧ c=0 ∧ b=0 := by
  rcases hCol with ⟨ha18,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  rcases he with h15 | h16 <;> omega

private theorem small_d_e_a_join (d e a : Nat)
    (hDE : (d=5 ∧ e=15) ∨ (d=6 ∧ e=16))
    (hEA : (e=15 ∧ a=7) ∨ (e=16 ∧ a=8)) :
    (d=5 ∧ e=15 ∧ a=7) ∨ (d=6 ∧ e=16 ∧ a=8) := by
  rcases hDE with h5 | h6 <;> rcases hEA with h7 | h8 <;> omega

private theorem small_f_next_offset_three (x a l c b n : Nat)
    (hCol : ScalarColumn x l c b n)
    (ha : a=7 ∨ a=8) (hMap : a+10*c=x+3+b) :
    ((x+3=a ∧ c=0 ∧ b=0) ∨ (x=a+6 ∧ c=1 ∧ b=1)) ∧ x≤14 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  rcases ha with h7 | h8 <;> omega

private theorem small_f_next_offset_five (x a l c b n : Nat)
    (hCol : ScalarColumn x l c b n)
    (ha : a=7 ∨ a=8) (hMap : a+10*c=x+5+b) :
    ((x+5=a ∧ c=0 ∧ b=0) ∨ (x=a+4 ∧ c=1 ∧ b=1)) ∧ x≤14 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  rcases ha with h7 | h8 <;> omega

private theorem small_q_s_nine (q s : Nat)
    (hq : q≤18) (hMap : s+20=q+9+1+1) : s+9=q ∧ s≤9 := by
  omega

private theorem small_zero_ports (c b n : Nat)
    (hCol : ScalarColumn 0 0 c b n) : c=0 ∧ b=0 := by
  rcases hCol with ⟨_hx,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_tiny_ports (x c b n : Nat)
    (hx : x≤1) (hCol : ScalarColumn x 0 c b n) : c=0 ∧ b=0 := by
  rcases hCol with ⟨_hx,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_low_zero (x c : Nat)
    (hx : x≤9) (hLow : 10*c≤x) : c=0 := by
  omega

theorem three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_next (f a e d : Nat → Nat) (L i : Nat)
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
    ((((((i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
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
       (f (i+8)=a (i+8)+4 ∧ carry f (i+9)=1 ∧ backCarry f L (i+8)=1)))) ∧ f (i+8)≤14)) := by
  have hWhole := P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroNextColumnUpstream.three_growing_zero_following_a9_v_nine_exceptional_one_zero_next_column_upstream
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional
      hNextGuard hSHOne hSKZero
  have hRetained := hWhole
  refine ⟨hRetained, ?_⟩
  intro hDT
  have hHighPrev := hWhole.2.1 (Or.inr (Or.inr hDT))
  have hHighCurrent := hWhole.2.2.2 (Or.inr hDT)
  rcases hHighCurrent with ⟨hET,hAT⟩
  have hOldT := hWhole.1
  rcases hOldT with
    ⟨hPrior,_hTBounds,hLQNext,_hNextBits,_hTMaps,_hDValues,hTRows⟩
  rcases hPrior with
    ⟨hOld,_hKFixed,_hBVK,hTRoom,_hJFixed,_hVJ,_hVJSmall,
      _hJLows,_hJBacks,hTLows,hTBacks,_hSVBits,hEAPhase,hFPhase,_hFSmall⟩
  have hFZero : f 0=18 := hOld.1.2.1.1
  have hTBacksQ : backCarry q (L+3) (i+7)=1 := hTBacks.2.2.2
  rcases next_t_indices L i hTRoom with
    ⟨hTPos,hATRoom,hETRoom,hDTRoom,hSTRoom,hTPred⟩
  have hEASeven :
      e (i+6)=7 ∧ a (i+6)=10 ∧ carry e (i+7)=0 ∧
      backCarry e (L+2) (i+6)=0 ∧ carry a (i+7)=1 ∧
      backCarry a (L+1) (i+6)=1 := by
    rcases hEAPhase with hSeven | hSixteen
    · exact hSeven
    · exact False.elim ((by decide : (7 : Nat)≠16)
        (hHighPrev.1.symm.trans hSixteen.1))
  rcases hEASeven with ⟨hEJ,hAJ,hLET,hBEJ,hLAT,hBAJ⟩
  have hFcT : ScalarColumn (f (i+7)) (carry f (i+7)) (carry f (i+8))
      (backCarry f L (i+7)) (backCarry f L (i+8)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints f L (i+7) hf hTRoom
  have hAcT : ScalarColumn (a (i+7)) (carry a (i+7)) (carry a (i+8))
      (backCarry a (L+1) (i+7)) (backCarry a (L+1) (i+8)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints a (L+1) (i+7) ha hATRoom
  have hEcT : ScalarColumn (e (i+7)) (carry e (i+7)) (carry e (i+8))
      (backCarry e (L+2) (i+7)) (backCarry e (L+2) (i+8)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints e (L+2) (i+7) he hETRoom
  have hScT : ScalarColumn (s (i+7)) (carry s (i+7)) (carry s (i+8))
      (backCarry s (L+4) (i+7)) (backCarry s (L+4) (i+8)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints s (L+4) (i+7) hs hSTRoom
  have hVcT : ScalarColumn (v (i+7)) (carry v (i+7)) (carry v (i+8))
      (backCarry v (L+4) (i+7)) (backCarry v (L+4) (i+8)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints v (L+4) (i+7) hv hSTRoom
  have hFMT : a (i+7)+10*(carry f (i+8)+backCarry f L (i+6))=
      f (i+7)+f (i+6)+carry f (i+7)+backCarry f L (i+7) := by
    have h := growing_balance f L (i+7) hf hTPos hTRoom hFG
    rw [hFA (i+7) hTRoom] at h
    simpa only [hTPred,Nat.add_assoc] using h
  have hAMT : e (i+7)+10*(carry a (i+8)+backCarry a (L+1) (i+6))=
      a (i+7)+a (i+6)+carry a (i+7)+backCarry a (L+1) (i+7) := by
    have h := growing_balance a (L+1) (i+7) ha hTPos hATRoom hAG
    rw [hAE (i+7) hATRoom] at h
    simpa only [hTPred,Nat.add_assoc] using h
  have hEMT : d (i+7)+10*(carry e (i+8)+backCarry e (L+2) (i+6))=
      e (i+7)+e (i+6)+carry e (i+7)+backCarry e (L+2) (i+7) := by
    have h := growing_balance e (L+2) (i+7) he hTPos hETRoom hEG
    rw [hED (i+7) hETRoom] at h
    simpa only [hTPred,Nat.add_assoc] using h
  have hETPorts := small_e_t_ports
      (carry e (i+8)) (backCarry e (L+2) (i+7)) (backCarry e (L+2) (i+8))
      (by simpa only [hET,hLET] using hEcT)
      (by simpa only [hDT,hET,hEJ,hLET,hBEJ,Nat.add_zero] using hEMT)
  rcases hETPorts with ⟨hLEN,hBET,hBEN⟩
  have hATPorts := small_a_t_ports
      (carry a (i+8)) (backCarry a (L+1) (i+7)) (backCarry a (L+1) (i+8))
      (by simpa only [hAT,hLAT] using hAcT)
      (by simpa only [hET,hAT,hAJ,hLAT,hBAJ] using hAMT)
  rcases hATPorts with ⟨hLAN,hBAT⟩
  have hFPhaseT : ((a (i+4)=5 ∧
      ((f (i+7)=3 ∧ carry f (i+8)=0 ∧ backCarry f L (i+7)=0) ∨
       (f (i+7)=12 ∧ carry f (i+8)=1 ∧ backCarry f L (i+7)=1))) ∨
     (a (i+4)=14 ∧
      ((f (i+7)=5 ∧ carry f (i+8)=0 ∧ backCarry f L (i+7)=0) ∨
       (f (i+7)=14 ∧ carry f (i+8)=1 ∧ backCarry f L (i+7)=1)))) := by
    rcases hFPhase with hFive | hSeven
    · rcases hFive with ⟨hAH,_hFK,hFJ⟩
      refine Or.inl ⟨hAH, ?_⟩
      rcases hFJ with hLow | hHigh
      · have hFJFive : f (i+6)=5 :=
          small_previous_five (f (i+6)) (by simpa only [hAJ] using hLow.1)
        exact small_f_eight_offset_five
          (f (i+7)) (carry f (i+7)) (carry f (i+8))
          (backCarry f L (i+7)) (backCarry f L (i+8)) hFcT
          (by simpa only [hAT,hFJFive,hLow.2.1,hLow.2.2,Nat.add_zero] using hFMT)
      · have hFJFourteen : f (i+6)=14 := by
          simpa only [hAJ] using hHigh.1
        have hMap := small_normalize_fourteen 8 (f (i+7))
          (carry f (i+8)) (backCarry f L (i+7))
          (by simpa only [hAT,hFJFourteen,hHigh.2.1,hHigh.2.2] using hFMT)
        exact small_f_eight_offset_five
          (f (i+7)) (carry f (i+7)) (carry f (i+8))
          (backCarry f L (i+7)) (backCarry f L (i+8)) hFcT hMap
    · rcases hSeven with ⟨hAH,_hFK,hFJ⟩
      refine Or.inr ⟨hAH, ?_⟩
      rcases hFJ with hLow | hHigh
      · have hFJThree : f (i+6)=3 :=
          small_previous_three (f (i+6)) (by simpa only [hAJ] using hLow.1)
        exact small_f_eight_offset_three
          (f (i+7)) (carry f (i+7)) (carry f (i+8))
          (backCarry f L (i+7)) (backCarry f L (i+8)) hFcT
          (by simpa only [hAT,hFJThree,hLow.2.1,hLow.2.2,Nat.add_zero] using hFMT)
      · have hFJTwelve : f (i+6)=12 := by
          simpa only [hAJ] using hHigh.1
        have hMap := small_normalize_twelve 8 (f (i+7))
          (carry f (i+8)) (backCarry f L (i+7))
          (by simpa only [hAT,hFJTwelve,hHigh.2.1,hHigh.2.2] using hFMT)
        exact small_f_eight_offset_three
          (f (i+7)) (carry f (i+7)) (carry f (i+8))
          (backCarry f L (i+7)) (backCarry f L (i+8)) hFcT hMap
  have hFTBound : f (i+7)≤14 := by
    rcases hFPhaseT with hFive | hSeven
    · rcases hFive.2 with hLow | hHigh
      · rw [hLow.1]; exact (by decide : (3 : Nat)≤14)
      · rw [hHigh.1]; exact (by decide : (12 : Nat)≤14)
    · rcases hSeven.2 with hLow | hHigh
      · rw [hLow.1]; exact (by decide : (5 : Nat)≤14)
      · rw [hHigh.1]; exact Nat.le_refl 14
  have hNRoom : i+8<L := by
    simpa only [Nat.add_assoc] using strict_next_room f L (i+7) hf hTRoom hFZero hFTBound
  refine ⟨hNRoom,hET,hAT,⟨hLET,hLEN,hBET,hBEN⟩,⟨hLAT,hLAN,hBAT⟩,hFPhaseT,?_⟩
  intro hRTNine
  have hNextInlets :
      carry d (i+8)=1 ∧ carry u (i+8)=1 ∧ backCarry d (L+3) (i+8)=0 ∧
      q (i+7)=9 ∧ s (i+7)=0 ∧ carry r (i+8)=1 ∧
      backCarry u (L+3) (i+8)=1 ∧ backCarry r (L+3) (i+8)=0 ∧
      backCarry q (L+3) (i+8)=1 := by
    rcases hTRows with hNine | hFourteen | hSixteen | hSeventeen
    · exact False.elim ((by decide : (17 : Nat)≠9) (hDT.symm.trans hNine.1))
    · exact False.elim ((by decide : (17 : Nat)≠14) (hDT.symm.trans hFourteen.1))
    · exact False.elim ((by decide : (17 : Nat)≠16) (hDT.symm.trans hSixteen.1))
    · rcases hSeventeen with ⟨_hD,_hU,hLDN,hLUN,hBDN,hRBranches⟩
      rcases hRBranches with hEight | hNine
      · exact False.elim ((by decide : (9 : Nat)≠8) (hRTNine.symm.trans hEight.1))
      · exact ⟨hLDN,hLUN,hBDN,hNine.2.1,hNine.2.2.1,hNine.2.2.2.1,
          hNine.2.2.2.2.1,hNine.2.2.2.2.2.1,hNine.2.2.2.2.2.2⟩
  rcases hNextInlets with ⟨hLDN,hLUN,hBDN,hQT,hST,hLRN,hBUN,hBRN,hBQN⟩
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
  have hEColumn : ScalarColumn (e (i+8)) 0 (carry e (i+9)) 1
      (backCarry e (L+2) (i+9)) := by
    simpa only [hLEN,hBEN] using hEcN
  have hDMap : u (i+8)+10*carry d (i+9)=
      2*d (i+8)+1+backCarry d (L+3) (i+9) := by
    simpa only [hLDN,hBDN,Nat.add_zero] using hDMN
  have hUMap : r (i+8)+10*(carry u (i+9)+1)=
      2*u (i+8)+1+backCarry u (L+3) (i+9) := by
    simpa only [hLUN,hBUN] using hUMN
  have hRMap : q (i+8)+10*carry r (i+9)=
      2*r (i+8)+1+backCarry r (L+3) (i+9) := by
    simpa only [hLRN,hBRN,Nat.add_zero] using hRMN
  have hQMap : s (i+8)+10*(carry q (i+9)+1)=q (i+8)+9+1+1 := by
    simpa only [hQT,hLQNext,hBQN,hTBacksQ] using hQMN
  have hQNLower : 9≤q (i+8) :=
    small_back_one_lower (q (i+8)) (backCarry q (L+3) (i+9))
      hQcN.2.2.2.2.1
      (by simpa only [hBQN,Nat.mul_one] using hQcN.2.2.2.2.2.2.2.1)
  have hRBounds := small_r_q_lower
      (r (i+8)) (q (i+8)) (carry r (i+9)) (backCarry r (L+3) (i+9))
      (by simpa only [hLRN,hBRN] using hRcN) hQNLower hRMap
  have hUBounds := small_u_next_bounds
      (u (i+8)) (r (i+8)) (carry u (i+9)) (backCarry u (L+3) (i+9))
      (by simpa only [hLUN,hBUN] using hUcN) hRBounds hUMap
  have hDValues := small_d_next_values
      (d (i+8)) (u (i+8)) (carry d (i+9)) (backCarry d (L+3) (i+9))
      (by simpa only [hLDN,hBDN] using hDcN) ⟨hUBounds.1,hUBounds.2.1⟩ hDMap
  have hEValues := small_e_next_values
      (e (i+8)) (d (i+8)) (carry e (i+9)) (backCarry e (L+2) (i+9))
      hEColumn hDValues.1 hEMap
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
  have hFcUpper : f (i+8)≤10*carry f (i+9)+9 :=
    small_drop_low (f (i+8)) (carry f (i+8)) (carry f (i+9))
      hFcN.2.2.2.2.2.2.1
  have hANBound : a (i+8)≤15 := by
    rcases hFOffsets with hThree | hFive
    · exact small_upper_fifteen (a (i+8)) 3 (by decide)
        (small_a_next_upper (f (i+8)) (a (i+8)) (carry f (i+9))
          (backCarry f L (i+8)) 3 hFcN.2.2.2.1 hFcUpper hThree.2)
    · exact small_upper_fifteen (a (i+8)) 5 (Nat.le_refl 5)
        (small_a_next_upper (f (i+8)) (a (i+8)) (carry f (i+9))
          (backCarry f L (i+8)) 5 hFcN.2.2.2.1 hFcUpper hFive.2)
  have hENValues : e (i+8)=15 ∨ e (i+8)=16 := by
    rcases hEValues.1 with hFive | hSix
    · exact Or.inl hFive.2
    · exact Or.inr hSix.2
  have hAValues := small_a_next_values
      (a (i+8)) (e (i+8)) (carry a (i+9))
      (backCarry a (L+1) (i+8)) (backCarry a (L+1) (i+9))
      (by simpa only [hLAN] using hAcN) hENValues hANBound
      (by simpa only [hAT,hLAN,hBAT,Nat.add_zero] using hAMN)
  have hDEA := small_d_e_a_join (d (i+8)) (e (i+8)) (a (i+8))
      hEValues.1 hAValues.1
  have hANValues : a (i+8)=7 ∨ a (i+8)=8 := by
    rcases hAValues.1 with hSeven | hEight
    · exact Or.inl hSeven.2
    · exact Or.inr hEight.2
  have hFNextAll : ((a (i+4)=5 ∧
      ((f (i+8)+3=a (i+8) ∧ carry f (i+9)=0 ∧ backCarry f L (i+8)=0) ∨
       (f (i+8)=a (i+8)+6 ∧ carry f (i+9)=1 ∧ backCarry f L (i+8)=1))) ∨
     (a (i+4)=14 ∧
      ((f (i+8)+5=a (i+8) ∧ carry f (i+9)=0 ∧ backCarry f L (i+8)=0) ∨
       (f (i+8)=a (i+8)+4 ∧ carry f (i+9)=1 ∧ backCarry f L (i+8)=1)))) ∧ f (i+8)≤14 := by
    rcases hFOffsets with hThree | hFive
    · have h := small_f_next_offset_three
        (f (i+8)) (a (i+8)) (carry f (i+8)) (carry f (i+9))
        (backCarry f L (i+8)) (backCarry f L (i+9))
        hFcN hANValues hThree.2
      exact ⟨Or.inl ⟨hThree.1,h.1⟩,h.2⟩
    · have h := small_f_next_offset_five
        (f (i+8)) (a (i+8)) (carry f (i+8)) (carry f (i+9))
        (backCarry f L (i+8)) (backCarry f L (i+9))
        hFcN hANValues hFive.2
      exact ⟨Or.inr ⟨hFive.1,h.1⟩,h.2⟩
  have hAfterRoom : i+9<L := by
    simpa only [Nat.add_assoc] using
      strict_next_room f L (i+8) hf hNRoom hFZero hFNextAll.2
  have hLQAfter : carry q (i+9)=1 :=
    small_low_one (q (i+8)) (carry q (i+9)) hQNLower hQcN.2.2.1
      (by simpa only [hLQNext] using hQcN.2.2.2.2.2.2.1)
  have hQSNext := small_q_s_nine (q (i+8)) (s (i+8)) hQcN.1
      (by simpa only [hLQAfter] using hQMap)
  have hLST : carry s (i+7)=0 := hTLows.2.2.2.2.1
  have hLVT : carry v (i+7)=0 := hTLows.2.2.2.2.2
  have hSZero := small_zero_ports
      (carry s (i+8)) (backCarry s (L+4) (i+7)) (backCarry s (L+4) (i+8))
      (by simpa only [hST,hLST] using hScT)
  rcases hSZero with ⟨hLSN,hBST⟩
  have hSMapT := nongrowing_balance s (L+4) (i+7) hs hSTRoom hSNG
  rw [hSV (i+7) hSTRoom] at hSMapT
  have hVT : v (i+7)=backCarry s (L+4) (i+8) := by
    simpa only [Nat.add_assoc,hST,hLST,hLSN,hBST,Nat.mul_zero,Nat.add_zero,
      Nat.zero_add] using hSMapT
  have hVTBound : v (i+7)≤1 := by
    rw [hVT]
    exact back_bit s (L+4) (i+8) hs
  have hVZero := small_tiny_ports (v (i+7))
      (carry v (i+8)) (backCarry v (L+4) (i+7)) (backCarry v (L+4) (i+8))
      hVTBound (by simpa only [hLVT] using hVcT)
  rcases hVZero with ⟨hLVN,hBVT⟩
  have hLSAfter : carry s (i+9)=0 :=
    small_low_zero (s (i+8)) (carry s (i+9)) hQSNext.2
      (by simpa only [hLSN,Nat.add_zero] using hScN.2.2.2.2.2.1)
  have hSVNext : v (i+8)+10*backCarry s (L+4) (i+8)=
      2*s (i+8)+backCarry s (L+4) (i+9) := by
    simpa only [hLSN,hLSAfter,Nat.zero_add,Nat.add_zero] using hSMN
  have hDUFinal : u (i+8)=2*d (i+8)+1+backCarry d (L+3) (i+9) := by
    simpa only [hDValues.2,Nat.mul_zero,Nat.add_zero] using hDMap
  have hURFinal : r (i+8)+20=2*u (i+8)+1+backCarry u (L+3) (i+9) := by
    simpa only [hUBounds.2.2] using hUMap
  exact ⟨hAfterRoom,hDEA,⟨hEValues.2,hAValues.2.1,hAValues.2.2⟩,
    ⟨hDValues.2,hUBounds.2.2,hLQAfter⟩,
    ⟨hUBounds.1,hUBounds.2.1,hRBounds.1,hRBounds.2,hQNLower,hQcN.1,hQSNext.2⟩,
    ⟨hBDN,hBUN,hBRN,hBQN⟩,⟨hLSN,hLVN,hBST,hBVT,hVT,hLSAfter⟩,
    ⟨hDUFinal,hURFinal,hRMap,hQSNext.1,hSVNext⟩,hFNextAll.1,hFNextAll.2⟩


#print axioms three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_next
end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenNext
