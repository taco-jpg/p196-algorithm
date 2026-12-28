import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenNineExclusion

/-!
SOURCE_ONLY_UNCOMPILED. Original60 and the whole no-nine parent result remain literal.
The returned D_(i+4)=14 inlet yields the SAME H-to-K growing and nongrowing equations.
A separate returned H guard selects four necessary K profiles. The proof uses only
i+5≤L, with every map evaluated inside its own A/E/D/U/R/Q width; no strict i+5<L,
guardK, additional witness, occurrence assumption or native admission is asserted.
All currently free reflected bits remain visible in the normalized K equations.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFollowing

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

private theorem small_u_low_one (u c b n : Nat)
    (hCol : ScalarColumn u 1 c b n) (hu : 9≤u) : c=1 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_zero_back_bound (x b : Nat)
    (_h : x+b≤9) : x≤9 := by
  omega

private theorem small_nine_one_zero_ports (c b : Nat)
    (_hCol : ScalarColumn 9 1 c 0 b) : c=1 ∧ b=0 := by
  rcases _hCol with ⟨_hx,_hl,_hc,_hr,_hb,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_nine_after_ten (u : Nat)
    (_hEq : u+10=19) : u=9 := by
  omega

private theorem small_nine_one_one_ports (c b : Nat)
    (_hCol : ScalarColumn 9 1 c 1 b) : c=1 ∧ b=1 := by
  rcases _hCol with ⟨_hx,_hl,_hc,_hr,_hb,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_zero_after_twenty (r : Nat)
    (_hEq : r+20=20) : r=0 := by
  omega

private theorem small_reflected_one_not_zero (r b : Nat)
    (_hB : b≤1) (_hBack : 10≤r+b) (_hZero : r=0) : False := by
  omega

private theorem following_indices (L i : Nat) (_h : i+4<L) :
    i+5≤L ∧ 0<i+5 ∧ i+4<L+1 ∧ i+4<L+2 ∧ i+4<L+3 ∧
    i+5<L+1 ∧ i+5<L+2 ∧ i+5<L+3 ∧ (i+5)-1=i+4 := by
  omega

private theorem small_e_eight (d e : Nat) (_hd : d=14)
    (_h : (d=14 ∧ e=8) ∨ ((d=15 ∨ d=16) ∧ e=9)) : e=8 := by
  omega

private theorem small_f_three_twelve (f : Nat)
    (_h : f+7=10 ∨ f=10+2) : f=3 ∨ f=12 := by
  omega

private theorem small_ten_one_ports (c b n : Nat)
    (_h : ScalarColumn 10 1 c b n) : c=1 ∧ b=1 := by
  rcases _h with ⟨_hx,_hl,_hc,_hb,_hn,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_eight_zero_ports (c b n : Nat)
    (_h : ScalarColumn 8 0 c b n) : c=0 ∧ b=0 := by
  rcases _h with ⟨_hx,_hl,_hc,_hb,_hn,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_fourteen_one_low (c n : Nat)
    (_h : ScalarColumn 14 1 c 1 n) : c=1 := by
  rcases _h with ⟨_hx,_hl,_hc,_hb,_hn,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_u_at_h (u b : Nat)
    (_hb : b≤1) (_h : u+20=29+b) : 9≤u ∧ u≤10 := by
  omega

private theorem small_r_at_h (r u b : Nat)
    (_hu : u≤10) (_hb : b≤1) (_h : r+20=2*u+1+b) : r≤2 := by
  omega

private theorem small_two_zero_low (r c b n : Nat)
    (_h : ScalarColumn r 0 c b n) (_hr : r≤2) : c=0 := by
  rcases _h with ⟨_hx,_hl,_hc,_hb,_hn,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_q_at_h (q r b : Nat)
    (_hr : r≤2) (_hb : b≤1) (_h : q=2*r+b) : q≤5 := by
  omega

private theorem small_five_one_ports (q c b n : Nat)
    (_h : ScalarColumn q 1 c b n) (_hq : q≤5) : c=0 ∧ b=0 := by
  rcases _h with ⟨_hx,_hl,_hc,_hb,_hn,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_s_at_h (s q : Nat)
    (_h : s+10=q+15) : s=q+5 := by
  omega

private theorem small_e_k_upper (e a c b : Nat)
    (_hb : b≤1) (_hUpper : a+1≤10*c+9)
    (_hMap : e+10*(c+1)=a+11+b) : e≤10 := by
  omega

private theorem small_guard_h (q b c : Nat) (_hq : q≤5)
    (_hg : _root_.Direct196Nongrowth.DoubleLowGuard (q+5) (1+b) c) :
    q=0 ∨ q=1 ∨ q=4 ∨ q=5 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at _hg
  omega

private theorem small_even_split (t r b : Nat) (_hb : b≤1)
    (_h : 2*t=2*r+b) : r=t ∧ b=0 := by
  omega

private theorem small_odd_split (t r b : Nat) (_hb : b≤1)
    (_h : 2*t+1=2*r+b) : r=t ∧ b=1 := by
  omega

private theorem small_even_r_u (t u b : Nat) (_hb : b≤1)
    (_h : 2*t+20=2*u+1+b) : u=t+9 ∧ b=1 := by
  omega

private theorem small_d_h_back_zero (b : Nat) (_h : 29=29+b) : b=0 := by
  omega

private theorem small_d_h_back_one (b : Nat) (_h : 30=29+b) : b=1 := by
  omega

private theorem small_d_k_lower (d e c b : Nat)
    (_hLow : 10*c≤e) (_hMap : d+10*c=e+8+b) : 8≤d := by
  omega

private theorem small_eight_or_nine (d : Nat)
    (_hLo : 8≤d) (_hHi : d≤9) : d=8 ∨ d=9 := by
  omega

private theorem small_eight_one_low (c b n : Nat)
    (_h : ScalarColumn 8 1 c b n) : c=0 := by
  rcases _h with ⟨_hx,_hl,_hc,_hb,_hn,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_seventeen_eighteen (u b : Nat)
    (_hb : b≤1) (_h : u=17+b) : u=17 ∨ u=18 := by
  omega

private theorem small_high_u_r (r u c b : Nat)
    (_hu : 17≤u) (_hc : c≤1)
    (_h : r+10*(c+1)=2*u+1+b) : 15≤r := by
  omega

private theorem small_large_u_lower (u : Nat) (_h : u=17 ∨ u=18) : 17≤u := by
  omega

private theorem small_r_bounds_contradict (r : Nat)
    (_hLo : 15≤r) (_hHi : r≤9) : False := by
  omega

private theorem small_zero_zero_low (c b n : Nat)
    (_h : ScalarColumn 0 0 c b n) : c=0 := by
  rcases _h with ⟨_hx,_hl,_hc,_hb,_hn,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_q_from_bit (q b : Nat) (_hb : b≤1)
    (_h : q=b) : q=0 ∨ q=1 := by
  omega

private theorem small_one_zero_ports (q c b n : Nat)
    (_h : ScalarColumn q 0 c b n) (_hq : q=0 ∨ q=1) : c=0 ∧ b=0 := by
  rcases _h with ⟨_hx,_hl,_hc,_hb,_hn,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_e_k_zero (e c b n : Nat)
    (_hCol : ScalarColumn e 0 c b n)
    (_hMap : 8+10*c=e+8+b) : e=0 ∧ c=0 ∧ b=0 := by
  rcases _hCol with ⟨_hx,_hl,_hc,_hb,_hn,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_a_k_nine (a c b n : Nat)
    (_hCol : ScalarColumn a 1 c b n)
    (_hMap : 10*(c+1)=a+11+b) : a=9 := by
  rcases _hCol with ⟨_hx,_hl,_hc,_hb,_hn,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_high_zero_low (x c b n : Nat)
    (_hCol : ScalarColumn x 0 c b n) (_hx : 15≤x) : c=1 := by
  rcases _hCol with ⟨_hx,_hl,_hc,_hb,_hn,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_q_range (q r b : Nat)
    (_hLo : 15≤r) (_hHi : r≤18) (_hb : b≤1)
    (_hMap : q+20=2*r+b) : 10≤q ∧ q≤17 := by
  omega

private theorem small_high_zero_ports (q c b n : Nat)
    (_hCol : ScalarColumn q 0 c b n) (_hq : 10≤q) : c=1 ∧ b=1 := by
  rcases _hCol with ⟨_hx,_hl,_hc,_hb,_hn,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_s_q_offset (s q : Nat)
    (_hMap : s+10=q+2) : s+8=q := by
  omega

private theorem small_reflected_one_lower (x n : Nat)
    (_hn : n≤1) (_hLow : 10≤x+n) : 9≤x := by
  omega

private theorem small_d_fourteen_lower (d u b : Nat)
    (_hu : 9≤u) (_hb : b≤1) (_hMap : u+20=2*d+1+b) : 14≤d := by
  omega

private theorem small_u_fourteen_upper (u r b : Nat)
    (_hr : r≤9) (_hMap : r+20=2*u+1+b) : u≤14 := by
  omega

private theorem small_d_sixteen_upper (d u b : Nat)
    (_hu : u≤14) (_hMap : u+20=2*d+1+b) : d≤16 := by
  omega

private theorem small_fourteen_sixteen (d : Nat)
    (_hLo : 14≤d) (_hHi : d≤16) : d=14 ∨ d=15 ∨ d=16 := by
  omega

private theorem small_u_fourteen_lower (u r b : Nat)
    (_hr : 9≤r) (_hb : b≤1) (_hMap : r+20=2*u+1+b) : 14≤u := by
  omega

private theorem small_d_sixteen_lower (d u b : Nat)
    (_hu : 14≤u) (_hb : b≤1) (_hMap : u+20=2*d+1+b) : 16≤d := by
  omega

private theorem small_sixteen_eighteen (d : Nat)
    (_hLo : 16≤d) (_hHi : d≤18) : d=16 ∨ d=17 ∨ d=18 := by
  omega

theorem three_growing_zero_following_b_sixteen_fourteen_following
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
    (hQAtT : q (i+3)=14) :
  ((((a (i+3)=d (i+3) ∧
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
      q (i+4)+q (i+3)+1+backCarry q (L+3) (i+4)) ∧
    (d (i+4)=16 → backCarry d (L+3) (i+5)=0) ∧
    u (i+4)≤13 ∧ r (i+4)≤8 ∧ q (i+4)≤17 ∧ s (i+4)≤13) ∧
    q (i+4)≠9) ∧
  (d (i+4)=14 →
    (i+5≤L ∧
      e (i+4)=8 ∧ a (i+4)=10 ∧ (f (i+4)=3 ∨ f (i+4)=12) ∧
      carry a (i+5)=1 ∧ carry e (i+5)=0 ∧
      carry d (i+5)=1 ∧ carry u (i+5)=1 ∧
      carry r (i+5)=0 ∧ carry q (i+5)=0 ∧
      backCarry a (L+1) (i+4)=1 ∧ backCarry e (L+2) (i+4)=0 ∧
      backCarry q (L+3) (i+4)=0 ∧
      9≤u (i+4) ∧ u (i+4)≤10 ∧ r (i+4)≤2 ∧ q (i+4)≤5 ∧
      s (i+4)=q (i+4)+5 ∧ e (i+5)≤10 ∧
      e (i+5)+10*(carry a (i+6)+1)=
        a (i+5)+11+backCarry a (L+1) (i+5) ∧
      d (i+5)+10*carry e (i+6)=
        e (i+5)+8+backCarry e (L+2) (i+5) ∧
      u (i+5)+10*(carry d (i+6)+backCarry d (L+3) (i+5))=
        2*d (i+5)+1+backCarry d (L+3) (i+6) ∧
      r (i+5)+10*(carry u (i+6)+backCarry u (L+3) (i+5))=
        2*u (i+5)+1+backCarry u (L+3) (i+6) ∧
      q (i+5)+10*(carry r (i+6)+backCarry r (L+3) (i+5))=
        2*r (i+5)+backCarry r (L+3) (i+6) ∧
      s (i+5)+10*carry q (i+6)=
        q (i+5)+q (i+4)+backCarry q (L+3) (i+5)) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) →
      (q (i+4)=0 ∧ s (i+4)=5 ∧
        backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=0 ∧
        d (i+5)=9 ∧ u (i+5)=9 ∧ r (i+5)=0 ∧
        (q (i+5)=0 ∨ q (i+5)=1) ∧ s (i+5)=q (i+5)) ∨
      (q (i+4)=1 ∧ s (i+4)=6 ∧
        backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=1 ∧
        d (i+5)=8 ∧ e (i+5)=0 ∧ a (i+5)=9 ∧
        (u (i+5)=17 ∨ u (i+5)=18) ∧
        15≤r (i+5) ∧ r (i+5)≤18 ∧
        10≤q (i+5) ∧ q (i+5)≤17 ∧ s (i+5)+8=q (i+5)) ∨
      (q (i+4)=4 ∧ s (i+4)=9 ∧
        backCarry d (L+3) (i+5)=1 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=0 ∧
        (d (i+5)=14 ∨ d (i+5)=15 ∨ d (i+5)=16)) ∨
      (q (i+4)=5 ∧ s (i+4)=10 ∧
        backCarry d (L+3) (i+5)=1 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=1 ∧
        (d (i+5)=16 ∨ d (i+5)=17 ∨ d (i+5)=18)))) := by
  have hWhole :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenNineExclusion.three_growing_zero_following_b_sixteen_fourteen_not_nine
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSixteen hQAtT
  refine ⟨hWhole, ?_⟩
  intro hDH
  have hProjection := hWhole.1
  rcases hProjection with
    ⟨hBase,_hNoBackSixteen,_hUUpper,_hRUpper,_hQUpper,_hSUpper⟩
  rcases hBase with
    ⟨_hOld,hHRoom,_hATET,_hFT,hAH,hFH,hLow,hRows,hQMapH⟩
  rcases hLow with ⟨hLAH,hLEH,hLDH,hLUH,hLRH,hLQH,hLSH⟩
  have hSelected :
      backCarry d (L+3) (i+4)=1 ∧
      backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧
      ((d (i+4)=14 ∧ e (i+4)=8) ∨
       ((d (i+4)=15 ∨ d (i+4)=16) ∧ e (i+4)=9)) ∧
      9≤u (i+4) := by
    rcases hRows with h10 | h11 | h14 | h15
    · exact False.elim ((by decide : (10 : Nat)≠14)
        (h10.2.2.1.symm.trans hQAtT))
    · exact False.elim ((by decide : (11 : Nat)≠14)
        (h11.2.2.1.symm.trans hQAtT))
    · rcases h14 with
        ⟨_hUT,_hRT,_hQT,_hST,hBDH,hBUH,hBRH,hDE,hULower,
          _hUHi,_hRHi,_hSLo,_hSHi⟩
      exact ⟨hBDH,hBUH,hBRH,hDE,hULower⟩
    · exact False.elim ((by decide : (15 : Nat)≠14)
        (h15.2.2.1.symm.trans hQAtT))
  rcases hSelected with ⟨hBDH,hBUH,hBRH,hDE,hULower⟩
  have hEH : e (i+4)=8 := small_e_eight (d (i+4)) (e (i+4)) hDH hDE
  have hAH10 : a (i+4)=10 := by simpa only [hEH] using hAH
  have hFHValues : f (i+4)=3 ∨ f (i+4)=12 := by
    apply small_f_three_twelve
    rcases hFH with hLowF | hHighF
    · exact Or.inl (by simpa only [hAH10] using hLowF.1)
    · exact Or.inr (by simpa only [hAH10] using hHighF.1)
  rcases following_indices L i hHRoom with
    ⟨hKLe,hKPos,hAHR,hEHR,hDHR,hAKR,hEKR,hDKR,hKPrev⟩
  have hAcH : ScalarColumn 10 1 (carry a (i+5))
      (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5)) := by
    simpa only [hAH10,hLAH,Nat.add_assoc] using
      column_constraints a (L+1) (i+4) ha hAHR
  have hEcH : ScalarColumn 8 0 (carry e (i+5))
      (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5)) := by
    simpa only [hEH,hLEH,Nat.add_assoc] using
      column_constraints e (L+2) (i+4) he hEHR
  have hDcH : ScalarColumn 14 1 (carry d (i+5))
      1 (backCarry d (L+3) (i+5)) := by
    simpa only [hDH,hLDH,hBDH,Nat.add_assoc] using
      column_constraints d (L+3) (i+4) hd hDHR
  have hUcH : ScalarColumn (u (i+4)) 1 (carry u (i+5))
      1 (backCarry u (L+3) (i+5)) := by
    simpa only [hLUH,hBUH,Nat.add_assoc] using
      column_constraints u (L+3) (i+4) hu hDHR
  have hRcH : ScalarColumn (r (i+4)) 0 (carry r (i+5))
      0 (backCarry r (L+3) (i+5)) := by
    simpa only [hLRH,hBRH,Nat.add_assoc] using
      column_constraints r (L+3) (i+4) hr hDHR
  have hQcH : ScalarColumn (q (i+4)) 1 (carry q (i+5))
      (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5)) := by
    simpa only [hLQH,Nat.add_assoc] using
      column_constraints q (L+3) (i+4) hq hDHR
  rcases small_ten_one_ports (carry a (i+5)) (backCarry a (L+1) (i+4))
      (backCarry a (L+1) (i+5)) hAcH with ⟨hLAK,hBAH⟩
  rcases small_eight_zero_ports (carry e (i+5)) (backCarry e (L+2) (i+4))
      (backCarry e (L+2) (i+5)) hEcH with ⟨hLEK,hBEH⟩
  have hLDK : carry d (i+5)=1 :=
    small_fourteen_one_low (carry d (i+5)) (backCarry d (L+3) (i+5)) hDcH
  have hLUK : carry u (i+5)=1 :=
    small_u_low_one (u (i+4)) (carry u (i+5)) 1
      (backCarry u (L+3) (i+5)) hUcH hULower
  have hDMapH : u (i+4)+20=29+backCarry d (L+3) (i+5) := by
    have h := nongrowing_balance d (L+3) (i+4) hd hDHR hDNG
    rw [hDU (i+4) hDHR] at h
    simpa only [hDH,hLDH,hBDH,hLDK,Nat.add_assoc] using h
  rcases small_u_at_h (u (i+4)) (backCarry d (L+3) (i+5))
      (back_bit d (L+3) (i+5) hd) hDMapH with ⟨hUHLo,hUHHi⟩
  have hUMapH : r (i+4)+20=2*u (i+4)+1+backCarry u (L+3) (i+5) := by
    have h := nongrowing_balance u (L+3) (i+4) hu hDHR hUNG
    rw [hUR (i+4) hDHR] at h
    simpa only [hLUH,hBUH,hLUK,Nat.add_assoc] using h
  have hRHHi : r (i+4)≤2 := small_r_at_h (r (i+4)) (u (i+4))
    (backCarry u (L+3) (i+5)) hUHHi (back_bit u (L+3) (i+5) hu) hUMapH
  have hLRK : carry r (i+5)=0 := small_two_zero_low (r (i+4))
    (carry r (i+5)) 0 (backCarry r (L+3) (i+5)) hRcH hRHHi
  have hRMapH : q (i+4)=2*r (i+4)+backCarry r (L+3) (i+5) := by
    have h := nongrowing_balance r (L+3) (i+4) hr hDHR hRNG
    rw [hRQ (i+4) hDHR] at h
    simpa only [hLRH,hBRH,hLRK,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using h
  have hQHHi : q (i+4)≤5 := small_q_at_h (q (i+4)) (r (i+4))
    (backCarry r (L+3) (i+5)) hRHHi (back_bit r (L+3) (i+5) hr) hRMapH
  rcases small_five_one_ports (q (i+4)) (carry q (i+5))
      (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5)) hQcH hQHHi
      with ⟨hLQK,hBQH⟩
  have hSH : s (i+4)=q (i+4)+5 := small_s_at_h (s (i+4)) (q (i+4))
    (by simpa only [hQAtT,hLQK,hBQH,Nat.add_zero,Nat.zero_add,Nat.add_assoc] using hQMapH)
  have hAcK : ScalarColumn (a (i+5)) 1 (carry a (i+6))
      (backCarry a (L+1) (i+5)) (backCarry a (L+1) (i+6)) := by
    simpa only [hLAK,Nat.add_assoc] using
      column_constraints a (L+1) (i+5) ha hAKR
  have hEcK : ScalarColumn (e (i+5)) 0 (carry e (i+6))
      (backCarry e (L+2) (i+5)) (backCarry e (L+2) (i+6)) := by
    simpa only [hLEK,Nat.add_assoc] using
      column_constraints e (L+2) (i+5) he hEKR
  have hDcK : ScalarColumn (d (i+5)) 1 (carry d (i+6))
      (backCarry d (L+3) (i+5)) (backCarry d (L+3) (i+6)) := by
    simpa only [hLDK,Nat.add_assoc] using
      column_constraints d (L+3) (i+5) hd hDKR
  have hUcK : ScalarColumn (u (i+5)) 1 (carry u (i+6))
      (backCarry u (L+3) (i+5)) (backCarry u (L+3) (i+6)) := by
    simpa only [hLUK,Nat.add_assoc] using
      column_constraints u (L+3) (i+5) hu hDKR
  have hRcK : ScalarColumn (r (i+5)) 0 (carry r (i+6))
      (backCarry r (L+3) (i+5)) (backCarry r (L+3) (i+6)) := by
    simpa only [hLRK,Nat.add_assoc] using
      column_constraints r (L+3) (i+5) hr hDKR
  have hQcK : ScalarColumn (q (i+5)) 0 (carry q (i+6))
      (backCarry q (L+3) (i+5)) (backCarry q (L+3) (i+6)) := by
    simpa only [hLQK,Nat.add_assoc] using
      column_constraints q (L+3) (i+5) hq hDKR
  have hAMapK : e (i+5)+10*(carry a (i+6)+1)=
      a (i+5)+11+backCarry a (L+1) (i+5) := by
    have h := growing_balance a (L+1) (i+5) ha hKPos hAKR hAG
    rw [hAE (i+5) hAKR] at h
    simpa only [hKPrev,hAH10,hLAK,hBAH,Nat.add_assoc] using h
  have hEMapK : d (i+5)+10*carry e (i+6)=
      e (i+5)+8+backCarry e (L+2) (i+5) := by
    have h := growing_balance e (L+2) (i+5) he hKPos hEKR hEG
    rw [hED (i+5) hEKR] at h
    simpa only [hKPrev,hEH,hLEK,hBEH,Nat.add_zero,Nat.zero_add] using h
  have hDMapK : u (i+5)+10*(carry d (i+6)+backCarry d (L+3) (i+5))=
      2*d (i+5)+1+backCarry d (L+3) (i+6) := by
    have h := nongrowing_balance d (L+3) (i+5) hd hDKR hDNG
    rw [hDU (i+5) hDKR] at h
    simpa only [hLDK,Nat.add_assoc] using h
  have hUMapK : r (i+5)+10*(carry u (i+6)+backCarry u (L+3) (i+5))=
      2*u (i+5)+1+backCarry u (L+3) (i+6) := by
    have h := nongrowing_balance u (L+3) (i+5) hu hDKR hUNG
    rw [hUR (i+5) hDKR] at h
    simpa only [hLUK,Nat.add_assoc] using h
  have hRMapK : q (i+5)+10*(carry r (i+6)+backCarry r (L+3) (i+5))=
      2*r (i+5)+backCarry r (L+3) (i+6) := by
    have h := nongrowing_balance r (L+3) (i+5) hr hDKR hRNG
    rw [hRQ (i+5) hDKR] at h
    simpa only [hLRK,Nat.add_zero] using h
  have hQMapK : s (i+5)+10*carry q (i+6)=
      q (i+5)+q (i+4)+backCarry q (L+3) (i+5) := by
    have h := growing_balance q (L+3) (i+5) hq hKPos hDKR hQG
    rw [hQS (i+5) hDKR] at h
    simpa only [hKPrev,hLQK,hBQH,Nat.add_zero,Nat.zero_add] using h
  have hEKHi : e (i+5)≤10 := small_e_k_upper (e (i+5)) (a (i+5))
    (carry a (i+6)) (backCarry a (L+1) (i+5))
    (back_bit a (L+1) (i+5) ha) hAcK.2.2.2.2.2.2.1 hAMapK
  have hDKLo : 8≤d (i+5) := small_d_k_lower (d (i+5)) (e (i+5))
    (carry e (i+6)) (backCarry e (L+2) (i+5))
    (by simpa only [Nat.add_zero] using hEcK.2.2.2.2.2.1) hEMapK
  refine ⟨⟨hKLe,hEH,hAH10,hFHValues,hLAK,hLEK,hLDK,hLUK,hLRK,hLQK,
    hBAH,hBEH,hBQH,hUHLo,hUHHi,hRHHi,hQHHi,hSH,hEKHi,
    hAMapK,hEMapK,hDMapK,hUMapK,hRMapK,hQMapK⟩,?_⟩
  intro hGuardH
  have hQCases := small_guard_h (q (i+4)) (backCarry s (L+4) (i+5))
    (carry v (i+4)+backCarry v (L+4) (i+5)) hQHHi
    (by simpa only [hSH,hLSH] using hGuardH)
  have hPorts :
      (q (i+4)=0 ∧ s (i+4)=5 ∧ backCarry d (L+3) (i+5)=0 ∧
        backCarry u (L+3) (i+5)=1 ∧ backCarry r (L+3) (i+5)=0) ∨
      (q (i+4)=1 ∧ s (i+4)=6 ∧ backCarry d (L+3) (i+5)=0 ∧
        backCarry u (L+3) (i+5)=1 ∧ backCarry r (L+3) (i+5)=1) ∨
      (q (i+4)=4 ∧ s (i+4)=9 ∧ backCarry d (L+3) (i+5)=1 ∧
        backCarry u (L+3) (i+5)=1 ∧ backCarry r (L+3) (i+5)=0) ∨
      (q (i+4)=5 ∧ s (i+4)=10 ∧ backCarry d (L+3) (i+5)=1 ∧
        backCarry u (L+3) (i+5)=1 ∧ backCarry r (L+3) (i+5)=1) := by
    rcases hQCases with hQH | hQH | hQH | hQH
    · rcases small_even_split 0 (r (i+4)) (backCarry r (L+3) (i+5))
        (back_bit r (L+3) (i+5) hr)
        (by simpa only [hQH] using hRMapH) with ⟨hRH,hBRK⟩
      rcases small_even_r_u 0 (u (i+4)) (backCarry u (L+3) (i+5))
        (back_bit u (L+3) (i+5) hu)
        (by simpa only [hRH] using hUMapH) with ⟨hUH,hBUK⟩
      have hBDK := small_d_h_back_zero (backCarry d (L+3) (i+5))
        (by simpa only [hUH] using hDMapH)
      left
      exact ⟨hQH,by simpa only [hQH] using hSH,hBDK,hBUK,hBRK⟩
    · rcases small_odd_split 0 (r (i+4)) (backCarry r (L+3) (i+5))
        (back_bit r (L+3) (i+5) hr)
        (by simpa only [hQH] using hRMapH) with ⟨hRH,hBRK⟩
      rcases small_even_r_u 0 (u (i+4)) (backCarry u (L+3) (i+5))
        (back_bit u (L+3) (i+5) hu)
        (by simpa only [hRH] using hUMapH) with ⟨hUH,hBUK⟩
      have hBDK := small_d_h_back_zero (backCarry d (L+3) (i+5))
        (by simpa only [hUH] using hDMapH)
      right; left
      exact ⟨hQH,by simpa only [hQH] using hSH,hBDK,hBUK,hBRK⟩
    · rcases small_even_split 2 (r (i+4)) (backCarry r (L+3) (i+5))
        (back_bit r (L+3) (i+5) hr)
        (by simpa only [hQH] using hRMapH) with ⟨hRH,hBRK⟩
      rcases small_even_r_u 1 (u (i+4)) (backCarry u (L+3) (i+5))
        (back_bit u (L+3) (i+5) hu)
        (by simpa only [hRH] using hUMapH) with ⟨hUH,hBUK⟩
      have hBDK := small_d_h_back_one (backCarry d (L+3) (i+5))
        (by simpa only [hUH] using hDMapH)
      right; right; left
      exact ⟨hQH,by simpa only [hQH] using hSH,hBDK,hBUK,hBRK⟩
    · rcases small_odd_split 2 (r (i+4)) (backCarry r (L+3) (i+5))
        (back_bit r (L+3) (i+5) hr)
        (by simpa only [hQH] using hRMapH) with ⟨hRH,hBRK⟩
      rcases small_even_r_u 1 (u (i+4)) (backCarry u (L+3) (i+5))
        (back_bit u (L+3) (i+5) hu)
        (by simpa only [hRH] using hUMapH) with ⟨hUH,hBUK⟩
      have hBDK := small_d_h_back_one (backCarry d (L+3) (i+5))
        (by simpa only [hUH] using hDMapH)
      right; right; right
      exact ⟨hQH,by simpa only [hQH] using hSH,hBDK,hBUK,hBRK⟩
  rcases hPorts with
    ⟨hQH,hSHValue,hBDK,hBUK,hBRK⟩ |
    ⟨hQH,hSHValue,hBDK,hBUK,hBRK⟩ |
    ⟨hQH,hSHValue,hBDK,hBUK,hBRK⟩ |
    ⟨hQH,hSHValue,hBDK,hBUK,hBRK⟩
  · have hDCol : ScalarColumn (d (i+5)) 1 (carry d (i+6)) 0
        (backCarry d (L+3) (i+6)) := by simpa only [hBDK] using hDcK
    have hUCol : ScalarColumn (u (i+5)) 1 (carry u (i+6)) 1
        (backCarry u (L+3) (i+6)) := by simpa only [hBUK] using hUcK
    have hDKHi : d (i+5)≤9 := small_zero_back_bound (d (i+5))
      (backCarry d (L+3) (i+6))
      (by simpa only [Nat.mul_zero,Nat.zero_add] using hDCol.2.2.2.2.2.2.2.2)
    have hRKHi : r (i+5)≤9 := small_zero_back_bound (r (i+5))
      (backCarry r (L+3) (i+6))
      (by simpa only [hBRK,Nat.mul_zero,Nat.zero_add] using hRcK.2.2.2.2.2.2.2.2)
    have hDK : d (i+5)=9 := by
      rcases small_eight_or_nine (d (i+5)) hDKLo hDKHi with hDK | hDK
      ·
        have hLDJ : carry d (i+6)=0 := small_eight_one_low (carry d (i+6))
          0 (backCarry d (L+3) (i+6)) (by simpa only [hDK] using hDCol)
        have hUK : u (i+5)=17 ∨ u (i+5)=18 :=
          small_seventeen_eighteen (u (i+5)) (backCarry d (L+3) (i+6))
            (back_bit d (L+3) (i+6) hd)
            (by simpa only [hDK,hLDJ,hBDK,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hDMapK)
        have hRKLo : 15≤r (i+5) := small_high_u_r (r (i+5)) (u (i+5))
          (carry u (i+6)) (backCarry u (L+3) (i+6))
          (small_large_u_lower (u (i+5)) hUK) hUCol.2.2.1
          (by simpa only [hBUK] using hUMapK)
        exact False.elim (small_r_bounds_contradict (r (i+5)) hRKLo hRKHi)
      · exact hDK
    rcases small_nine_one_zero_ports (carry d (i+6)) (backCarry d (L+3) (i+6))
        (by simpa only [hDK] using hDCol) with ⟨hLDJ,hBDJ⟩
    have hUK : u (i+5)=9 := small_nine_after_ten (u (i+5))
      (by simpa only [hDK,hLDJ,hBDK,hBDJ,Nat.add_zero,Nat.zero_add] using hDMapK)
    rcases small_nine_one_one_ports (carry u (i+6)) (backCarry u (L+3) (i+6))
        (by simpa only [hUK] using hUCol) with ⟨hLUJ,hBUJ⟩
    have hRK : r (i+5)=0 := small_zero_after_twenty (r (i+5))
      (by simpa only [hUK,hLUJ,hBUK,hBUJ,Nat.add_zero,Nat.zero_add] using hUMapK)
    have hLRJ : carry r (i+6)=0 := small_zero_zero_low (carry r (i+6))
      0 (backCarry r (L+3) (i+6)) (by simpa only [hRK,hBRK] using hRcK)
    have hQK : q (i+5)=0 ∨ q (i+5)=1 := small_q_from_bit (q (i+5))
      (backCarry r (L+3) (i+6)) (back_bit r (L+3) (i+6) hr)
      (by simpa only [hRK,hLRJ,hBRK,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hRMapK)
    rcases small_one_zero_ports (q (i+5)) (carry q (i+6))
        (backCarry q (L+3) (i+5)) (backCarry q (L+3) (i+6)) hQcK hQK
        with ⟨hLQJ,hBQK⟩
    have hSK : s (i+5)=q (i+5) := by
      simpa only [hQH,hLQJ,hBQK,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hQMapK
    left
    exact ⟨hQH,hSHValue,hBDK,hBUK,hBRK,hDK,hUK,hRK,hQK,hSK⟩
  · have hDCol : ScalarColumn (d (i+5)) 1 (carry d (i+6)) 0
        (backCarry d (L+3) (i+6)) := by simpa only [hBDK] using hDcK
    have hUCol : ScalarColumn (u (i+5)) 1 (carry u (i+6)) 1
        (backCarry u (L+3) (i+6)) := by simpa only [hBUK] using hUcK
    have hDKHi : d (i+5)≤9 := small_zero_back_bound (d (i+5))
      (backCarry d (L+3) (i+6))
      (by simpa only [Nat.mul_zero,Nat.zero_add] using hDCol.2.2.2.2.2.2.2.2)
    have hDK : d (i+5)=8 := by
      rcases small_eight_or_nine (d (i+5)) hDKLo hDKHi with hDK | hDK
      · exact hDK
      ·
        rcases small_nine_one_zero_ports (carry d (i+6)) (backCarry d (L+3) (i+6))
            (by simpa only [hDK] using hDCol) with ⟨hLDJ,hBDJ⟩
        have hUK : u (i+5)=9 := small_nine_after_ten (u (i+5))
          (by simpa only [hDK,hLDJ,hBDK,hBDJ,Nat.add_zero,Nat.zero_add] using hDMapK)
        rcases small_nine_one_one_ports (carry u (i+6)) (backCarry u (L+3) (i+6))
            (by simpa only [hUK] using hUCol) with ⟨hLUJ,hBUJ⟩
        have hRK : r (i+5)=0 := small_zero_after_twenty (r (i+5))
          (by simpa only [hUK,hLUJ,hBUK,hBUJ,Nat.add_zero,Nat.zero_add] using hUMapK)
        exact False.elim (small_reflected_one_not_zero (r (i+5))
          (backCarry r (L+3) (i+6)) (back_bit r (L+3) (i+6) hr)
          (by simpa only [hBRK] using hRcK.2.2.2.2.2.2.2.1) hRK)
    have hLDJ : carry d (i+6)=0 := small_eight_one_low (carry d (i+6))
      0 (backCarry d (L+3) (i+6)) (by simpa only [hDK] using hDCol)
    have hUK : u (i+5)=17 ∨ u (i+5)=18 :=
      small_seventeen_eighteen (u (i+5)) (backCarry d (L+3) (i+6))
        (back_bit d (L+3) (i+6) hd)
        (by simpa only [hDK,hLDJ,hBDK,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hDMapK)
    have hRKLo : 15≤r (i+5) := small_high_u_r (r (i+5)) (u (i+5))
      (carry u (i+6)) (backCarry u (L+3) (i+6))
      (small_large_u_lower (u (i+5)) hUK) hUCol.2.2.1
      (by simpa only [hBUK] using hUMapK)
    rcases small_e_k_zero (e (i+5)) (carry e (i+6))
        (backCarry e (L+2) (i+5)) (backCarry e (L+2) (i+6)) hEcK
        (by simpa only [hDK] using hEMapK) with ⟨hEK,_hLEJ,_hBEK⟩
    have hAK : a (i+5)=9 := small_a_k_nine (a (i+5)) (carry a (i+6))
      (backCarry a (L+1) (i+5)) (backCarry a (L+1) (i+6)) hAcK
      (by simpa only [hEK,Nat.zero_add] using hAMapK)
    have hLRJ : carry r (i+6)=1 := small_high_zero_low (r (i+5))
      (carry r (i+6)) (backCarry r (L+3) (i+5))
      (backCarry r (L+3) (i+6)) hRcK hRKLo
    rcases small_q_range (q (i+5)) (r (i+5)) (backCarry r (L+3) (i+6))
        hRKLo hRcK.1 (back_bit r (L+3) (i+6) hr)
        (by simpa only [hLRJ,hBRK] using hRMapK) with ⟨hQKLo,hQKHi⟩
    rcases small_high_zero_ports (q (i+5)) (carry q (i+6))
        (backCarry q (L+3) (i+5)) (backCarry q (L+3) (i+6)) hQcK hQKLo
        with ⟨hLQJ,hBQK⟩
    have hSK : s (i+5)+8=q (i+5) := small_s_q_offset (s (i+5)) (q (i+5))
      (by simpa only [hQH,hLQJ,hBQK,Nat.add_assoc] using hQMapK)
    right; left
    exact ⟨hQH,hSHValue,hBDK,hBUK,hBRK,hDK,hEK,hAK,hUK,hRKLo,hRcK.1,
      hQKLo,hQKHi,hSK⟩
  · have hDCol : ScalarColumn (d (i+5)) 1 (carry d (i+6)) 1
        (backCarry d (L+3) (i+6)) := by simpa only [hBDK] using hDcK
    have hUCol : ScalarColumn (u (i+5)) 1 (carry u (i+6)) 1
        (backCarry u (L+3) (i+6)) := by simpa only [hBUK] using hUcK
    have hDLower : 9≤d (i+5) := small_reflected_one_lower (d (i+5))
      (backCarry d (L+3) (i+6)) (back_bit d (L+3) (i+6) hd)
      hDCol.2.2.2.2.2.2.2.1
    have hULowerK : 9≤u (i+5) := small_reflected_one_lower (u (i+5))
      (backCarry u (L+3) (i+6)) (back_bit u (L+3) (i+6) hu)
      hUCol.2.2.2.2.2.2.2.1
    have hLDJ : carry d (i+6)=1 := small_u_low_one (d (i+5))
      (carry d (i+6)) 1 (backCarry d (L+3) (i+6)) hDCol hDLower
    have hLUJ : carry u (i+6)=1 := small_u_low_one (u (i+5))
      (carry u (i+6)) 1 (backCarry u (L+3) (i+6)) hUCol hULowerK
    have hDMap : u (i+5)+20=2*d (i+5)+1+backCarry d (L+3) (i+6) := by
      simpa only [hLDJ,hBDK] using hDMapK
    have hUMap : r (i+5)+20=2*u (i+5)+1+backCarry u (L+3) (i+6) := by
      simpa only [hLUJ,hBUK] using hUMapK
    have hRKHi : r (i+5)≤9 := small_zero_back_bound (r (i+5))
      (backCarry r (L+3) (i+6))
      (by simpa only [hBRK,Nat.mul_zero,Nat.zero_add] using hRcK.2.2.2.2.2.2.2.2)
    have hDKLower : 14≤d (i+5) := small_d_fourteen_lower (d (i+5)) (u (i+5))
      (backCarry d (L+3) (i+6)) hULowerK (back_bit d (L+3) (i+6) hd) hDMap
    have hUKUpper : u (i+5)≤14 := small_u_fourteen_upper (u (i+5)) (r (i+5))
      (backCarry u (L+3) (i+6)) hRKHi hUMap
    have hDKUpper : d (i+5)≤16 := small_d_sixteen_upper (d (i+5)) (u (i+5))
      (backCarry d (L+3) (i+6)) hUKUpper hDMap
    right; right; left
    exact ⟨hQH,hSHValue,hBDK,hBUK,hBRK,
      small_fourteen_sixteen (d (i+5)) hDKLower hDKUpper⟩
  · have hDCol : ScalarColumn (d (i+5)) 1 (carry d (i+6)) 1
        (backCarry d (L+3) (i+6)) := by simpa only [hBDK] using hDcK
    have hUCol : ScalarColumn (u (i+5)) 1 (carry u (i+6)) 1
        (backCarry u (L+3) (i+6)) := by simpa only [hBUK] using hUcK
    have hDLower : 9≤d (i+5) := small_reflected_one_lower (d (i+5))
      (backCarry d (L+3) (i+6)) (back_bit d (L+3) (i+6) hd)
      hDCol.2.2.2.2.2.2.2.1
    have hULowerK : 9≤u (i+5) := small_reflected_one_lower (u (i+5))
      (backCarry u (L+3) (i+6)) (back_bit u (L+3) (i+6) hu)
      hUCol.2.2.2.2.2.2.2.1
    have hLDJ : carry d (i+6)=1 := small_u_low_one (d (i+5))
      (carry d (i+6)) 1 (backCarry d (L+3) (i+6)) hDCol hDLower
    have hLUJ : carry u (i+6)=1 := small_u_low_one (u (i+5))
      (carry u (i+6)) 1 (backCarry u (L+3) (i+6)) hUCol hULowerK
    have hDMap : u (i+5)+20=2*d (i+5)+1+backCarry d (L+3) (i+6) := by
      simpa only [hLDJ,hBDK] using hDMapK
    have hUMap : r (i+5)+20=2*u (i+5)+1+backCarry u (L+3) (i+6) := by
      simpa only [hLUJ,hBUK] using hUMapK
    have hRKLo : 9≤r (i+5) := small_reflected_one_lower (r (i+5))
      (backCarry r (L+3) (i+6)) (back_bit r (L+3) (i+6) hr)
      (by simpa only [hBRK] using hRcK.2.2.2.2.2.2.2.1)
    have hUKLower : 14≤u (i+5) := small_u_fourteen_lower (u (i+5)) (r (i+5))
      (backCarry u (L+3) (i+6)) hRKLo (back_bit u (L+3) (i+6) hu) hUMap
    have hDKLower : 16≤d (i+5) := small_d_sixteen_lower (d (i+5)) (u (i+5))
      (backCarry d (L+3) (i+6)) hUKLower (back_bit d (L+3) (i+6) hd) hDMap
    right; right; right
    exact ⟨hQH,hSHValue,hBDK,hBUK,hBRK,
      small_sixteen_eighteen (d (i+5)) hDKLower hDcK.1⟩

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFollowing

#print axioms P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFollowing.three_growing_zero_following_b_sixteen_fourteen_following
