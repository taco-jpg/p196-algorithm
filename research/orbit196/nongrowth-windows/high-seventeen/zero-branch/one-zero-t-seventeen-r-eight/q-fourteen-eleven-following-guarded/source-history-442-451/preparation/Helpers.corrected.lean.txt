import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenSixFollowing

/-! SOURCE_ONLY_UNCOMPILED. Private helper draft for the S_K11 following profile. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenElevenFollowing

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

private theorem q14_no_fourteen_indices (L i : Nat) (_h : i+11<L) :
    i+12≤L ∧ 0<i+12 ∧ i+12<L+1 ∧ i+12<L+2 ∧
    i+12<L+3 ∧ i+12<L+4 ∧ i+12-1=i+11 := by
  omega

private theorem q14_no_fourteen_a_cancel (e a c b : Nat)
    (_h : e+10*(c+1)=a+12+b) :
    e+10*c=a+2+b := by
  omega

private theorem q14_six_back_zero_upper (x n : Nat)
    (_h : x+n≤9) : x≤9 := by
  omega

private theorem q14_six_small_low (x c : Nat)
    (_hx : x≤9) (_h : 10*c≤x) : c=0 := by
  omega

private theorem q14_six_r_upper (r q n : Nat)
    (_hq : q≤9) (_h : q=2*r+n) : r≤4 := by
  omega

private theorem q14_six_u_upper (u r n : Nat)
    (_hr : r≤4) (_h : r=2*u+n) : u≤2 := by
  omega

private theorem q14_no_fourteen_e_upper (e a l c b : Nat)
    (_hb : b≤1) (_hi : a+l≤10*c+9)
    (_hm : e+10*c=a+2+b) : e≤12 := by
  omega

private theorem q14_eleven_k_row (d u r q s : Nat)
    (_h : (d=0 ∧ u=2 ∧ r=4 ∧ q=9 ∧ s=6) ∨
      (d=0 ∧ u=2 ∧ r=5 ∧ q=11 ∧ s=9) ∨
      (d=0 ∧ u=2 ∧ r=5 ∧ q=12 ∧ s=10) ∨
      (d=1 ∧ u=3 ∧ r=6 ∧ q=13 ∧ s=11))
    (_hs : s=11) : d=1 ∧ u=3 ∧ r=6 ∧ q=13 := by
  omega

private theorem q14_eleven_du_ports (d u r b n : Nat)
    (_hd : d=1) (_hu : u=3) (_hr : r=6)
    (_hdu : u=2*d+1+b) (_hur : r=2*u+n) : b=0 ∧ n=0 := by
  omega

private theorem q14_eleven_r_ports (r q c b : Nat)
    (_hr : r=6) (_hq : q=13)
    (_h : (r=9 ∧ q=9 ∧ c=1 ∧ b=0) ∨
      (r≤8 ∧ c=0 ∧ q=2*r+1+b)) : c=0 ∧ b=0 := by
  omega

private theorem q14_eleven_q_ports (q s c b n : Nat)
    (_hq : q=13) (_hs : s=11)
    (_h : (q≤8 ∧ s=q+7 ∧ c=0 ∧ b=0) ∨
      (q=9 ∧ s=6+b ∧ c=1 ∧ n=b) ∨
      (10≤q ∧ s+2=q ∧ c=1 ∧ b=1)) : c=1 ∧ b=1 := by
  omega

private theorem q14_eleven_s_ports (s v c b n : Nat)
    (_hs : s=11)
    (_h : (s=6 ∧ v=13+n ∧ c=0 ∧ b=0) ∨
      (s=9 ∧ v=9 ∧ c=1 ∧ b=0 ∧ n=0) ∨
      (s=9 ∧ v=0 ∧ c=1 ∧ b=1 ∧ n=1) ∨
      (s=10 ∧ v=1+n ∧ c=1 ∧ b=1) ∨
      (s=11 ∧ v=3+n ∧ c=1 ∧ b=1) ∨
      (s=14 ∧ v=9+n ∧ c=1 ∧ b=1)) : v=3+n ∧ c=1 ∧ b=1 := by
  omega

private theorem q14_eleven_v_small (v n : Nat)
    (_h : v=3+n) (_hn : n≤1) : v≤4 := by
  omega

private theorem q14_eleven_e_d (d e c n : Nat)
    (h : ScalarColumn e 1 c 1 n) (_he : e≤12)
    (_hm : d+10*(c+1)=e+11) : d≤3 ∧ e=d+9 ∧ c=1 := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_eleven_d_map (d u c n : Nat)
    (h : ScalarColumn d 0 c 0 n) (_hd : d≤3)
    (_hm : u+10*c=2*d+n) : c=0 ∧ u=2*d+n := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_eleven_q_s (q s c b n : Nat)
    (h : ScalarColumn q 1 c b n)
    (_hm : s+10*(c+1)=q+14+b) :
    3≤s ∧ s≤13 ∧ ((q≤8 ∧ s=q+4 ∧ c=0 ∧ b=0) ∨
      (q=9 ∧ s=3+b ∧ c=1 ∧ b=n) ∨
      (10≤q ∧ s+5=q ∧ c=1 ∧ b=1)) ∧ ((q≤8 ∧ s=q+4) ∨ (q=9 ∧ (s=3 ∨ s=4)) ∨ (10≤q ∧ s+5=q)) := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_eleven_guard_values (s n m : Nat)
    (_hlo : 3≤s) (_hhi : s≤13) (_hn : n≤1) (_hm : m≤1)
    (h : _root_.Direct196Nongrowth.DoubleLowGuard s (1+n) m) :
    s=4 ∨ s=5 ∨ s=6 ∨ s=9 ∨ s=10 ∨ s=11 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at h
  omega

private theorem q14_eleven_add_bit (x y b : Nat)
    (_hb : b≤1) (_hm : y=2*x+b) : y=2*x ∨ y=2*x+1 := by
  omega

private theorem q14_eleven_rows (d u r q s : Nat)
    (_hd : d≤2) (_hu : u≤4) (_hr : r≤9) (_hq : q≤18)
    (_hdu : u=2*d ∨ u=2*d+1) (_hur : r=2*u ∨ r=2*u+1)
    (_hrq : q=2*r ∨ q=2*r+1) (_hqs : (q≤8 ∧ s=q+4) ∨ (q=9 ∧ (s=3 ∨ s=4)) ∨ (10≤q ∧ s+5=q))
    (_hs : s=4 ∨ s=5 ∨ s=6 ∨ s=9 ∨ s=10 ∨ s=11) :
    (d=0 ∧ u=0 ∧ r=0 ∧ q=0 ∧ s=4) ∨
      (d=0 ∧ u=0 ∧ r=0 ∧ q=1 ∧ s=5) ∨
      (d=0 ∧ u=0 ∧ r=1 ∧ q=2 ∧ s=6) ∨
      (d=0 ∧ u=1 ∧ r=2 ∧ q=5 ∧ s=9) ∨
      (d=0 ∧ u=1 ∧ r=3 ∧ q=6 ∧ s=10) ∨
      (d=0 ∧ u=1 ∧ r=3 ∧ q=7 ∧ s=11) ∨
      (d=1 ∧ u=2 ∧ r=4 ∧ q=9 ∧ s=4) ∨
      (d=1 ∧ u=2 ∧ r=5 ∧ q=10 ∧ s=5) ∨
      (d=1 ∧ u=2 ∧ r=5 ∧ q=11 ∧ s=6) ∨
      (d=1 ∧ u=3 ∧ r=7 ∧ q=14 ∧ s=9) ∨
      (d=1 ∧ u=3 ∧ r=7 ∧ q=15 ∧ s=10) ∨
      (d=2 ∧ u=4 ∧ r=8 ∧ q=16 ∧ s=11) := by
  omega

private theorem q14_eleven_a_phase (d a c b n : Nat)
    (_hd : d≤2) (_ha : a≤18) (_hc : c≤1) (_hb : b≤1) (_hn : n≤1)
    (_hl : 10*b≤a+n) (_hh : a+n≤10*b+9)
    (_hm : d+9+10*c=a+2+b) : (d=0 ∧ ((a=7 ∧ c=0 ∧ b=0) ∨ (a=16 ∧ c=1 ∧ b=1))) ∨
      (d=1 ∧ ((a=8 ∧ c=0 ∧ b=0) ∨ (a=17 ∧ c=1 ∧ b=1))) ∨
      (d=2 ∧ ((a=9 ∧ c=0 ∧ b=0) ∨ (a=18 ∧ c=1 ∧ b=1))) := by
  omega

private theorem q14_eleven_s_v (s v c b n : Nat)
    (h : ScalarColumn s 1 c b n)
    (_hs : s=4 ∨ s=5 ∨ s=6 ∨ s=9 ∨ s=10 ∨ s=11)
    (_hm : v+10*(c+b)=2*s+1+n) :
    ((s=4 ∧ v=9+n ∧ c=0 ∧ b=0) ∨
      (s=5 ∧ v=11+n ∧ c=0 ∧ b=0) ∨
      (s=6 ∧ v=13+n ∧ c=0 ∧ b=0) ∨
      (s=9 ∧ v=9 ∧ c=1 ∧ b=0 ∧ n=0) ∨
      (s=9 ∧ v=0 ∧ c=1 ∧ b=1 ∧ n=1) ∨
      (s=10 ∧ v=1+n ∧ c=1 ∧ b=1) ∨
      (s=11 ∧ v=3+n ∧ c=1 ∧ b=1)) ∧ ((s=4 ∧ v=9+n) ∨ (s=5 ∧ v=11+n) ∨
      (s=6 ∧ v=13+n) ∨ (s=9 ∧ v=9 ∧ n=0) ∨
      (s=9 ∧ v=0 ∧ n=1) ∨ (s=10 ∧ v=1+n) ∨ (s=11 ∧ v=3+n)) := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_eleven_guard_four_nine (s n m : Nat)
    (_hs : s=4 ∨ s=9) (_hn : n≤1) (_hm : m≤1)
    (h : _root_.Direct196Nongrowth.DoubleLowGuard s (1+n) m) :
    n=1 ∨ m=1 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at h
  omega

private theorem q14_eleven_v_nine_source (s v n : Nat)
    (_hn : n≤1) (_hv : v=9) (_h : (s=4 ∧ v=9+n) ∨ (s=5 ∧ v=11+n) ∨
      (s=6 ∧ v=13+n) ∨ (s=9 ∧ v=9 ∧ n=0) ∨
      (s=9 ∧ v=0 ∧ n=1) ∨ (s=10 ∧ v=1+n) ∨ (s=11 ∧ v=3+n)) : (s=4 ∨ s=9) ∧ n=0 := by
  omega

private theorem q14_eleven_zero_or_one (n m : Nat)
    (_h : n=1 ∨ m=1) (_hn : n=0) : m=1 := by
  omega

private theorem q14_eleven_v_low (v c b n : Nat)
    (h : ScalarColumn v 0 c b n) (_hv : v≤8) : c=0 ∧ b=0 := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_eleven_v_high (v c b n : Nat)
    (h : ScalarColumn v 0 c b n) (_hv : 10≤v) : c=1 ∧ b=1 := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_eleven_v_nine (c b n : Nat)
    (h : ScalarColumn 9 0 c b n) (_hn : n=1) : c=0 ∧ b=1 ∧ n=1 := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenElevenFollowing
