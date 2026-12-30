import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineUpstream

/-!
SOURCE_ONLY_UNCOMPILED.
The literal V9-H full59 frame plus Q_H=9 and an explicit SAME guard at K=i+5.
Only the two existing Q_H9 rows are projected; their18-row parent classification
is retained, not recomputed. All compatible F/A phases are preserved.
No uniform9 ray, extra caller room, actual realization or native result is claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext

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

private theorem small_large_back_one (x b n : Nat)
    (hX : 10≤x) (hBit : b≤1) (hUpper : x+n≤10*b+9) : b=1 := by
  omega

private theorem small_exceptional_row (t d u r q s : Nat)
    (hQ : q=9)
    (hRows : (t=12 ∧
     ((d=9 ∧ u=0 ∧ r=1 ∧ q=3 ∧ s=4) ∨
      (d=9 ∧ u=0 ∧ r=1 ∧ q=4 ∧ s=5) ∨
      (d=10 ∧ u=1 ∧ r=2 ∧ q=5 ∧ s=6) ∨
      (d=10 ∧ u=1 ∧ r=3 ∧ q=8 ∧ s=9) ∨
      (d=10 ∧ u=2 ∧ r=5 ∧ q=12 ∧ s=4) ∨
      (d=11 ∧ u=3 ∧ r=6 ∧ q=13 ∧ s=5) ∨
      (d=11 ∧ u=3 ∧ r=6 ∧ q=14 ∧ s=6) ∨
      (d=11 ∧ u=4 ∧ r=8 ∧ q=17 ∧ s=9))) ∨
    (t=13 ∧
     ((d=11 ∧ u=4 ∧ r=9 ∧ q=0 ∧ s=1) ∨
      (d=12 ∧ u=5 ∧ r=11 ∧ q=3 ∧ s=4) ∨
      (d=12 ∧ u=5 ∧ r=11 ∧ q=4 ∧ s=5) ∨
      (d=12 ∧ u=6 ∧ r=12 ∧ q=5 ∧ s=6) ∨
      (d=12 ∧ u=6 ∧ r=13 ∧ q=8 ∧ s=9) ∨
      (d=13 ∧ u=7 ∧ r=14 ∧ q=9 ∧ s=0) ∨
      (d=13 ∧ u=7 ∧ r=14 ∧ q=9 ∧ s=1) ∨
      (d=13 ∧ u=7 ∧ r=15 ∧ q=12 ∧ s=4) ∨
      (d=13 ∧ u=8 ∧ r=16 ∧ q=13 ∧ s=5) ∨
      (d=13 ∧ u=8 ∧ r=16 ∧ q=14 ∧ s=6)))) :
    t=13 ∧ d=13 ∧ u=7 ∧ r=14 ∧ (s=0 ∨ s=1) := by
  rcases hRows with ⟨hT,hRows⟩ | ⟨hT,hRows⟩
  · rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 <;> omega
  · rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 <;> omega

private theorem small_large_low_one (x l c : Nat)
    (_hX : 10≤x) (_hBit : c≤1)
    (_hUpper : x+l≤10*c+9) : c=1 := by
  omega

private theorem small_reflected_zero_bound (x b : Nat)
    (_hUpper : x+b≤10*0+9) : x≤9 := by
  omega

private theorem small_u_window (y z b : Nat)
    (_hB : b≤1) (_hMap : z=2*y+b) :
    2*y≤z ∧ z≤2*y+1 := by
  constructor <;> omega

private theorem small_e_thirteen (e : Nat) (h : e+10=13) : e=3 := by
  omega

private theorem scalar_h_indices (L i : Nat) (_h : i+1<L) :
    i+3<L+2 ∧ i+4≤L+2 ∧ i+4<L+3 ∧ i+4<L+4 ∧
    0<i+4 ∧ (i+4)-1=i+3 := by
  omega


private theorem scalar_k_indices (L i : Nat) (h : i+4<L) :
    0<i+5 ∧ i+4<L+3 ∧ i+4<L+4 ∧
    i+5<L+1 ∧ i+5<L+2 ∧ i+5<L+3 ∧ i+5<L+4 ∧
    (i+5)-1=i+4 ∧ i+5≤L := by
  omega

private theorem scalar_k_reflection (L i : Nat) (h : i+5=L) :
    L-1-(i+4)=0 := by
  omega

private theorem scalar_k_strict (L i : Nat)
    (h : i+4<L) (hne : i+5≠L) : i+5<L := by
  omega

private theorem scalar_after_k_reflection (L i : Nat) (h : i+6=L) :
    L-1-(i+5)=0 := by
  omega

private theorem scalar_after_k_strict (L i : Nat)
    (h : i+5<L) (hne : i+6≠L) : i+6<L := by
  omega

private theorem small_twelve_thirteen_false (x : Nat)
    (h : x=12) (h' : x=13) : False := by
  omega

private theorem small_eleven_thirteen_false (x : Nat)
    (h : x=11) (h' : x=13) : False := by
  omega

private theorem small_h_not_eighteen (x : Nat)
    (h : x=1 ∨ x=10 ∨ x=9) : x≠18 := by
  omega

private theorem small_h_zero_backs (bd bu br : Nat)
    (hD : 7+20=2*13+1+bd)
    (hU : 14=2*7+bu)
    (hR : 9+20=2*14+1+br) :
    bd=0 ∧ bu=0 ∧ br=0 := by
  omega

private theorem small_h_q_relation (s b : Nat)
    (h : s+20=9+10+1+b) : s=b := by
  omega

private theorem small_nine_back_join (b n : Nat)
    (hb : b≤1) (hn : n≤1)
    (hLower : 10*b≤9+n) (hUpper : 9+n≤10*b+9) : b=n := by
  omega

private theorem small_h_s_low_zero (s c : Nat)
    (hs : s=0 ∨ s=1) (hLower : 10*c≤s+1) : c=0 := by
  omega

private theorem small_h_v_bound (s v b : Nat)
    (hs : s=0 ∨ s=1) (hb : b≤1) (h : v=2*s+1+b) : v≤4 := by
  omega

private theorem small_low_one_small (x c : Nat)
    (hx : x≤4) (hLower : 10*c≤x+1) : c=0 := by
  omega

private theorem small_back_small (x b n : Nat)
    (hx : x≤4) (hn : n≤1) (hLower : 10*b≤x+n) : b=0 := by
  omega

private theorem small_e_h_back (b : Nat) (h : 13=9+3+b) : b=1 := by
  omega

private theorem small_nine_back_next (n : Nat)
    (hn : n≤1) (h : 10≤9+n) : n=1 := by
  omega

private theorem small_u_four (u r b : Nat)
    (hr : r≤9) (h : r=2*u+b) : u≤4 := by
  omega

private theorem small_d_one (d u c b : Nat)
    (hd : d≤9) (hu : u≤4)
    (hLow : 10*c≤d+1) (hUpper : d+1≤10*c+9)
    (hMap : u+10*c=2*d+1+b) : d≤1 ∧ c=0 := by
  omega

private theorem small_d_u_window (d u b : Nat)
    (hb : b≤1) (h : u=2*d+1+b) :
    2*d+1≤u ∧ u≤2*d+2 := by
  omega

private theorem small_positive_u (d u b : Nat)
    (h : u=2*d+1+b) : 1≤u := by
  omega

private theorem small_r_two (u r : Nat)
    (hu : 1≤u) (h : 2*u≤r) : 2≤r := by
  omega

private theorem small_r_q_shape (r q c b : Nat)
    (hr : r≤9) (hb : b≤1)
    (hLow : 10*c≤r+1) (hUpper : r+1≤10*c+9)
    (hBack : r+b≤9) (hMap : q+10*c=2*r+1+b) :
    (2*r+1≤q ∧ q≤2*r+2) ∨ (r=9 ∧ q=9) := by
  by_cases hNine : r=9
  · exact Or.inr ⟨hNine,by omega⟩
  · exact Or.inl ⟨by omega,by omega⟩

private theorem small_q_five (r q : Nat)
    (hr : 2≤r)
    (h : (2*r+1≤q ∧ q≤2*r+2) ∨ (r=9 ∧ q=9)) : 5≤q := by
  rcases h with hSmall | hNine <;> omega

private theorem small_e_k_reduce (d e c : Nat)
    (h : d+10*(c+1)=e+9+0+1) : d+10*c=e := by
  omega

private theorem small_e_k_ports (e d c b : Nat)
    (hCol : ScalarColumn e 0 c 1 b) (hd : d≤1)
    (hMap : d+10*c=e) : e=d+10 ∧ c=1 := by
  rcases hCol with ⟨he,_hl,hc,_hb,hn,hLow,hUpper,hBack,hBackUpper⟩
  omega

private theorem small_a_h_bits (a c b n : Nat)
    (hA : a=5 ∨ a=14) (hCol : ScalarColumn a 1 c b n) :
    (a=5 ∧ c=0 ∧ b=0) ∨ (a=14 ∧ c=1 ∧ b=1) := by
  rcases hCol with ⟨ha,_hl,hc,hb,hn,hLow,hUpper,hBack,hBackUpper⟩
  rcases hA with hFive | hFourteen <;> omega

private theorem small_f_h_bits (f l c b n : Nat)
    (hF : f=1 ∨ f=10) (hCol : ScalarColumn f l c b n) :
    (f=1 ∧ c=0 ∧ b=0) ∨ (f=10 ∧ c=1 ∧ b=1) := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hUpper,hBack,hBackUpper⟩
  rcases hF with hOne | hTen <;> omega

private theorem small_a_large_reduce (a e c b : Nat)
    (h : e+10*(c+1)=a+14+1+b) : e+10*c=a+5+b := by
  omega

private theorem small_f_ten_reduce (a f c b : Nat)
    (h : a+10*(c+1)=f+10+1+b) : a+10*c=f+1+b := by
  omega

private theorem small_f_nine_reduce (a f c b : Nat)
    (h : a+10*(c+1)=f+9+0+b) : a+10*c+1=f+b := by
  omega

private theorem small_f_a_upper (a f l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hMap : a+10*c=f+1+b ∨ a+10*c+1=f+b) : a≤11 := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hUpper,hBack,hBackUpper⟩
  rcases hMap with hNormal | hSpecial <;> omega

private theorem small_a_k_ports (a e c b n : Nat)
    (hE : e=10 ∨ e=11) (hA : a≤11)
    (hb : b≤1) (hn : n≤1) (hBack : 10*b≤a+n)
    (hMap : e+10*c=a+5+b) : c=0 ∧ b=0 ∧ a+5=e := by
  rcases hE with hTen | hEleven <;> omega

private theorem small_a_k_relation (a d e : Nat)
    (hA : a+5=e) (hE : e=d+10) : a=d+5 := by
  omega

private theorem small_bit_cases (d : Nat) (h : d≤1) : d=0 ∨ d=1 := by
  omega

private theorem small_e_k_cases (e d : Nat)
    (hD : d≤1) (hE : e=d+10) : e=10 ∨ e=11 := by
  omega

private theorem small_a_k_cases (a d : Nat)
    (hD : d≤1) (hA : a=d+5) : a=5 ∨ a=6 := by
  omega

private theorem small_f_k_normal (f a l c b n : Nat)
    (hA : a=5 ∨ a=6) (hCol : ScalarColumn f l c b n)
    (hMap : a+10*c=f+1+b) :
    (f+1=a ∧ c=0 ∧ b=0) ∨ (f=a+8 ∧ c=1 ∧ b=1) := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hUpper,hBack,hBackUpper⟩
  have hC : c=0 ∨ c=1 := by omega
  rcases hC with hZero | hOne <;> omega

private theorem small_f_special_cancel (a f c : Nat)
    (h : a+10*c+1=f+1) : a+10*c=f := by
  omega

private theorem small_f_k_special (f a c n : Nat)
    (hA : a=5 ∨ a=6) (hCol : ScalarColumn f 0 c 1 n)
    (hMap : a+10*c=f) : c=1 ∧ f=a+10 := by
  rcases hCol with ⟨hf,_hl,hc,_hb,hn,hLow,hUpper,hBack,hBackUpper⟩
  omega

private theorem small_f_k_upper (f a : Nat)
    (ha : a≤6) (h : f+1=a ∨ f=a+8 ∨ f=a+10) : f≤16 := by
  omega

private theorem small_sixteen_not_eighteen (f : Nat)
    (hf : f≤16) : f≠18 := by
  omega

private theorem small_normal_f_cases (d a f : Nat)
    (hd : d≤1) (ha : a=d+5) (h : f+1=a ∨ f=a+8) :
    (d=0 ∧ a=5 ∧ (f=4 ∨ f=13)) ∨
    (d=1 ∧ a=6 ∧ (f=5 ∨ f=14)) := by
  omega

private theorem small_special_f_cases (d a f : Nat)
    (hd : d≤1) (ha : a=d+5) (h : f=a+10) :
    (d=0 ∧ a=5 ∧ f=15) ∨ (d=1 ∧ a=6 ∧ f=16) := by
  omega

private theorem small_q_k_zero (q s c : Nat)
    (h : s+10*(c+0)=q+9+1+0) : s+10*c=q+10 := by
  omega

private theorem small_q_k_one (q s c : Nat)
    (h : s+10*(c+1)=q+9+1+1) : s+10*c=q+1 := by
  omega

private theorem small_reflected_one_lower (q n : Nat)
    (hn : n≤1) (h : 10≤q+n) : 9≤q := by
  omega

private theorem small_q_high_carry (q c : Nat)
    (hq : 9≤q) (hc : c≤1) (h : q+1≤10*c+9) : c=1 := by
  omega

private theorem small_q_s_one_relation (q s c : Nat)
    (hc : c=1) (h : s+10*c=q+1) : s+9=q := by
  omega

private theorem small_q_s_one_upper (q s : Nat)
    (hq : q≤18) (h : s+9=q) : s≤9 := by
  omega

private theorem small_s_one_not_nine (b n c m v : Nat)
    (hb : b≤1) (hn : n≤1) (hc : c≤1) (hm : m≤1)
    (hSUpper : 9+n≤10*b+9)
    (hMap : v+10*b=18+n)
    (hVUpper : v+m≤10*c+9)
    (hH : _root_.Direct196Nongrowth.DoubleLowGuard 1 (1+b) (1+c))
    (hK : _root_.Direct196Nongrowth.DoubleLowGuard 9 n m) : False := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hH hK
  omega

private theorem small_q_zero_pairs (q s c : Nat)
    (hqLower : 5≤q) (hqUpper : q≤9) (hc : c≤1)
    (hLow : 10*c≤q+1) (hUpper : q+1≤10*c+9)
    (hMap : s+10*c=q+10) (hNotThree : s%5≠3) :
    (q=5 ∧ s=15) ∨ (q=6 ∧ s=16) ∨
    (q=7 ∧ s=17) ∨ (q=9 ∧ s=9) := by
  omega

private theorem small_q_one_pairs (q s : Nat)
    (hs : s≤9) (hMap : s+9=q)
    (hNotThree : s%5≠3) (hNotNine : s≠9) :
    (q=9 ∧ s=0) ∨ (q=10 ∧ s=1) ∨ (q=11 ∧ s=2) ∨
    (q=13 ∧ s=4) ∨ (q=14 ∧ s=5) ∨
    (q=15 ∧ s=6) ∨ (q=16 ∧ s=7) := by
  omega

private theorem small_chain_k_zero (d u r q s : Nat)
    (hD : 2*d+1≤u ∧ u≤2*d+2)
    (hU : 2*u≤r ∧ r≤2*u+1)
    (hR : (2*r+1≤q ∧ q≤2*r+2) ∨ (r=9 ∧ q=9))
    (hQ : (q=5 ∧ s=15) ∨ (q=6 ∧ s=16) ∨
      (q=7 ∧ s=17) ∨ (q=9 ∧ s=9)) :
    (d=0 ∧ u=1 ∧ r=2 ∧ q=5 ∧ s=15) ∨
    (d=0 ∧ u=1 ∧ r=2 ∧ q=6 ∧ s=16) ∨
    (d=0 ∧ u=1 ∧ r=3 ∧ q=7 ∧ s=17) ∨
    (d=0 ∧ u=2 ∧ r=4 ∧ q=9 ∧ s=9) ∨
    (d=1 ∧ u=4 ∧ r=9 ∧ q=9 ∧ s=9) := by
  rcases hQ with h5 | h6 | h7 | h9 <;>
    rcases hR with hSmall | hNine <;> omega

private theorem small_chain_k_one (d u r q s : Nat)
    (hD : 2*d+1≤u ∧ u≤2*d+2)
    (hU : 2*u≤r ∧ r≤2*u+1)
    (hR : (2*r+1≤q ∧ q≤2*r+2) ∨ (r=9 ∧ q=9))
    (hQ : (q=9 ∧ s=0) ∨ (q=10 ∧ s=1) ∨ (q=11 ∧ s=2) ∨
      (q=13 ∧ s=4) ∨ (q=14 ∧ s=5) ∨
      (q=15 ∧ s=6) ∨ (q=16 ∧ s=7)) :
    (d=0 ∧ u=2 ∧ r=4 ∧ q=9 ∧ s=0) ∨
    (d=0 ∧ u=2 ∧ r=4 ∧ q=10 ∧ s=1) ∨
    (d=0 ∧ u=2 ∧ r=5 ∧ q=11 ∧ s=2) ∨
    (d=1 ∧ u=3 ∧ r=6 ∧ q=13 ∧ s=4) ∨
    (d=1 ∧ u=3 ∧ r=6 ∧ q=14 ∧ s=5) ∨
    (d=1 ∧ u=3 ∧ r=7 ∧ q=15 ∧ s=6) ∨
    (d=1 ∧ u=3 ∧ r=7 ∧ q=16 ∧ s=7) ∨
    (d=1 ∧ u=4 ∧ r=9 ∧ q=9 ∧ s=0) := by
  rcases hQ with h9 | h10 | h11 | h13 | h14 | h15 | h16 <;>
    rcases hR with hSmall | hNine <;> omega

private theorem small_zero_s_cases (q s : Nat)
    (h : (q=5 ∧ s=15) ∨ (q=6 ∧ s=16) ∨
      (q=7 ∧ s=17) ∨ (q=9 ∧ s=9)) :
    s=9 ∨ s=15 ∨ s=16 ∨ s=17 := by
  omega

private theorem small_zero_branch_s_back (s b n m : Nat)
    (hs : s=9 ∨ s=15 ∨ s=16 ∨ s=17)
    (hb : b≤1) (hn : n≤1) (hm : m≤1)
    (hUpper : s+n≤10*b+9)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard s n m) : b=1 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  rcases hs with hNine | hFifteen | hSixteen | hSeventeen <;> omega

private theorem small_guard_nine_zero_inlets (n m : Nat)
    (hn : n≤1) (hm : m≤1)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard 9 n m) :
    n=1 ∧ m=1 := by
  have h := (_root_.Direct196Nongrowth.double_guard_nine n m).mp hGuard
  omega

private theorem small_nine_v (v : Nat) (h : v+10=18+1) : v=9 := by
  omega

private theorem small_high_s_profile (s v n m : Nat)
    (hs : s=15 ∨ s=16 ∨ s=17) (hn : n≤1) (hm : m≤1)
    (hMap : v+20=2*s+n)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard s n m) :
    (10≤v ∧ v≤14) ∧
    ((s=15 ∧ (v=10 ∨ v=11)) ∨
     (s=16 ∧ (v=12 ∨ v=13)) ∨
     (s=17 ∧ v=14 ∧ n=0)) := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  rcases hs with hFifteen | hSixteen | hSeventeen <;> omega

private theorem small_high_s_lower (s : Nat)
    (hs : s=15 ∨ s=16 ∨ s=17) : 10≤s := by
  omega

private theorem small_one_s_seven (s : Nat)
    (hs : s≤9) (hNotThree : s%5≠3) (hNotNine : s≠9) : s≤7 := by
  omega

private theorem small_seven_back_zero (s b n : Nat)
    (hs : s≤7) (hn : n≤1) (hLower : 10*b≤s+n) : b=0 := by
  omega

private theorem small_one_s_cases (q s : Nat)
    (h : (q=9 ∧ s=0) ∨ (q=10 ∧ s=1) ∨ (q=11 ∧ s=2) ∨
      (q=13 ∧ s=4) ∨ (q=14 ∧ s=5) ∨
      (q=15 ∧ s=6) ∨ (q=16 ∧ s=7)) :
    s=0 ∨ s=1 ∨ s=2 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 := by
  omega

private theorem small_one_v_profiles (s v n m : Nat)
    (hs : s=0 ∨ s=1 ∨ s=2 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7)
    (hn : n≤1) (hm : m≤1) (hMap : v=2*s+n)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard s n m) :
    (s=0 ∧ (v=0 ∨ v=1)) ∨
    (s=1 ∧ (v=2 ∨ v=3)) ∨
    (s=2 ∧ v=4 ∧ n=0) ∨
    (s=4 ∧ v=9 ∧ n=1 ∧ m=1) ∨
    (s=5 ∧ (v=10 ∨ v=11)) ∨
    (s=6 ∧ (v=12 ∨ v=13)) ∨
    (s=7 ∧ v=14 ∧ n=0) := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  rcases hs with hZero | hOne | hTwo | hFour | hFive | hSix | hSeven <;> omega


theorem three_growing_zero_following_a9_v_nine_exceptional_next (f a e d : Nat → Nat) (L i : Nat)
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
      (carry v (i+5)+backCarry v (L+4) (i+6))) :
    ((i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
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
       (s (i+5)=7 ∧ v (i+5)=14 ∧ backCarry s (L+4) (i+6)=0)))) := by
  have hPrior :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineUpstream.three_growing_zero_following_a9_v_nine_upstream
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard
  have hRetained := hPrior
  rcases hPrior with
    ⟨hParent,hLeading,hHRoom,hTPorts,_hTPhases,_hEHBound,hLEK,
      hEMapH,_hAMapH,_hFMapH,hUpRows⟩
  rcases hLeading with ⟨hFZero,_hAZero,_hEZero⟩
  rcases hTPorts with ⟨_hAD,hETMap,hLAH,_hBAT⟩
  rcases hParent with
    ⟨hEHWidth,_hETSmall,hLEH,_hBET,_hDHLower,_hDHUpper,
      _hUHUpper,_hSHUpper,hLDK,hLUK,hSVH,hDownRows⟩
  have hRowChoices : (d (i+3)=12 ∧
     ((d (i+4)=9 ∧ u (i+4)=0 ∧ r (i+4)=1 ∧ q (i+4)=3 ∧ s (i+4)=4) ∨
      (d (i+4)=9 ∧ u (i+4)=0 ∧ r (i+4)=1 ∧ q (i+4)=4 ∧ s (i+4)=5) ∨
      (d (i+4)=10 ∧ u (i+4)=1 ∧ r (i+4)=2 ∧ q (i+4)=5 ∧ s (i+4)=6) ∨
      (d (i+4)=10 ∧ u (i+4)=1 ∧ r (i+4)=3 ∧ q (i+4)=8 ∧ s (i+4)=9) ∨
      (d (i+4)=10 ∧ u (i+4)=2 ∧ r (i+4)=5 ∧ q (i+4)=12 ∧ s (i+4)=4) ∨
      (d (i+4)=11 ∧ u (i+4)=3 ∧ r (i+4)=6 ∧ q (i+4)=13 ∧ s (i+4)=5) ∨
      (d (i+4)=11 ∧ u (i+4)=3 ∧ r (i+4)=6 ∧ q (i+4)=14 ∧ s (i+4)=6) ∨
      (d (i+4)=11 ∧ u (i+4)=4 ∧ r (i+4)=8 ∧ q (i+4)=17 ∧ s (i+4)=9))) ∨
    (d (i+3)=13 ∧
     ((d (i+4)=11 ∧ u (i+4)=4 ∧ r (i+4)=9 ∧ q (i+4)=0 ∧ s (i+4)=1) ∨
      (d (i+4)=12 ∧ u (i+4)=5 ∧ r (i+4)=11 ∧ q (i+4)=3 ∧ s (i+4)=4) ∨
      (d (i+4)=12 ∧ u (i+4)=5 ∧ r (i+4)=11 ∧ q (i+4)=4 ∧ s (i+4)=5) ∨
      (d (i+4)=12 ∧ u (i+4)=6 ∧ r (i+4)=12 ∧ q (i+4)=5 ∧ s (i+4)=6) ∨
      (d (i+4)=12 ∧ u (i+4)=6 ∧ r (i+4)=13 ∧ q (i+4)=8 ∧ s (i+4)=9) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=14 ∧ q (i+4)=9 ∧ s (i+4)=0) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=14 ∧ q (i+4)=9 ∧ s (i+4)=1) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=15 ∧ q (i+4)=12 ∧ s (i+4)=4) ∨
      (d (i+4)=13 ∧ u (i+4)=8 ∧ r (i+4)=16 ∧ q (i+4)=13 ∧ s (i+4)=5) ∨
      (d (i+4)=13 ∧ u (i+4)=8 ∧ r (i+4)=16 ∧ q (i+4)=14 ∧ s (i+4)=6))) := by
    rcases hDownRows with hTwelve | hThirteen
    · exact Or.inl ⟨hTwelve.1,hTwelve.2.2⟩
    · exact Or.inr ⟨hThirteen.1,hThirteen.2.2⟩
  rcases small_exceptional_row (d (i+3)) (d (i+4)) (u (i+4))
    (r (i+4)) (q (i+4)) (s (i+4)) hQExceptional hRowChoices with
    ⟨hDT,hDH,hUH,hRH,hSHCases⟩
  have hEHAndUp :
      e (i+4)=9 ∧
      ((a (i+4)=5 ∧ (f (i+4)=1 ∨ f (i+4)=10)) ∨
       (a (i+4)=14 ∧ f (i+4)=9 ∧ carry f (i+4)=0 ∧
        carry f (i+5)=0 ∧ backCarry f L (i+4)=1 ∧ backCarry f L (i+5)=1)) := by
    rcases hUpRows with ⟨hTwelve,_hRows⟩ | ⟨_hThirteen,hRows⟩
    · exact False.elim
        (small_twelve_thirteen_false (d (i+3)) hTwelve hDT)
    · rcases hRows with hEleven | ⟨_hDChoices,hENine,hAChoices⟩
      · exact False.elim
          (small_eleven_thirteen_false (d (i+4)) hEleven.1 hDH)
      · exact ⟨hENine,hAChoices⟩
  rcases hEHAndUp with ⟨hEH,hHUp⟩
  have hFHCases : f (i+4)=1 ∨ f (i+4)=10 ∨ f (i+4)=9 := by
    rcases hHUp with ⟨_hA,hF⟩ | ⟨_hA,hF,_hRest⟩
    · rcases hF with hOne | hTen
      · exact Or.inl hOne
      · exact Or.inr (Or.inl hTen)
    · exact Or.inr (Or.inr hF)
  have hKNe : i+5≠L := by
    intro hEqual
    have hReflect := hf.2.2.2.1 (i+4) hHRoom
    rw [scalar_k_reflection L i hEqual] at hReflect
    exact small_h_not_eighteen (f (i+4)) hFHCases (hReflect.trans hFZero)
  have hKRoom : i+5<L := scalar_k_strict L i hHRoom hKNe
  rcases scalar_k_indices L i hHRoom with
    ⟨hKPositive,hHN,hHM,hKA,hKE,hKN,hKM,hKPred,_hKLe⟩
  have hHA : i+4<L+1 := Nat.lt_trans hHRoom (Nat.lt_succ_self L)
  have hRaw :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineCorrelated.three_growing_zero_following_a9_v_nine_correlated
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard
  rcases hRaw.2 with
    ⟨_hST,_hVT,hLSH,hLVH,hBSH,_hVBJoin,hLDH,hBDH,hLUH,hBUH,
      hLRH,hTBranches⟩
  have hTPhase :
      q (i+3)=10 ∧ backCarry r (L+3) (i+4)=1 ∧
      carry q (i+4)=1 ∧ backCarry q (L+3) (i+3)=1 := by
    rcases hTBranches with hTwelve | hThirteen
    · exact False.elim
        (small_twelve_thirteen_false (d (i+3)) hTwelve.1 hDT)
    · rcases hThirteen with
        ⟨_hD,_hU,_hR,hQ,hBR,hLQ,hBQ,_hF⟩
      exact ⟨hQ,hBR,hLQ,hBQ⟩
  rcases hTPhase with ⟨hQT,hBRH,hLQH,hBQT⟩
  have hDcH := column_constraints d (L+3) (i+4) hd hHN
  have hUcH := column_constraints u (L+3) (i+4) hu hHN
  have hRcH := column_constraints r (L+3) (i+4) hr hHN
  have hQcH := column_constraints q (L+3) (i+4) hq hHN
  have hScH := column_constraints s (L+4) (i+4) hs hHM
  have hVcH := column_constraints v (L+4) (i+4) hv hHM
  have hEcH := column_constraints e (L+2) (i+4) he hEHWidth
  have hAcH := column_constraints a (L+1) (i+4) ha hHA
  have hFcH := column_constraints f L (i+4) hf hHRoom
  have hLRK : carry r (i+5)=1 :=
    small_large_low_one (r (i+4)) (carry r (i+4)) (carry r (i+5))
      (by simpa only [hRH] using (by decide : (10 : Nat)≤14))
      hRcH.2.2.1 hRcH.2.2.2.2.2.2.1
  have hDMapH := nongrowing_balance d (L+3) (i+4) hd hHN hDNG
  rw [hDU (i+4) hHN] at hDMapH
  have hUMapH := nongrowing_balance u (L+3) (i+4) hu hHN hUNG
  rw [hUR (i+4) hHN] at hUMapH
  have hRMapH := nongrowing_balance r (L+3) (i+4) hr hHN hRNG
  rw [hRQ (i+4) hHN] at hRMapH
  rcases small_h_zero_backs
    (backCarry d (L+3) (i+5)) (backCarry u (L+3) (i+5))
    (backCarry r (L+3) (i+5))
    (by simpa only [hUH,hDH,hLDK,hBDH,hLDH] using hDMapH)
    (by simpa only [hRH,hUH,hLUK,hBUH,hLUH,
      Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hUMapH)
    (by simpa only [hQExceptional,hRH,hLRK,hBRH,hLRH] using hRMapH) with
    ⟨hBDK,hBUK,hBRK⟩
  have hLQK : carry q (i+5)=1 :=
    small_q_high_carry 9 (carry q (i+5)) (Nat.le_refl 9)
      hQcH.2.2.1
      (by simpa only [hQExceptional,hLQH] using hQcH.2.2.2.2.2.2.1)
  have hHIndices := scalar_h_indices L i hRoom
  have hQMapH := growing_balance q (L+3) (i+4) hq
    hHIndices.2.2.2.2.1 hHN hQG
  rw [hQS (i+4) hHN] at hQMapH
  have hHPred : (i+4)-1=i+3 := hHIndices.2.2.2.2.2
  have hSHBQ : s (i+4)=backCarry q (L+3) (i+4) :=
    small_h_q_relation (s (i+4)) (backCarry q (L+3) (i+4))
      (by simpa only [hHPred,hLQK,hBQT,hQExceptional,hQT,hLQH] using hQMapH)
  have hBQH : backCarry q (L+3) (i+4)=s (i+4) := hSHBQ.symm
  have hQBJoin :=
    small_nine_back_join (backCarry q (L+3) (i+4))
      (backCarry q (L+3) (i+5)) hQcH.2.2.2.1 hQcH.2.2.2.2.1
      (by simpa only [hQExceptional] using hQcH.2.2.2.2.2.2.2.1)
      (by simpa only [hQExceptional] using hQcH.2.2.2.2.2.2.2.2)
  have hBQK : backCarry q (L+3) (i+5)=s (i+4) := hQBJoin.symm.trans hBQH
  have hLSK : carry s (i+5)=0 :=
    small_h_s_low_zero (s (i+4)) (carry s (i+5)) hSHCases
      (by simpa only [hLSH] using hScH.2.2.2.2.2.1)
  have hVHMap : v (i+4)=2*s (i+4)+1+backCarry s (L+4) (i+5) := by
    simpa only [hLSK,Nat.mul_zero,Nat.add_zero] using hSVH
  have hVHBound : v (i+4)≤4 :=
    small_h_v_bound (s (i+4)) (v (i+4)) (backCarry s (L+4) (i+5))
      hSHCases hScH.2.2.2.2.1 hVHMap
  have hLVK : carry v (i+5)=0 :=
    small_low_one_small (v (i+4)) (carry v (i+5)) hVHBound
      (by simpa only [hLVH] using hVcH.2.2.2.2.2.1)
  have hBVH : backCarry v (L+4) (i+4)=0 :=
    small_back_small (v (i+4)) (backCarry v (L+4) (i+4))
      (backCarry v (L+4) (i+5)) hVHBound hVcH.2.2.2.2.1
      hVcH.2.2.2.2.2.2.2.1
  have hET : e (i+3)=3 :=
    small_e_thirteen (e (i+3)) (by simpa only [hDT] using hETMap)
  have hBEH : backCarry e (L+2) (i+4)=1 :=
    small_e_h_back (backCarry e (L+2) (i+4))
      (by simpa only [hDH,hEH,hET] using hEMapH)
  have hBEK : backCarry e (L+2) (i+5)=1 :=
    small_nine_back_next (backCarry e (L+2) (i+5))
      hEcH.2.2.2.2.1
      (by simpa only [hBEH,hEH] using hEcH.2.2.2.2.2.2.2.1)
  have hGuardH :
      _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
        (1+backCarry s (L+4) (i+5)) (1+backCarry v (L+4) (i+5)) := by
    simpa only [hLSH,hLVH] using hSuccessorGuard
  have hGuardK :
      _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
        (backCarry s (L+4) (i+6)) (backCarry v (L+4) (i+6)) := by
    simpa only [hLSK,hLVK,Nat.zero_add] using hNextGuard
  have hDcK := column_constraints d (L+3) (i+5) hd hKN
  have hUcK := column_constraints u (L+3) (i+5) hu hKN
  have hRcK := column_constraints r (L+3) (i+5) hr hKN
  have hQcK := column_constraints q (L+3) (i+5) hq hKN
  have hScK := column_constraints s (L+4) (i+5) hs hKM
  have hVcK := column_constraints v (L+4) (i+5) hv hKM
  have hEcK := column_constraints e (L+2) (i+5) he hKE
  have hAcK := column_constraints a (L+1) (i+5) ha hKA
  have hFcK := column_constraints f L (i+5) hf hKRoom
  have hDKNine : d (i+5)≤9 :=
    small_reflected_zero_bound (d (i+5)) (backCarry d (L+3) (i+6))
      (by simpa only [hBDK] using hDcK.2.2.2.2.2.2.2.2)
  have hUKNine : u (i+5)≤9 :=
    small_reflected_zero_bound (u (i+5)) (backCarry u (L+3) (i+6))
      (by simpa only [hBUK] using hUcK.2.2.2.2.2.2.2.2)
  have hRKNine : r (i+5)≤9 :=
    small_reflected_zero_bound (r (i+5)) (backCarry r (L+3) (i+6))
      (by simpa only [hBRK] using hRcK.2.2.2.2.2.2.2.2)
  have hLUNext : carry u (i+6)=0 :=
    small_low_zero (u (i+5)) (carry u (i+6)) hUKNine
      (by simpa only [hLUK] using hUcK.2.2.2.2.2.1)
  have hUMapK : r (i+5)=2*u (i+5)+backCarry u (L+3) (i+6) := by
    have h := nongrowing_balance u (L+3) (i+5) hu hKN hUNG
    rw [hUR (i+5) hKN] at h
    simpa only [hLUNext,hBUK,hLUK,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using h
  have hUKFour : u (i+5)≤4 :=
    small_u_four (u (i+5)) (r (i+5)) (backCarry u (L+3) (i+6)) hRKNine hUMapK
  have hDMapKRaw : u (i+5)+10*carry d (i+6)=
      2*d (i+5)+1+backCarry d (L+3) (i+6) := by
    have h := nongrowing_balance d (L+3) (i+5) hd hKN hDNG
    rw [hDU (i+5) hKN] at h
    simpa only [hBDK,hLDK,Nat.add_zero] using h
  rcases small_d_one (d (i+5)) (u (i+5)) (carry d (i+6))
    (backCarry d (L+3) (i+6)) hDKNine hUKFour
    (by simpa only [hLDK] using hDcK.2.2.2.2.2.1)
    (by simpa only [hLDK] using hDcK.2.2.2.2.2.2.1) hDMapKRaw with
    ⟨hDKOne,hLDNext⟩
  have hDMapK : u (i+5)=2*d (i+5)+1+backCarry d (L+3) (i+6) := by
    simpa only [hLDNext,Nat.mul_zero,Nat.add_zero] using hDMapKRaw
  have hRMapK : q (i+5)+10*carry r (i+6)=
      2*r (i+5)+1+backCarry r (L+3) (i+6) := by
    have h := nongrowing_balance r (L+3) (i+5) hr hKN hRNG
    rw [hRQ (i+5) hKN] at h
    simpa only [hBRK,hLRK,Nat.add_zero] using h
  have hDWindow := small_d_u_window (d (i+5)) (u (i+5))
    (backCarry d (L+3) (i+6)) hDcK.2.2.2.2.1 hDMapK
  have hUWindow := small_u_window (u (i+5)) (r (i+5))
    (backCarry u (L+3) (i+6)) hUcK.2.2.2.2.1 hUMapK
  have hRShape := small_r_q_shape (r (i+5)) (q (i+5))
    (carry r (i+6)) (backCarry r (L+3) (i+6)) hRKNine hRcK.2.2.2.2.1
    (by simpa only [hLRK] using hRcK.2.2.2.2.2.1)
    (by simpa only [hLRK] using hRcK.2.2.2.2.2.2.1)
    (by simpa only [hBRK,Nat.mul_zero,Nat.zero_add] using hRcK.2.2.2.2.2.2.2.2)
    hRMapK
  have hRKTwo : 2≤r (i+5) :=
    small_r_two (u (i+5)) (r (i+5))
      (small_positive_u (d (i+5)) (u (i+5)) (backCarry d (L+3) (i+6)) hDMapK)
      hUWindow.1
  have hQKFive : 5≤q (i+5) := small_q_five (r (i+5)) (q (i+5)) hRKTwo hRShape
  have hQMapK : s (i+5)+10*(carry q (i+6)+s (i+4))=
      q (i+5)+9+1+s (i+4) := by
    have h := growing_balance q (L+3) (i+5) hq hKPositive hKN hQG
    rw [hQS (i+5) hKN] at h
    simpa only [hKPred,hQExceptional,hLQK,hBQH,hBQK] using h
  have hSMapK : v (i+5)+10*(carry s (i+6)+backCarry s (L+4) (i+5))=
      2*s (i+5)+backCarry s (L+4) (i+6) := by
    have h := nongrowing_balance s (L+4) (i+5) hs hKM hSNG
    rw [hSV (i+5) hKM] at h
    simpa only [hLSK,Nat.add_zero] using h
  have hEMapKRaw := growing_balance e (L+2) (i+5) he hKPositive hKE hEG
  rw [hED (i+5) hKE] at hEMapKRaw
  have hEMapK : d (i+5)+10*carry e (i+6)=e (i+5) :=
    small_e_k_reduce (d (i+5)) (e (i+5)) (carry e (i+6))
      (by simpa only [hKPred,hBEH,hEH,hLEK,hBEK] using hEMapKRaw)
  rcases small_e_k_ports (e (i+5)) (d (i+5)) (carry e (i+6))
    (backCarry e (L+2) (i+6))
    (by simpa only [ScalarColumn,hLEK,hBEK] using hEcK)
    hDKOne hEMapK with ⟨hEK,hLENext⟩
  have hAHCases : a (i+4)=5 ∨ a (i+4)=14 := by
    rcases hHUp with hFive | hFourteen
    · exact Or.inl hFive.1
    · exact Or.inr hFourteen.1
  have hABits := small_a_h_bits (a (i+4)) (carry a (i+5))
    (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
    hAHCases (by simpa only [ScalarColumn,hLAH] using hAcH)
  have hAMapKRaw := growing_balance a (L+1) (i+5) ha hKPositive hKA hAG
  rw [hAE (i+5) hKA] at hAMapKRaw
  have hAMapK : e (i+5)+10*carry a (i+6)=
      a (i+5)+5+backCarry a (L+1) (i+5) := by
    rcases hABits with ⟨hA,hLow,hBack⟩ | ⟨hA,hLow,hBack⟩
    · simpa only [hKPred,hA,hLow,hBack,Nat.add_zero] using hAMapKRaw
    · exact small_a_large_reduce (a (i+5)) (e (i+5)) (carry a (i+6))
        (backCarry a (L+1) (i+5))
        (by simpa only [hKPred,hA,hLow,hBack] using hAMapKRaw)
  have hFMapKRaw := growing_balance f L (i+5) hf hKPositive hKRoom hFG
  rw [hFA (i+5) hKRoom] at hFMapKRaw
  have hFMapChoice :
      (a (i+4)=5 ∧ (f (i+4)=1 ∨ f (i+4)=10) ∧
        a (i+5)+10*carry f (i+6)=f (i+5)+1+backCarry f L (i+5)) ∨
      (a (i+4)=14 ∧ f (i+4)=9 ∧ carry f (i+5)=0 ∧
        backCarry f L (i+5)=1 ∧
        a (i+5)+10*carry f (i+6)+1=f (i+5)+backCarry f L (i+5)) := by
    rcases hHUp with ⟨hA,hF⟩ | ⟨hA,hF,_hLH,hLK,hBH,hBK⟩
    · have hFBits := small_f_h_bits (f (i+4)) (carry f (i+4))
        (carry f (i+5)) (backCarry f L (i+4)) (backCarry f L (i+5))
        hF (by simpa only [ScalarColumn] using hFcH)
      refine Or.inl ⟨hA,hF,?_⟩
      rcases hFBits with ⟨hFOne,hLow,hBack⟩ | ⟨hFTen,hLow,hBack⟩
      · simpa only [hKPred,hFOne,hLow,hBack,Nat.add_zero] using hFMapKRaw
      · exact small_f_ten_reduce (a (i+5)) (f (i+5)) (carry f (i+6))
          (backCarry f L (i+5))
          (by simpa only [hKPred,hFTen,hLow,hBack] using hFMapKRaw)
    · exact Or.inr ⟨hA,hF,hLK,hBK,
        small_f_nine_reduce (a (i+5)) (f (i+5)) (carry f (i+6))
          (backCarry f L (i+5))
          (by simpa only [hKPred,hF,hLK,hBH] using hFMapKRaw)⟩
  have hFMapSimple :
      a (i+5)+10*carry f (i+6)=f (i+5)+1+backCarry f L (i+5) ∨
      a (i+5)+10*carry f (i+6)+1=f (i+5)+backCarry f L (i+5) := by
    rcases hFMapChoice with hNormal | hSpecial
    · exact Or.inl hNormal.2.2
    · exact Or.inr hSpecial.2.2.2.2
  have hAKUpper : a (i+5)≤11 :=
    small_f_a_upper (a (i+5)) (f (i+5)) (carry f (i+5))
      (carry f (i+6)) (backCarry f L (i+5)) (backCarry f L (i+6))
      (by simpa only [ScalarColumn] using hFcK) hFMapSimple
  have hEKCases := small_e_k_cases (e (i+5)) (d (i+5)) hDKOne hEK
  rcases small_a_k_ports (a (i+5)) (e (i+5)) (carry a (i+6))
    (backCarry a (L+1) (i+5)) (backCarry a (L+1) (i+6))
    hEKCases hAKUpper hAcK.2.2.2.1 hAcK.2.2.2.2.1
    hAcK.2.2.2.2.2.2.2.1 hAMapK with ⟨hLANext,hBAK,hAEK⟩
  have hAK : a (i+5)=d (i+5)+5 :=
    small_a_k_relation (a (i+5)) (d (i+5)) (e (i+5)) hAEK hEK
  have hAKCases := small_a_k_cases (a (i+5)) (d (i+5)) hDKOne hAK
  have hAKSix : a (i+5)≤6 := by
    simpa only [hAK] using Nat.add_le_add_right hDKOne 5
  have hFPhases :
      (a (i+4)=5 ∧ (f (i+4)=1 ∨ f (i+4)=10) ∧
        ((f (i+5)+1=a (i+5) ∧ carry f (i+6)=0 ∧ backCarry f L (i+5)=0) ∨
         (f (i+5)=a (i+5)+8 ∧ carry f (i+6)=1 ∧ backCarry f L (i+5)=1)) ∧
        ((d (i+5)=0 ∧ a (i+5)=5 ∧ (f (i+5)=4 ∨ f (i+5)=13)) ∨
         (d (i+5)=1 ∧ a (i+5)=6 ∧ (f (i+5)=5 ∨ f (i+5)=14)))) ∨
      (a (i+4)=14 ∧ f (i+4)=9 ∧ carry f (i+5)=0 ∧
        backCarry f L (i+5)=1 ∧ carry f (i+6)=1 ∧
        f (i+5)=a (i+5)+10 ∧
        ((d (i+5)=0 ∧ a (i+5)=5 ∧ f (i+5)=15) ∨
         (d (i+5)=1 ∧ a (i+5)=6 ∧ f (i+5)=16))) := by
    rcases hFMapChoice with ⟨hAH,hFH,hMap⟩ | ⟨hAH,hFH,hLFK,hBFK,hMap⟩
    · have hPorts := small_f_k_normal (f (i+5)) (a (i+5)) (carry f (i+5))
        (carry f (i+6)) (backCarry f L (i+5)) (backCarry f L (i+6))
        hAKCases (by simpa only [ScalarColumn] using hFcK) hMap
      have hValues : f (i+5)+1=a (i+5) ∨ f (i+5)=a (i+5)+8 := by
        rcases hPorts with hLow | hHigh
        · exact Or.inl hLow.1
        · exact Or.inr hHigh.1
      exact Or.inl ⟨hAH,hFH,hPorts,
        small_normal_f_cases (d (i+5)) (a (i+5)) (f (i+5)) hDKOne hAK hValues⟩
    · have hReduced := small_f_special_cancel (a (i+5)) (f (i+5)) (carry f (i+6))
        (by simpa only [hBFK] using hMap)
      rcases small_f_k_special (f (i+5)) (a (i+5)) (carry f (i+6))
        (backCarry f L (i+6)) hAKCases
        (by simpa only [ScalarColumn,hLFK,hBFK] using hFcK) hReduced with
        ⟨hLowNext,hValue⟩
      exact Or.inr ⟨hAH,hFH,hLFK,hBFK,hLowNext,hValue,
        small_special_f_cases (d (i+5)) (a (i+5)) (f (i+5)) hDKOne hAK hValue⟩
  have hFKRelations :
      f (i+5)+1=a (i+5) ∨ f (i+5)=a (i+5)+8 ∨ f (i+5)=a (i+5)+10 := by
    rcases hFPhases with hNormal | hSpecial
    · rcases hNormal.2.2.1 with hLow | hHigh
      · exact Or.inl hLow.1
      · exact Or.inr (Or.inl hHigh.1)
    · exact Or.inr (Or.inr hSpecial.2.2.2.2.2.1)
  have hFKUpper : f (i+5)≤16 :=
    small_f_k_upper (f (i+5)) (a (i+5)) hAKSix hFKRelations
  have hAfterKNe : i+6≠L := by
    intro hEqual
    have hReflect := hf.2.2.2.1 (i+5) hKRoom
    rw [scalar_after_k_reflection L i hEqual] at hReflect
    exact small_sixteen_not_eighteen (f (i+5)) hFKUpper (hReflect.trans hFZero)
  have hAfterKRoom : i+6<L := scalar_after_k_strict L i hKRoom hAfterKNe
  have hSNotThree : s (i+5)%5≠3 :=
    _root_.Direct196Nongrowth.double_guard_excludes_three (s (i+5))
      (backCarry s (L+4) (i+6)) (backCarry v (L+4) (i+6)) hGuardK
  have hBranches : ((s (i+4)=0 ∧ v (i+4)=2 ∧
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
       (s (i+5)=7 ∧ v (i+5)=14 ∧ backCarry s (L+4) (i+6)=0)))) := by
    rcases hSHCases with hSHZero | hSHOne
    · have hQKUpper : q (i+5)≤9 :=
        small_reflected_zero_bound (q (i+5)) (backCarry q (L+3) (i+6))
          (by simpa only [hBQK,hSHZero] using hQcK.2.2.2.2.2.2.2.2)
      have hQMap := small_q_k_zero (q (i+5)) (s (i+5)) (carry q (i+6))
        (by simpa only [hSHZero] using hQMapK)
      have hQPairs := small_q_zero_pairs (q (i+5)) (s (i+5)) (carry q (i+6))
        hQKFive hQKUpper hQcK.2.2.1
        (by simpa only [hLQK] using hQcK.2.2.2.2.2.1)
        (by simpa only [hLQK] using hQcK.2.2.2.2.2.2.1) hQMap hSNotThree
      have hRows := small_chain_k_zero (d (i+5)) (u (i+5)) (r (i+5))
        (q (i+5)) (s (i+5)) hDWindow hUWindow hRShape hQPairs
      have hSCases := small_zero_s_cases (q (i+5)) (s (i+5)) hQPairs
      have hBSK : backCarry s (L+4) (i+5)=1 :=
        small_zero_branch_s_back (s (i+5)) (backCarry s (L+4) (i+5))
          (backCarry s (L+4) (i+6)) (backCarry v (L+4) (i+6))
          hSCases hScK.2.2.2.1 hScK.2.2.2.2.1 hVcK.2.2.2.2.1
          hScK.2.2.2.2.2.2.2.2 hGuardK
      have hVHTwo : v (i+4)=2 := by
        simpa only [hSHZero,hBSK] using hVHMap
      have hVBackAndProfiles :
          backCarry v (L+4) (i+5)=1 ∧
          ((s (i+5)=9 ∧ v (i+5)=9 ∧ carry s (i+6)=0 ∧ carry v (i+6)=0 ∧
             backCarry s (L+4) (i+6)=1 ∧ backCarry v (L+4) (i+6)=1) ∨
           (carry s (i+6)=1 ∧ carry v (i+6)=1 ∧
            ((s (i+5)=15 ∧ (v (i+5)=10 ∨ v (i+5)=11)) ∨
             (s (i+5)=16 ∧ (v (i+5)=12 ∨ v (i+5)=13)) ∨
             (s (i+5)=17 ∧ v (i+5)=14 ∧ backCarry s (L+4) (i+6)=0)))) := by
        rcases hSCases with hSNine | hSHigh
        · have hLSNext : carry s (i+6)=0 :=
            small_low_zero 9 (carry s (i+6)) (Nat.le_refl 9)
              (by simpa only [hSNine,hLSK] using hScK.2.2.2.2.2.1)
          rcases small_guard_nine_zero_inlets (backCarry s (L+4) (i+6))
            (backCarry v (L+4) (i+6)) hScK.2.2.2.2.1 hVcK.2.2.2.2.1
            (by simpa only [hSNine] using hGuardK) with ⟨hBSNext,hBVNext⟩
          have hVKNine : v (i+5)=9 :=
            small_nine_v (v (i+5))
              (by simpa only [hSNine,hLSNext,hBSK,hBSNext] using hSMapK)
          have hLVNext : carry v (i+6)=0 :=
            small_low_zero 9 (carry v (i+6)) (Nat.le_refl 9)
              (by simpa only [hVKNine,hLVK] using hVcK.2.2.2.2.2.1)
          have hVJoin := small_nine_back_join (backCarry v (L+4) (i+5))
            (backCarry v (L+4) (i+6)) hVcK.2.2.2.1 hVcK.2.2.2.2.1
            (by simpa only [hVKNine] using hVcK.2.2.2.2.2.2.2.1)
            (by simpa only [hVKNine] using hVcK.2.2.2.2.2.2.2.2)
          exact ⟨hVJoin.trans hBVNext,
            Or.inl ⟨hSNine,hVKNine,hLSNext,hLVNext,hBSNext,hBVNext⟩⟩
        · have hSLower := small_high_s_lower (s (i+5)) hSHigh
          have hLSNext : carry s (i+6)=1 :=
            small_large_low_one (s (i+5)) (carry s (i+5)) (carry s (i+6))
              hSLower hScK.2.2.1 hScK.2.2.2.2.2.2.1
          have hVProfile := small_high_s_profile (s (i+5)) (v (i+5))
            (backCarry s (L+4) (i+6)) (backCarry v (L+4) (i+6))
            hSHigh hScK.2.2.2.2.1 hVcK.2.2.2.2.1
            (by simpa only [hLSNext,hBSK] using hSMapK) hGuardK
          have hLVNext : carry v (i+6)=1 :=
            small_large_low_one (v (i+5)) (carry v (i+5)) (carry v (i+6))
              hVProfile.1.1 hVcK.2.2.1 hVcK.2.2.2.2.2.2.1
          have hBVK : backCarry v (L+4) (i+5)=1 :=
            small_large_back_one (v (i+5)) (backCarry v (L+4) (i+5))
              (backCarry v (L+4) (i+6)) hVProfile.1.1 hVcK.2.2.2.1
              hVcK.2.2.2.2.2.2.2.2
          exact ⟨hBVK,Or.inr ⟨hLSNext,hLVNext,hVProfile.2⟩⟩
      exact Or.inl ⟨hSHZero,hVHTwo,hBSK,hVBackAndProfiles.1,hRows,hVBackAndProfiles.2⟩
    · have hQKLower : 9≤q (i+5) :=
        small_reflected_one_lower (q (i+5)) (backCarry q (L+3) (i+6))
          hQcK.2.2.2.2.1
          (by simpa only [hBQK,hSHOne] using hQcK.2.2.2.2.2.2.2.1)
      have hLQNext : carry q (i+6)=1 :=
        small_q_high_carry (q (i+5)) (carry q (i+6)) hQKLower
          hQcK.2.2.1
          (by simpa only [hLQK] using hQcK.2.2.2.2.2.2.1)
      have hQMapReduced := small_q_k_one (q (i+5)) (s (i+5)) (carry q (i+6))
        (by simpa only [hSHOne] using hQMapK)
      have hQMap := small_q_s_one_relation (q (i+5)) (s (i+5)) (carry q (i+6))
        hLQNext hQMapReduced
      have hSKUpper : s (i+5)≤9 :=
        small_q_s_one_upper (q (i+5)) (s (i+5)) hQcK.1 hQMap
      have hSNotNine : s (i+5)≠9 := by
        intro hSNine
        have hLSNext : carry s (i+6)=0 :=
          small_low_zero 9 (carry s (i+6)) (Nat.le_refl 9)
            (by simpa only [hSNine,hLSK] using hScK.2.2.2.2.2.1)
        exact small_s_one_not_nine
          (backCarry s (L+4) (i+5)) (backCarry s (L+4) (i+6))
          (backCarry v (L+4) (i+5)) (backCarry v (L+4) (i+6)) (v (i+5))
          hScK.2.2.2.1 hScK.2.2.2.2.1 hVcK.2.2.2.1 hVcK.2.2.2.2.1
          (by simpa only [hSNine] using hScK.2.2.2.2.2.2.2.2)
          (by simpa only [hSNine,hLSNext,Nat.zero_add] using hSMapK)
          hVcK.2.2.2.2.2.2.2.2
          (by simpa only [hSHOne] using hGuardH)
          (by simpa only [hSNine] using hGuardK)
      have hQPairs := small_q_one_pairs (q (i+5)) (s (i+5)) hSKUpper hQMap hSNotThree hSNotNine
      have hRows := small_chain_k_one (d (i+5)) (u (i+5)) (r (i+5))
        (q (i+5)) (s (i+5)) hDWindow hUWindow hRShape hQPairs
      have hSKSeven := small_one_s_seven (s (i+5)) hSKUpper hSNotThree hSNotNine
      have hBSK : backCarry s (L+4) (i+5)=0 :=
        small_seven_back_zero (s (i+5)) (backCarry s (L+4) (i+5))
          (backCarry s (L+4) (i+6)) hSKSeven hScK.2.2.2.2.1
          hScK.2.2.2.2.2.2.2.1
      have hLSNext : carry s (i+6)=0 :=
        small_low_zero (s (i+5)) (carry s (i+6)) hSKUpper
          (by simpa only [hLSK] using hScK.2.2.2.2.2.1)
      have hVHThree : v (i+4)=3 := by
        simpa only [hSHOne,hBSK] using hVHMap
      have hVMap : v (i+5)=2*s (i+5)+backCarry s (L+4) (i+6) := by
        simpa only [hLSNext,hBSK,Nat.add_zero,Nat.mul_zero] using hSMapK
      have hSCases := small_one_s_cases (q (i+5)) (s (i+5)) hQPairs
      have hVProfiles := small_one_v_profiles (s (i+5)) (v (i+5))
        (backCarry s (L+4) (i+6)) (backCarry v (L+4) (i+6))
        hSCases hScK.2.2.2.2.1 hVcK.2.2.2.2.1 hVMap hGuardK
      exact Or.inr ⟨hSHOne,hVHThree,hBSK,hLSNext,hRows,hVMap,hVProfiles⟩
  exact ⟨hRetained,⟨hDT,hDH,hUH,hRH,hQExceptional,hEH⟩,
    ⟨hLSH,hLVH,hBSH,hBVH⟩,hKRoom,hAfterKRoom,
    ⟨hLDK,hLUK,hLRK,hLQK,hLSK,hLVK⟩,
    ⟨hBDK,hBUK,hBRK,hBQK,hBEK,hBAK⟩,
    hDKOne,hEK,hAK,⟨hLDNext,hLUNext,hLANext,hLENext⟩,
    ⟨hDMapK,hUMapK,hRMapK,hQMapK,hSMapK⟩,hFKUpper,hFPhases,hBranches⟩

#print axioms three_growing_zero_following_a9_v_nine_exceptional_next
end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext
