import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenRNotNine

/-! SOURCE_ONLY_UNCOMPILED. Retain the complete original63 parent. The same six
returned conditions plus S_K=6 determine the following column. M=L remains
allowed; the following guard is characterized, not assumed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenSixFollowing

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

private theorem q14_six_d_inlet (d u b : Nat)
    (_hd : d=0) (_hu : u=2) (_h : u=2*d+1+b) : b=1 := by
  omega

private theorem q14_six_u_inlet (u r b : Nat)
    (_hu : u=2) (_hr : r=4) (_h : r=2*u+b) : b=0 := by
  omega

private theorem q14_six_r_inlets (r q c b : Nat)
    (_hr : r=4) (_hq : q=9)
    (_h : (r=9 ∧ q=9 ∧ c=1 ∧ b=0) ∨
      (r≤8 ∧ c=0 ∧ q=2*r+1+b)) : c=0 ∧ b=0 := by
  omega

private theorem q14_six_q_inlets (q s c b n : Nat)
    (_hq : q=9) (_hs : s=6)
    (_h : (q≤8 ∧ s=q+7 ∧ c=0 ∧ b=0) ∨
      (q=9 ∧ s=6+b ∧ c=1 ∧ n=b) ∨
      (10≤q ∧ s+2=q ∧ c=1 ∧ b=1)) : c=1 ∧ b=0 ∧ n=0 := by
  omega

private theorem q14_six_s_inlets (s v c b n : Nat)
    (_hs : s=6)
    (_h : (s=6 ∧ v=13+n ∧ c=0 ∧ b=0) ∨
      (s=9 ∧ v=9 ∧ c=1 ∧ b=0 ∧ n=0) ∨
      (s=9 ∧ v=0 ∧ c=1 ∧ b=1 ∧ n=1) ∨
      (s=10 ∧ v=1+n ∧ c=1 ∧ b=1) ∨
      (s=11 ∧ v=3+n ∧ c=1 ∧ b=1) ∨
      (s=14 ∧ v=9+n ∧ c=1 ∧ b=1)) :
    v=13+n ∧ c=0 ∧ b=0 := by
  omega

private theorem q14_six_v_lower (v n : Nat) (_h : v=13+n) : 13≤v := by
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

private theorem q14_six_e_positive (e a l c b : Nat)
    (_hl : l≤1) (_hlo : 10*c≤a+l)
    (_h : e+10*c=a+2+b) : 1≤e := by
  omega

private theorem q14_six_e_nine (d c : Nat)
    (_hd : d≤18) (_hc : c≤1) (_h : d+10*c=19) : d=9 ∧ c=1 := by
  omega

private theorem q14_six_nine_d_ports (c n : Nat)
    (_hlo : 10*c≤9) (_hn : n≤1) (_hback : 10≤9+n) :
    c=0 ∧ n=1 := by
  omega

private theorem q14_six_nine_conflict (u : Nat)
    (_hu : u≤2) (_h : u+10=19) : False := by
  omega

private theorem q14_six_below_nine (e : Nat)
    (_he : e≤9) (_hn : e≠9) : e≤8 := by
  omega

private theorem q14_six_small_e_map (e d c : Nat)
    (_he : e≤8) (_hlo : 10*c≤e+1)
    (_h : d+10*c=e+10) : c=0 ∧ d=e+10 := by
  omega

private theorem q14_six_d_high (e d : Nat)
    (_he : 1≤e) (_h : d=e+10) : 10≤d := by
  omega

private theorem q14_six_high_low (x c : Nat)
    (_hx : 10≤x) (_hc : c≤1) (_hhi : x≤10*c+9) : c=1 := by
  omega

private theorem q14_six_d_u_values (e d u n : Nat)
    (_he : 1≤e) (_hu : u≤2) (_hd : d=e+10)
    (_h : u+20=2*d+n) : e=1 ∧ d=11 ∧ u=2 ∧ n=0 := by
  omega

private theorem q14_six_r_value (r n : Nat)
    (_hr : r≤4) (_h : r=4+n) : r=4 ∧ n=0 := by
  omega

private theorem q14_six_q_cases (q n : Nat)
    (_hn : n≤1) (_h : q=8+n) : q=8 ∨ q=9 := by
  omega

private theorem q14_six_q_s (q s c : Nat)
    (_hq : q=8 ∨ q=9)
    (_hlo : 10*c≤q+1) (_hhi : q+1≤10*c+9)
    (_h : s+10*c=q+10) :
    (q=8 ∧ s=18 ∧ c=0) ∨ (q=9 ∧ s=9 ∧ c=1) := by
  omega

private theorem q14_six_eighteen_ports (c b n : Nat)
    (h : ScalarColumn 18 0 c b n) : c=1 ∧ b=1 := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_six_tail_zero (b : Nat)
    (_h : 2+b≤2) : b=0 := by
  omega

private theorem q14_six_eighteen_conflict (v n : Nat)
    (_hv : v≤9) (_h : v+20=36+n) : False := by
  omega

private theorem q14_six_q_back (n : Nat) (_h : 9+n≤9) : n=0 := by
  omega

private theorem q14_six_r_back (n : Nat) (_h : 9=8+n) : n=1 := by
  omega

private theorem q14_six_a_ports (a l c b n : Nat)
    (h : ScalarColumn a l c b n) (_hm : 1+10*c=a+2+b) :
    a=9 ∧ l=1 ∧ c=1 ∧ b=0 ∧ n=0 := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_six_a_predecessor (a l b : Nat)
    (_h : (a=2 ∧ l=0 ∧ b=0) ∨ (a=11 ∧ l=1 ∧ b=1))
    (_hl : l=1) : a=11 := by
  omega

private theorem q14_six_s_v_phase (v b n : Nat)
    (_hb : b≤1) (_hn : n≤1)
    (_hlo : 10*b≤9+n) (_hhi : 9+n≤10*b+9)
    (_h : v+10*b=18+n) :
    (b=0 ∧ n=0 ∧ v=18) ∨ (b=1 ∧ n=1 ∧ v=9) := by
  omega

private theorem q14_six_v_eighteen (c b n : Nat)
    (h : ScalarColumn 18 1 c b n) : c=1 ∧ b=1 := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_six_v_nine (c b n : Nat)
    (h : ScalarColumn 9 1 c b n) (_ht : 2+b≤2) :
    c=1 ∧ b=0 ∧ n=0 := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_six_guard (n m : Nat) (_hn : n≤1) :
    _root_.Direct196Nongrowth.DoubleLowGuard 9 n (1+m) ↔ n=1 := by
  rw [_root_.Direct196Nongrowth.double_guard_nine]
  omega

private theorem q14_six_nine_phase_iff (v b n : Nat)
    (_h : (b=0 ∧ n=0 ∧ v=18) ∨ (b=1 ∧ n=1 ∧ v=9)) :
    n=1 ↔ v=9 := by
  omega

theorem three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_six_following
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
    (hSHOne : s (i+4)=1) (hSKZero : s (i+5)=0) :
    ((((((((((((((((i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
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
      backCarry q (L+3) (i+8)=1 ∧ backCarry s (L+4) (i+9)=1))))) ∧
    (d (i+7)=17 → r (i+7)=8 → _root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) →
      d (i+8)≠9 ∧
      (d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3 ∨ d (i+8)=4))) ∧
    (d (i+7)=17 → r (i+7)=8 → _root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) →
      r (i+8)≠9 ∧ (d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3) ∧
      (d (i+8)=1 → u (i+8)=4 ∧ r (i+8)=10 ∧ q (i+8)=0 ∧ s (i+8)=9))) ∧
    (d (i+7)=17 → r (i+7)=8 → _root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) →
      q (i+8)=17 → d (i+9)=9 ∧ u (i+9)=9 ∧ r (i+9)=9 ∧ q (i+9)=0 ∧ s (i+9)=8 ∧
      ¬ _root_.Direct196Nongrowth.DoubleLowGuard (s (i+9))
        (carry s (i+9)+backCarry s (L+4) (i+10))
        (carry v (i+9)+backCarry v (L+4) (i+10)))) ∧
    (d (i+7)=17 → r (i+7)=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) → q (i+8)=14 →
    i+9<L ∧
      d (i+9)=12 ∧ u (i+9)=4 ∧ r (i+9)=8 ∧ q (i+9)=18 ∧ s (i+9)=14 ∧
      v (i+9)=9+backCarry s (L+4) (i+10) ∧ e (i+9)=8 ∧
      ((a (i+9)=3 ∧ carry a (i+10)=0 ∧ backCarry a (L+1) (i+9)=0) ∨
       (a (i+9)=12 ∧ carry a (i+10)=1 ∧ backCarry a (L+1) (i+9)=1)) ∧
      (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+9))
        (carry s (i+9)+backCarry s (L+4) (i+10))
        (carry v (i+9)+backCarry v (L+4) (i+10))) ∧
      (carry d (i+9)=0 ∧ carry u (i+9)=0 ∧ carry r (i+9)=1 ∧
        carry q (i+9)=1 ∧ carry s (i+9)=1 ∧ carry v (i+9)=0) ∧
      (backCarry d (L+3) (i+9)=1 ∧ backCarry u (L+3) (i+9)=0 ∧
        backCarry r (L+3) (i+9)=0 ∧ backCarry q (L+3) (i+9)=1 ∧
        backCarry s (L+4) (i+9)=1 ∧ backCarry v (L+4) (i+9)=1) ∧
      (carry d (i+10)=1 ∧ backCarry d (L+3) (i+10)=0 ∧
        carry u (i+10)=0 ∧ backCarry u (L+3) (i+10)=0 ∧
        carry r (i+10)=0 ∧ backCarry r (L+3) (i+10)=1 ∧
        carry q (i+10)=1 ∧ carry s (i+10)=1 ∧
        carry e (i+10)=0 ∧ backCarry e (L+2) (i+9)=0))) ∧
    (d (i+7)=17 → r (i+7)=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) → q (i+8)=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    i+10<L ∧
      d (i+10)=9 ∧ u (i+10)=9 ∧ r (i+10)=18 ∧ q (i+10)=16 ∧ s (i+10)=16 ∧
      e (i+10)=10 ∧
      ((a (i+10)=7 ∧ carry a (i+11)=0 ∧ backCarry a (L+1) (i+10)=0) ∨
       (a (i+10)=16 ∧ carry a (i+11)=1 ∧ backCarry a (L+1) (i+10)=1)) ∧
      v (i+10)=13+backCarry s (L+4) (i+11) ∧
      2*backCarry s (L+4) (i+11)+backCarry v (L+4) (i+11)≤2 ∧
      v (i+9)=10 ∧ carry v (i+10)=1 ∧
      (backCarry q (L+3) (i+10)=1 ∧ backCarry s (L+4) (i+10)=1 ∧
        backCarry v (L+4) (i+10)=1 ∧ backCarry e (L+2) (i+10)=1) ∧
      (carry d (i+11)=1 ∧ backCarry d (L+3) (i+11)=0 ∧
        carry u (i+11)=0 ∧ backCarry u (L+3) (i+11)=0 ∧
        carry r (i+11)=1 ∧ backCarry r (L+3) (i+11)=0 ∧
        carry q (i+11)=1 ∧ carry s (i+11)=1 ∧ carry v (i+11)=1 ∧
        carry e (i+11)=1))) ∧
    (d (i+7)=17 →
    r (i+7)=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) →
    q (i+8)=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) →
    i+11<L ∧
      (((d (i+11)=0 ∧ u (i+11)=1 ∧ r (i+11)=3 ∧ q (i+11)=7 ∧ s (i+11)=14) ∨
    (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9 ∧ s (i+11)=6) ∨
    (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=5 ∧ q (i+11)=11 ∧ s (i+11)=9) ∨
    (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=5 ∧ q (i+11)=12 ∧ s (i+11)=10) ∨
    (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13 ∧ s (i+11)=11) ∨
    (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=7 ∧ q (i+11)=16 ∧ s (i+11)=14) ∨
    (d (i+11)=1 ∧ u (i+11)=4 ∧ r (i+11)=9 ∧ q (i+11)=9 ∧ s (i+11)=6)) ∧ (s (i+11)=6 ∨ s (i+11)=9 ∨ s (i+11)=10 ∨ s (i+11)=11 ∨ s (i+11)=14)) ∧
      (e (i+11)=9 ∧ carry e (i+12)=1 ∧ backCarry e (L+2) (i+11)=d (i+11) ∧ backCarry e (L+2) (i+12)=d (i+11)) ∧
      ((a (i+11)=2 ∧ carry a (i+12)=0 ∧ backCarry a (L+1) (i+11)=0) ∨ (a (i+11)=11 ∧ carry a (i+12)=1 ∧ backCarry a (L+1) (i+11)=1)) ∧
      (carry d (i+12)=0 ∧ carry u (i+12)=0) ∧
      (u (i+11)=2*d (i+11)+1+backCarry d (L+3) (i+12) ∧
        r (i+11)=2*u (i+11)+backCarry u (L+3) (i+12)) ∧
      (((r (i+11)=9 ∧ q (i+11)=9) ∨ (r (i+11)≤8 ∧ (q (i+11)=2*r (i+11)+1 ∨ q (i+11)=2*r (i+11)+2))) ∧
    ((r (i+11)=9 ∧ q (i+11)=9 ∧ carry r (i+12)=1 ∧ backCarry r (L+3) (i+12)=0) ∨
      (r (i+11)≤8 ∧ carry r (i+12)=0 ∧ q (i+11)=2*r (i+11)+1+backCarry r (L+3) (i+12)))) ∧
      (((q (i+11)≤8 ∧ s (i+11)=q (i+11)+7) ∨ (q (i+11)=9 ∧ (s (i+11)=6 ∨ s (i+11)=7)) ∨ (10≤q (i+11) ∧ s (i+11)+2=q (i+11))) ∧
    ((q (i+11)≤8 ∧ s (i+11)=q (i+11)+7 ∧ carry q (i+12)=0 ∧ backCarry q (L+3) (i+11)=0) ∨
      (q (i+11)=9 ∧ s (i+11)=6+backCarry q (L+3) (i+11) ∧ carry q (i+12)=1 ∧ backCarry q (L+3) (i+12)=backCarry q (L+3) (i+11)) ∨
      (10≤q (i+11) ∧ s (i+11)+2=q (i+11) ∧ carry q (i+12)=1 ∧ backCarry q (L+3) (i+11)=1))) ∧
      ((s (i+11)=6 ∧ v (i+11)=13+backCarry s (L+4) (i+12) ∧ carry s (i+12)=0 ∧ backCarry s (L+4) (i+11)=0) ∨
    (s (i+11)=9 ∧ v (i+11)=9 ∧ carry s (i+12)=1 ∧ backCarry s (L+4) (i+11)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
    (s (i+11)=9 ∧ v (i+11)=0 ∧ carry s (i+12)=1 ∧ backCarry s (L+4) (i+11)=1 ∧ backCarry s (L+4) (i+12)=1) ∨
    (s (i+11)=10 ∧ v (i+11)=1+backCarry s (L+4) (i+12) ∧ carry s (i+12)=1 ∧ backCarry s (L+4) (i+11)=1) ∨
    (s (i+11)=11 ∧ v (i+11)=3+backCarry s (L+4) (i+12) ∧ carry s (i+12)=1 ∧ backCarry s (L+4) (i+11)=1) ∨
    (s (i+11)=14 ∧ v (i+11)=9+backCarry s (L+4) (i+12) ∧ carry s (i+12)=1 ∧ backCarry s (L+4) (i+11)=1)) ∧
      ((v (i+11)≤4 → carry v (i+12)=0 ∧ backCarry v (L+4) (i+11)=0) ∧
    (v (i+11)=9 → carry v (i+12)=1 ∧ backCarry v (L+4) (i+11)=backCarry v (L+4) (i+12)) ∧
    (13≤v (i+11) → carry v (i+12)=1 ∧ backCarry v (L+4) (i+11)=1)) ∧
      (s (i+11)=14 → v (i+11)=9 ∧ backCarry s (L+4) (i+11)=1 ∧
        backCarry v (L+4) (i+11)=0 ∧ carry s (i+12)=1 ∧ carry v (i+12)=1 ∧
        backCarry s (L+4) (i+12)=0 ∧ backCarry v (L+4) (i+12)=0) ∧
      ((s (i+11)=6 ∨ s (i+11)=11) →
        2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2) ∧
      ((e (i+11)+10*carry a (i+12)=
      a (i+11)+7+backCarry a (L+1) (i+11)) ∧
        (d (i+11)+10*carry e (i+12)=
      e (i+11)+1+backCarry e (L+2) (i+11)) ∧
        (u (i+11)+10*carry d (i+12)=
      2*d (i+11)+1+backCarry d (L+3) (i+12)) ∧
        (r (i+11)+10*carry u (i+12)=
      2*u (i+11)+backCarry u (L+3) (i+12)) ∧
        (q (i+11)+10*carry r (i+12)=
      2*r (i+11)+1+backCarry r (L+3) (i+12)) ∧
        (s (i+11)+10*(carry q (i+12)+1)=
      q (i+11)+17+backCarry q (L+3) (i+11)) ∧
        (v (i+11)+10*(carry s (i+12)+backCarry s (L+4) (i+11))=
      2*s (i+11)+1+backCarry s (L+4) (i+12))))) ∧
    (d (i+7)=17 → r (i+7)=8 → (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) → q (i+8)=14 → (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) → (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) → s (i+11)≠14 ∧
      (((d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9 ∧ s (i+11)=6) ∨
        (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=5 ∧ q (i+11)=11 ∧ s (i+11)=9) ∨
        (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=5 ∧ q (i+11)=12 ∧ s (i+11)=10) ∨
        (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13 ∧ s (i+11)=11) ∨
        (d (i+11)=1 ∧ u (i+11)=4 ∧ r (i+11)=9 ∧ q (i+11)=9 ∧ s (i+11)=6)) ∧
        (s (i+11)=6 ∨ s (i+11)=9 ∨ s (i+11)=10 ∨ s (i+11)=11)))) ∧
    (d (i+7)=17 →
    r (i+7)=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) →
    q (i+8)=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) →
    r (i+11)≠9 ∧
      (((d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9 ∧ s (i+11)=6) ∨
        (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=5 ∧ q (i+11)=11 ∧ s (i+11)=9) ∨
        (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=5 ∧ q (i+11)=12 ∧ s (i+11)=10) ∨
        (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13 ∧ s (i+11)=11)) ∧
        (r (i+11)=4 ∨ r (i+11)=5 ∨ r (i+11)=6) ∧
        (s (i+11)=6 → d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9)))) ∧
    ((d (i+7)=17) →
    (r (i+7)=8) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) →
    (q (i+8)=14) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) →
    (s (i+11)=6) →
    i+12≤L ∧
    (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9 ∧
      s (i+11)=6 ∧ a (i+11)=11 ∧ e (i+11)=9) ∧
    (d (i+12)=11 ∧ u (i+12)=2 ∧ r (i+12)=4 ∧ q (i+12)=9 ∧
      s (i+12)=9 ∧ e (i+12)=1 ∧ a (i+12)=9) ∧
    (carry d (i+12)=0 ∧ carry u (i+12)=0 ∧ carry r (i+12)=0 ∧
      carry q (i+12)=1 ∧ carry s (i+12)=0 ∧ carry v (i+12)=1 ∧
      carry e (i+12)=1 ∧ carry a (i+12)=1) ∧
    (backCarry d (L+3) (i+12)=1 ∧ backCarry u (L+3) (i+12)=0 ∧
      backCarry r (L+3) (i+12)=0 ∧ backCarry q (L+3) (i+12)=0 ∧
      backCarry e (L+2) (i+12)=0 ∧ backCarry a (L+1) (i+12)=0) ∧
    (carry d (i+13)=1 ∧ carry u (i+13)=0 ∧ carry r (i+13)=0 ∧
      carry q (i+13)=1 ∧ carry s (i+13)=0 ∧ carry v (i+13)=1 ∧
      carry e (i+13)=0 ∧ carry a (i+13)=1) ∧
    (backCarry d (L+3) (i+13)=0 ∧ backCarry u (L+3) (i+13)=0 ∧
      backCarry r (L+3) (i+13)=1 ∧ backCarry q (L+3) (i+13)=0 ∧
      backCarry a (L+1) (i+13)=0) ∧
    (backCarry e (L+2) (i+13)≤1 ∧ backCarry v (L+4) (i+13)≤1) ∧
    2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2 ∧
    v (i+11)=13+backCarry s (L+4) (i+12) ∧
    ((backCarry s (L+4) (i+12)=0 ∧ backCarry s (L+4) (i+13)=0 ∧
        v (i+12)=18 ∧ backCarry v (L+4) (i+12)=1 ∧ v (i+11)=13) ∨
      (backCarry s (L+4) (i+12)=1 ∧ backCarry s (L+4) (i+13)=1 ∧
        v (i+12)=9 ∧ backCarry v (L+4) (i+12)=0 ∧
        backCarry v (L+4) (i+13)=0 ∧ v (i+11)=14)) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13))) ↔ backCarry s (L+4) (i+13)=1) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13))) ↔ v (i+12)=9) ∧
    (e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12) ∧
      d (i+12)+10*carry e (i+13)=e (i+12)+10 ∧
      u (i+12)+10*(carry d (i+13)+1)=2*d (i+12)+backCarry d (L+3) (i+13) ∧
      r (i+12)+10*carry u (i+13)=2*u (i+12)+backCarry u (L+3) (i+13) ∧
      q (i+12)+10*carry r (i+13)=2*r (i+12)+backCarry r (L+3) (i+13) ∧
      s (i+12)+10*carry q (i+13)=q (i+12)+10 ∧
      v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))=
        2*s (i+12)+backCarry s (L+4) (i+13))) := by
  have hWhole := P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenRNotNine.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_r_not_nine
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional hNextGuard hSHOne hSKZero
  refine ⟨hWhole, ?_⟩
  intro hDT hRT hGuardT hQX hGuardZ hGuardK hKSix
  have hProfile := hWhole.1.1.2 hDT hRT hGuardT hQX hGuardZ hGuardK
  have hChosen := (hWhole.2 hDT hRT hGuardT hQX hGuardZ hGuardK).2.2.2 hKSix
  rcases hChosen with ⟨hDK,hUK,hRK,hQK⟩
  rcases hProfile with
    ⟨hKRoom,_hRows,hE9,hAK,hNextLow,hDUR,hRQK,hQSK,
      hSVK,hVPorts,_hFourteen,hGuardTail,_hMaps⟩
  rcases q14_no_fourteen_indices L i hKRoom with
    ⟨hMLe,hMPos,hM1,hM2,hM3,hM4,hMPred⟩
  have hBEK : backCarry e (L+2) (i+11)=0 := hE9.2.2.1.trans hDK
  have hBEM : backCarry e (L+2) (i+12)=0 := hE9.2.2.2.trans hDK
  have hBDM := q14_six_d_inlet (d (i+11)) (u (i+11))
    (backCarry d (L+3) (i+12)) hDK hUK hDUR.1
  have hBUM := q14_six_u_inlet (u (i+11)) (r (i+11))
    (backCarry u (L+3) (i+12)) hUK hRK hDUR.2
  have hRIn := q14_six_r_inlets (r (i+11)) (q (i+11))
    (carry r (i+12)) (backCarry r (L+3) (i+12)) hRK hQK hRQK.2
  have hQIn := q14_six_q_inlets (q (i+11)) (s (i+11))
    (carry q (i+12)) (backCarry q (L+3) (i+11))
    (backCarry q (L+3) (i+12)) hQK hKSix hQSK.2
  have hSIn := q14_six_s_inlets (s (i+11)) (v (i+11))
    (carry s (i+12)) (backCarry s (L+4) (i+11))
    (backCarry s (L+4) (i+12)) hKSix hSVK
  have hVKLower := q14_six_v_lower (v (i+11))
    (backCarry s (L+4) (i+12)) hSIn.1
  have hVIn := hVPorts.2.2 hVKLower
  have hTail := hGuardTail (Or.inl hKSix)
  have hAc := column_constraints a (L+1) (i+12) ha hM1
  have hEc := column_constraints e (L+2) (i+12) he hM2
  have hDc := column_constraints d (L+3) (i+12) hd hM3
  have hUc := column_constraints u (L+3) (i+12) hu hM3
  have hRc := column_constraints r (L+3) (i+12) hr hM3
  have hQc := column_constraints q (L+3) (i+12) hq hM3
  have hSc := column_constraints s (L+4) (i+12) hs hM4
  have hVc := column_constraints v (L+4) (i+12) hv hM4
  have hAMap : e (i+12)+10*carry a (i+13)=
      a (i+12)+2+backCarry a (L+1) (i+12) := by
    rcases hAK with hLow | hHigh
    · have h := growing_balance a (L+1) (i+12) ha hMPos hM1 hAG
      rw [hAE (i+12) hM1] at h
      simpa only [hMPred,hLow.1,hLow.2.1,hLow.2.2,
        Nat.add_zero,Nat.zero_add,Nat.add_assoc] using h
    · apply q14_no_fourteen_a_cancel (e (i+12)) (a (i+12))
        (carry a (i+13)) (backCarry a (L+1) (i+12))
      have h := growing_balance a (L+1) (i+12) ha hMPos hM1 hAG
      rw [hAE (i+12) hM1] at h
      simpa only [hMPred,hHigh.1,hHigh.2.1,hHigh.2.2,Nat.add_assoc] using h
  have hEMap : d (i+12)+10*carry e (i+13)=e (i+12)+10 := by
    have h := growing_balance e (L+2) (i+12) he hMPos hM2 hEG
    rw [hED (i+12) hM2] at h
    simpa only [hMPred,hE9.1,hE9.2.1,hBEK,hBEM,
      Nat.add_zero,Nat.zero_add,Nat.add_assoc] using h
  have hDMap : u (i+12)+10*(carry d (i+13)+1)=
      2*d (i+12)+backCarry d (L+3) (i+13) := by
    have h := nongrowing_balance d (L+3) (i+12) hd hM3 hDNG
    rw [hDU (i+12) hM3] at h
    simpa only [hNextLow.1,hBDM,Nat.add_zero] using h
  have hUMap : r (i+12)+10*carry u (i+13)=
      2*u (i+12)+backCarry u (L+3) (i+13) := by
    have h := nongrowing_balance u (L+3) (i+12) hu hM3 hUNG
    rw [hUR (i+12) hM3] at h
    simpa only [hNextLow.2,hBUM,Nat.add_zero] using h
  have hRMap : q (i+12)+10*carry r (i+13)=
      2*r (i+12)+backCarry r (L+3) (i+13) := by
    have h := nongrowing_balance r (L+3) (i+12) hr hM3 hRNG
    rw [hRQ (i+12) hM3] at h
    simpa only [hRIn.1,hRIn.2,Nat.add_zero] using h
  have hQMap : s (i+12)+10*carry q (i+13)=q (i+12)+10 := by
    have h := growing_balance q (L+3) (i+12) hq hMPos hM3 hQG
    rw [hQS (i+12) hM3] at h
    simpa only [hMPred,hQK,hQIn.1,hQIn.2.1,hQIn.2.2,
      Nat.add_zero,Nat.zero_add,Nat.add_assoc] using h
  have hSMap : v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))=
      2*s (i+12)+backCarry s (L+4) (i+13) := by
    have h := nongrowing_balance s (L+4) (i+12) hs hM4 hSNG
    rw [hSV (i+12) hM4] at h
    simpa only [hSIn.2.1,Nat.add_zero] using h
  have hQUpper := q14_six_back_zero_upper (q (i+12))
    (backCarry q (L+3) (i+13))
    (by simpa only [hQIn.2.2,Nat.mul_zero,Nat.zero_add] using hQc.2.2.2.2.2.2.2.2)
  have hRUpper := q14_six_back_zero_upper (r (i+12))
    (backCarry r (L+3) (i+13))
    (by simpa only [hRIn.2,Nat.mul_zero,Nat.zero_add] using hRc.2.2.2.2.2.2.2.2)
  have hRNextLow := q14_six_small_low (r (i+12)) (carry r (i+13)) hRUpper
    (by simpa only [hRIn.1,Nat.add_zero] using hRc.2.2.2.2.2.1)
  have hRSmall := q14_six_r_upper (r (i+12)) (q (i+12))
    (backCarry r (L+3) (i+13)) hQUpper
    (by simpa only [hRNextLow,Nat.mul_zero,Nat.add_zero] using hRMap)
  have hUUpper := q14_six_back_zero_upper (u (i+12))
    (backCarry u (L+3) (i+13))
    (by simpa only [hBUM,Nat.mul_zero,Nat.zero_add] using hUc.2.2.2.2.2.2.2.2)
  have hUNextLow := q14_six_small_low (u (i+12)) (carry u (i+13)) hUUpper
    (by simpa only [hNextLow.2,Nat.add_zero] using hUc.2.2.2.2.2.1)
  have hUSmall := q14_six_u_upper (u (i+12)) (r (i+12))
    (backCarry u (L+3) (i+13)) hRSmall
    (by simpa only [hUNextLow,Nat.mul_zero,Nat.add_zero] using hUMap)
  have hEUpper := q14_six_back_zero_upper (e (i+12))
    (backCarry e (L+2) (i+13))
    (by simpa only [hBEM,Nat.mul_zero,Nat.zero_add] using hEc.2.2.2.2.2.2.2.2)
  have hEPositive := q14_six_e_positive (e (i+12)) (a (i+12))
    (carry a (i+12)) (carry a (i+13)) (backCarry a (L+1) (i+12))
    hAc.2.1 hAc.2.2.2.2.2.1 hAMap
  have hENotNine : e (i+12)≠9 := by
    intro hENine
    have hDNine := q14_six_e_nine (d (i+12)) (carry e (i+13))
      hDc.1 hEc.2.2.1
      (by simpa only [hENine] using hEMap)
    have hDPorts := q14_six_nine_d_ports (carry d (i+13))
      (backCarry d (L+3) (i+13))
      (by simpa only [hDNine.1,hNextLow.1,Nat.add_zero] using hDc.2.2.2.2.2.1)
      hDc.2.2.2.2.1
      (by simpa only [hBDM,hDNine.1,Nat.mul_one] using hDc.2.2.2.2.2.2.2.1)
    exact q14_six_nine_conflict (u (i+12)) hUSmall
      (by simpa only [hDNine.1,hDPorts.1,hDPorts.2,
        Nat.zero_add,Nat.mul_one] using hDMap)
  have hESmall := q14_six_below_nine (e (i+12)) hEUpper hENotNine
  have hEDSmall := q14_six_small_e_map (e (i+12)) (d (i+12))
    (carry e (i+13)) hESmall
    (by simpa only [hE9.2.1] using hEc.2.2.2.2.2.1) hEMap
  have hDHigh := q14_six_d_high (e (i+12)) (d (i+12)) hEPositive hEDSmall.2
  have hDNextLow := q14_six_high_low (d (i+12)) (carry d (i+13))
    hDHigh hDc.2.2.1
    (by simpa only [hNextLow.1,Nat.add_zero] using hDc.2.2.2.2.2.2.1)
  have hEDU := q14_six_d_u_values (e (i+12)) (d (i+12))
    (u (i+12)) (backCarry d (L+3) (i+13))
    hEPositive hUSmall hEDSmall.2
    (by simpa only [hDNextLow] using hDMap)
  have hRValue := q14_six_r_value (r (i+12))
    (backCarry u (L+3) (i+13)) hRSmall
    (by simpa only [hUNextLow,hEDU.2.2.1,Nat.mul_zero,Nat.add_zero] using hUMap)
  have hQCases := q14_six_q_cases (q (i+12))
    (backCarry r (L+3) (i+13)) hRc.2.2.2.2.1
    (by simpa only [hRNextLow,hRValue.1,Nat.mul_zero,Nat.add_zero] using hRMap)
  have hQSCases := q14_six_q_s (q (i+12)) (s (i+12)) (carry q (i+13)) hQCases
    (by simpa only [hQIn.1] using hQc.2.2.2.2.2.1)
    (by simpa only [hQIn.1] using hQc.2.2.2.2.2.2.1) hQMap
  have hQSNine : q (i+12)=9 ∧ s (i+12)=9 ∧ carry q (i+13)=1 := by
    rcases hQSCases with hEight | hNine
    · have hSPorts := q14_six_eighteen_ports (carry s (i+13))
        (backCarry s (L+4) (i+12)) (backCarry s (L+4) (i+13))
        (by simpa only [ScalarColumn,hEight.2.1,hSIn.2.1] using hSc)
      have hBVZero := q14_six_tail_zero (backCarry v (L+4) (i+12))
        (by simpa only [hSPorts.2,Nat.mul_one] using hTail)
      have hVUpper := q14_six_back_zero_upper (v (i+12))
        (backCarry v (L+4) (i+13))
        (by simpa only [hBVZero,Nat.mul_zero,Nat.zero_add] using hVc.2.2.2.2.2.2.2.2)
      exact False.elim (q14_six_eighteen_conflict (v (i+12))
        (backCarry s (L+4) (i+13)) hVUpper
        (by simpa only [hSPorts.1,hSPorts.2,hEight.2.1] using hSMap))
    · exact hNine
  have hQNextBack := q14_six_q_back (backCarry q (L+3) (i+13))
    (by simpa only [hQSNine.1,hQIn.2.2,Nat.mul_zero,Nat.zero_add] using hQc.2.2.2.2.2.2.2.2)
  have hRNextBack := q14_six_r_back (backCarry r (L+3) (i+13))
    (by simpa only [hQSNine.1,hRNextLow,hRValue.1,Nat.mul_zero,Nat.add_zero] using hRMap)
  have hAPorts := q14_six_a_ports (a (i+12)) (carry a (i+12))
    (carry a (i+13)) (backCarry a (L+1) (i+12))
    (backCarry a (L+1) (i+13))
    (by simpa only [ScalarColumn] using hAc)
    (by simpa only [hEDU.1] using hAMap)
  have hAEleven := q14_six_a_predecessor (a (i+11)) (carry a (i+12))
    (backCarry a (L+1) (i+11)) hAK hAPorts.2.1
  have hSNextLow := q14_six_small_low 9 (carry s (i+13)) (Nat.le_refl 9)
    (by simpa only [hQSNine.2.1,hSIn.2.1,Nat.add_zero] using hSc.2.2.2.2.2.1)
  have hSVPhase := q14_six_s_v_phase (v (i+12))
    (backCarry s (L+4) (i+12)) (backCarry s (L+4) (i+13))
    hSc.2.2.2.1 hSc.2.2.2.2.1
    (by simpa only [hQSNine.2.1] using hSc.2.2.2.2.2.2.2.1)
    (by simpa only [hQSNine.2.1] using hSc.2.2.2.2.2.2.2.2)
    (by simpa only [hSNextLow,hQSNine.2.1,Nat.zero_add] using hSMap)
  have hVFinal : carry v (i+13)=1 ∧
      ((backCarry s (L+4) (i+12)=0 ∧ backCarry s (L+4) (i+13)=0 ∧
        v (i+12)=18 ∧ backCarry v (L+4) (i+12)=1 ∧ v (i+11)=13) ∨
      (backCarry s (L+4) (i+12)=1 ∧ backCarry s (L+4) (i+13)=1 ∧
        v (i+12)=9 ∧ backCarry v (L+4) (i+12)=0 ∧
        backCarry v (L+4) (i+13)=0 ∧ v (i+11)=14)) := by
    rcases hSVPhase with hZero | hOne
    · have hVP := q14_six_v_eighteen (carry v (i+13))
        (backCarry v (L+4) (i+12)) (backCarry v (L+4) (i+13))
        (by simpa only [ScalarColumn,hZero.2.2,hVIn.1] using hVc)
      refine ⟨hVP.1, Or.inl ?_⟩
      exact ⟨hZero.1,hZero.2.1,hZero.2.2,hVP.2,
        by simpa only [hZero.1,Nat.add_zero] using hSIn.1⟩
    · have hVP := q14_six_v_nine (carry v (i+13))
        (backCarry v (L+4) (i+12)) (backCarry v (L+4) (i+13))
        (by simpa only [ScalarColumn,hOne.2.2,hVIn.1] using hVc)
        (by simpa only [hOne.1,Nat.mul_one] using hTail)
      refine ⟨hVP.1, Or.inr ?_⟩
      exact ⟨hOne.1,hOne.2.1,hOne.2.2,hVP.2.1,hVP.2.2,
        by simpa only [hOne.1] using hSIn.1⟩
  have hGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13)) ↔
      backCarry s (L+4) (i+13)=1 := by
    simpa only [hQSNine.2.1,hSIn.2.1,hVIn.1,Nat.zero_add] using
      q14_six_guard (backCarry s (L+4) (i+13))
        (backCarry v (L+4) (i+13)) hSc.2.2.2.2.1
  have hGuardNine := hGuard.trans (q14_six_nine_phase_iff (v (i+12))
    (backCarry s (L+4) (i+12)) (backCarry s (L+4) (i+13)) hSVPhase)
  exact ⟨hMLe,
    ⟨hDK,hUK,hRK,hQK,hKSix,hAEleven,hE9.1⟩,
    ⟨hEDU.2.1,hEDU.2.2.1,hRValue.1,hQSNine.1,hQSNine.2.1,hEDU.1,hAPorts.1⟩,
    ⟨hNextLow.1,hNextLow.2,hRIn.1,hQIn.1,hSIn.2.1,hVIn.1,hE9.2.1,hAPorts.2.1⟩,
    ⟨hBDM,hBUM,hRIn.2,hQIn.2.2,hBEM,hAPorts.2.2.2.1⟩,
    ⟨hDNextLow,hUNextLow,hRNextLow,hQSNine.2.2,hSNextLow,hVFinal.1,hEDSmall.1,hAPorts.2.2.1⟩,
    ⟨hEDU.2.2.2,hRValue.2,hRNextBack,hQNextBack,hAPorts.2.2.2.2⟩,
    ⟨hEc.2.2.2.2.1,hVc.2.2.2.2.1⟩,hTail,hSIn.1,hVFinal.2,hGuard,hGuardNine,
    ⟨hAMap,hEMap,hDMap,hUMap,hRMap,hQMap,hSMap⟩⟩

#print axioms three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_six_following

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenSixFollowing
