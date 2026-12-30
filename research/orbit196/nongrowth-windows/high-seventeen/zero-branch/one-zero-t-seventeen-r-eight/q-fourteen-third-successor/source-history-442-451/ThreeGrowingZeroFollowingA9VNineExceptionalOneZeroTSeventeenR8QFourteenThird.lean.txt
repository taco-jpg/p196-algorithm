import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenSecond
import P196.Direct196Nongrowth.GrowingLeadingColumns

/-!
SOURCE_ONLY_UNCOMPILED. Preserve the entire original63 Q-fourteen second successor.
Both later guards remain returned implications. At K=i+11 retain seven correlated
D/U/R/Q/S rows, E9, A2/11, strict K<L and every free next reflected carry.
The earlier unique-row shortcut was withdrawn before any Lean source creation.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenThird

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

private theorem admissible_last (a : Nat → Nat) (L : Nat)
    (ha : Admissible (L+1) a) : a L=a 0 := by
  have h := ha.2.2.2.1 L (Nat.lt_succ_self L)
  simpa only [Nat.add_sub_cancel,Nat.sub_self] using h

private theorem small_strict_room (x y : Nat) (_h : x≤y) (_hne : x≠y) :
    x<y := by
  omega

private theorem q14_second_u_upper (u b : Nat)
    (_h : u+b≤9) : u≤9 := by
  omega

private theorem q14_third_indices (L i : Nat) (_h : i+10<L) :
    i+10<L+4 ∧ i+11≤L ∧ 0<i+11 ∧ i+11<L+1 ∧
    i+11<L+2 ∧ i+11<L+3 ∧ i+11<L+4 ∧ i+11-1=i+10 := by
  omega

private theorem q14_third_u_small (u r c b : Nat)
    (h : ScalarColumn u 0 c 0 b) (_hr : r≤9)
    (_hm : r+10*c=2*u+b) :
    c=0 ∧ u≤4 ∧ r=2*u+b := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_third_d_small (d u c b : Nat)
    (h : ScalarColumn d 1 c 0 b) (_hu : u≤4)
    (_hm : u+10*c=2*d+1+b) :
    c=0 ∧ (d=0 ∨ d=1) ∧ u=2*d+1+b := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_third_a_cancel (e a c b : Nat)
    (_h : e+10*(c+1)=a+17+b) :
    e+10*c=a+7+b := by
  omega

private theorem q14_third_e_lower (e a l c b : Nat)
    (_hl : l≤1) (_hc : 10*c≤a+l)
    (_hm : e+10*c=a+7+b) : 6≤e := by
  omega

private theorem q14_third_e_nine (d e c b n : Nat)
    (_hd : d=0 ∨ d=1) (_he : 6≤e)
    (h : ScalarColumn e 1 c b n)
    (_hm : d+10*c=e+1+b) :
    e=9 ∧ c=1 ∧ b=d ∧ n=d := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_third_a_rows (a l c b n : Nat)
    (h : ScalarColumn a l c b n)
    (_hm : 9+10*c=a+7+b) :
    (a=2 ∧ c=0 ∧ b=0) ∨ (a=11 ∧ c=1 ∧ b=1) := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_third_a_not_nine (a : Nat)
    (_h : a=2 ∨ a=11) (_hn : a=9) : False := by
  omega

private theorem q14_third_dur (d u r b n : Nat)
    (_hd : d=0 ∨ d=1) (_hb : b≤1) (_hn : n≤1)
    (_hu : u=2*d+1+b) (_hr : r=2*u+n) :
    2≤r ∧ ((d=0 ∧ u=1 ∧ r=2) ∨
    (d=0 ∧ u=1 ∧ r=3) ∨
    (d=0 ∧ u=2 ∧ r=4) ∨
    (d=0 ∧ u=2 ∧ r=5) ∨
    (d=1 ∧ u=3 ∧ r=6) ∨
    (d=1 ∧ u=3 ∧ r=7) ∨
    (d=1 ∧ u=4 ∧ r=8) ∨
    (d=1 ∧ u=4 ∧ r=9)) := by
  omega

private theorem q14_third_r_q (r q c b : Nat)
    (h : ScalarColumn r 1 c 0 b)
    (_hm : q+10*c=2*r+1+b) :
    ((r=9 ∧ q=9) ∨ (r≤8 ∧ (q=2*r+1 ∨ q=2*r+2))) ∧
    ((r=9 ∧ q=9 ∧ c=1 ∧ b=0) ∨
      (r≤8 ∧ c=0 ∧ q=2*r+1+b)) := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_third_q_s (q s c b n : Nat)
    (h : ScalarColumn q 1 c b n)
    (_hm : s+10*(c+1)=q+17+b) :
    ((q≤8 ∧ s=q+7) ∨ (q=9 ∧ (s=6 ∨ s=7)) ∨ (10≤q ∧ s+2=q)) ∧
    ((q≤8 ∧ s=q+7 ∧ c=0 ∧ b=0) ∨
      (q=9 ∧ s=6+b ∧ c=1 ∧ n=b) ∨
      (10≤q ∧ s+2=q ∧ c=1 ∧ b=1)) := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_third_v_bound (v b t n : Nat)
    (_hb : b=1) (_hp : 2*b+t≤2)
    (_hv : v+n≤10*t+9) : v≤9 := by
  omega

private theorem q14_third_s_upper (s v c b n : Nat)
    (h : ScalarColumn s 1 c b n)
    (_hm : v+10*(c+b)=2*s+1+n)
    (hupper : b=1 → v≤9) : s≤14 := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  by_cases hb1 : b=1
  · have hv := hupper hb1
    omega
  · omega

private theorem q14_third_guard_residues (s b t : Nat)
    (h : _root_.Direct196Nongrowth.DoubleLowGuard s (1+b) t) :
    s%5≠2 ∧ s%5≠3 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at h
  omega

private theorem q14_third_rows (d u r q s : Nat)
    (_hDUR : (d=0 ∧ u=1 ∧ r=2) ∨
    (d=0 ∧ u=1 ∧ r=3) ∨
    (d=0 ∧ u=2 ∧ r=4) ∨
    (d=0 ∧ u=2 ∧ r=5) ∨
    (d=1 ∧ u=3 ∧ r=6) ∨
    (d=1 ∧ u=3 ∧ r=7) ∨
    (d=1 ∧ u=4 ∧ r=8) ∨
    (d=1 ∧ u=4 ∧ r=9))
    (_hRQ : (r=9 ∧ q=9) ∨ (r≤8 ∧ (q=2*r+1 ∨ q=2*r+2)))
    (_hQS : (q≤8 ∧ s=q+7) ∨ (q=9 ∧ (s=6 ∨ s=7)) ∨ (10≤q ∧ s+2=q))
    (_hS : s≤14) (_hResidue : s%5≠2 ∧ s%5≠3) :
    ((d=0 ∧ u=1 ∧ r=3 ∧ q=7 ∧ s=14) ∨
    (d=0 ∧ u=2 ∧ r=4 ∧ q=9 ∧ s=6) ∨
    (d=0 ∧ u=2 ∧ r=5 ∧ q=11 ∧ s=9) ∨
    (d=0 ∧ u=2 ∧ r=5 ∧ q=12 ∧ s=10) ∨
    (d=1 ∧ u=3 ∧ r=6 ∧ q=13 ∧ s=11) ∨
    (d=1 ∧ u=3 ∧ r=7 ∧ q=16 ∧ s=14) ∨
    (d=1 ∧ u=4 ∧ r=9 ∧ q=9 ∧ s=6)) ∧ (s=6 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=14) := by
  omega

private theorem q14_third_s_v (s v c b n : Nat)
    (_hs : s=6 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=14)
    (h : ScalarColumn s 1 c b n)
    (_hm : v+10*(c+b)=2*s+1+n) :
    (s=6 ∧ v=13+n ∧ c=0 ∧ b=0) ∨
    (s=9 ∧ v=9 ∧ c=1 ∧ b=0 ∧ n=0) ∨
    (s=9 ∧ v=0 ∧ c=1 ∧ b=1 ∧ n=1) ∨
    (s=10 ∧ v=1+n ∧ c=1 ∧ b=1) ∨
    (s=11 ∧ v=3+n ∧ c=1 ∧ b=1) ∨
    (s=14 ∧ v=9+n ∧ c=1 ∧ b=1) := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_third_v_ports (v c b n : Nat)
    (h : ScalarColumn v 1 c b n) :
    (v≤4 → c=0 ∧ b=0) ∧
    (v=9 → c=1 ∧ b=n) ∧
    (13≤v → c=1 ∧ b=1) := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  constructor
  · intro hv
    omega
  constructor
  · intro hv
    omega
  · intro hv
    omega

private theorem q14_third_s_fourteen (v c b n : Nat)
    (h : ScalarColumn 14 1 c b n) (_hv : v≤9)
    (_hm : v+10*(c+b)=29+n) :
    v=9 ∧ c=1 ∧ b=1 ∧ n=0 := by
  rcases h with ⟨hx,hl,hc,hb,hn,hlo,hhi,hrlo,hrhi⟩
  omega

private theorem q14_third_parent_v_zero (b t : Nat)
    (_hb : b=1) (_hp : 2*b+t≤2) : t=0 := by
  omega

private theorem q14_third_guard_bound (s b n : Nat)
    (_hs : s=6 ∨ s=11)
    (h : _root_.Direct196Nongrowth.DoubleLowGuard s (1+b) (1+n)) :
    2*b+n≤2 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at h
  omega

private theorem q14_third_e_cancel (d e c b : Nat)
    (_h : d+10*(c+1)=e+11+b) :
    d+10*c=e+1+b := by
  omega

private theorem q14_third_back_fourteen (b n : Nat)
    (_hb : b≤1) (_h : 14+n≤10*b+9) : b=1 := by
  omega

theorem three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_third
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
    (((((((((((((i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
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
      2*s (i+11)+1+backCarry s (L+4) (i+12)))) := by
  have hWhole := P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenSecond.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_second
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional
      hNextGuard hSHOne hSKZero
  refine ⟨hWhole, ?_⟩
  intro hDT hRT hGuardT hQX hGuardZ hGuardK
  have hProfile := hWhole.2 hDT hRT hGuardT hQX hGuardZ
  rcases hProfile with
    ⟨hZRoom,_hDZ,_hUZ,_hRZ,hQZ,_hSZ,hEZ,hAZ,_hVZ,hParentBound,
      _hVY,_hLVZ,hBackZ,hNextPorts⟩
  rcases hBackZ with ⟨hBQZ,_hBSZ,_hBVZ,hBEZ⟩
  rcases hNextPorts with ⟨hLDK,hBDK,hLUK,hBUK,hLRK,hBRK,hLQK,hLSK,hLVK,hLEK⟩
  rcases q14_third_indices L i hZRoom with
    ⟨_hZ4,hKLe,hKPos,hK1,hK2,hK3,hK4,hKPred⟩
  have hAc := column_constraints a (L+1) (i+11) ha hK1
  have hEc := column_constraints e (L+2) (i+11) he hK2
  have hDc := column_constraints d (L+3) (i+11) hd hK3
  have hUc := column_constraints u (L+3) (i+11) hu hK3
  have hRc := column_constraints r (L+3) (i+11) hr hK3
  have hQc := column_constraints q (L+3) (i+11) hq hK3
  have hSc := column_constraints s (L+4) (i+11) hs hK4
  have hVc := column_constraints v (L+4) (i+11) hv hK4
  have hRUpper : r (i+11)≤9 :=
    q14_second_u_upper (r (i+11)) (backCarry r (L+3) (i+12))
      (by simpa only [hBRK,Nat.mul_zero,Nat.zero_add,Nat.add_assoc] using
        hRc.2.2.2.2.2.2.2.2)
  have hDMap : u (i+11)+10*carry d (i+12)=
      2*d (i+11)+1+backCarry d (L+3) (i+12) := by
    have h := nongrowing_balance d (L+3) (i+11) hd hK3 hDNG
    rw [hDU (i+11) hK3] at h
    simpa only [hLDK,hBDK,Nat.add_zero,Nat.add_assoc] using h
  have hUMap : r (i+11)+10*carry u (i+12)=
      2*u (i+11)+backCarry u (L+3) (i+12) := by
    have h := nongrowing_balance u (L+3) (i+11) hu hK3 hUNG
    rw [hUR (i+11) hK3] at h
    simpa only [hLUK,hBUK,Nat.add_zero,Nat.add_assoc] using h
  have hUSmall := q14_third_u_small (u (i+11)) (r (i+11)) (carry u (i+12))
    (backCarry u (L+3) (i+12))
    (by simpa only [ScalarColumn,hLUK,hBUK,Nat.add_assoc] using hUc) hRUpper hUMap
  have hDSmall := q14_third_d_small (d (i+11)) (u (i+11)) (carry d (i+12))
    (backCarry d (L+3) (i+12))
    (by simpa only [ScalarColumn,hLDK,hBDK,Nat.add_assoc] using hDc)
    hUSmall.2.1 hDMap
  have hAMap : e (i+11)+10*carry a (i+12)=
      a (i+11)+7+backCarry a (L+1) (i+11) := by
    rcases hAZ with hLow | hHigh
    · have h := growing_balance a (L+1) (i+11) ha hKPos hK1 hAG
      rw [hAE (i+11) hK1] at h
      simpa only [hKPred,hLow.1,hLow.2.1,hLow.2.2,Nat.add_zero,Nat.add_assoc] using h
    · apply q14_third_a_cancel (e (i+11)) (a (i+11))
        (carry a (i+12)) (backCarry a (L+1) (i+11))
      have h := growing_balance a (L+1) (i+11) ha hKPos hK1 hAG
      rw [hAE (i+11) hK1] at h
      simpa only [hKPred,hHigh.1,hHigh.2.1,hHigh.2.2,Nat.add_assoc] using h
  have hELower : 6≤e (i+11) :=
    q14_third_e_lower (e (i+11)) (a (i+11)) (carry a (i+11))
      (carry a (i+12)) (backCarry a (L+1) (i+11))
      hAc.2.1 hAc.2.2.2.2.2.1 hAMap
  have hEMap : d (i+11)+10*carry e (i+12)=
      e (i+11)+1+backCarry e (L+2) (i+11) := by
    apply q14_third_e_cancel (d (i+11)) (e (i+11))
      (carry e (i+12)) (backCarry e (L+2) (i+11))
    have h := growing_balance e (L+2) (i+11) he hKPos hK2 hEG
    rw [hED (i+11) hK2] at h
    simpa only [hKPred,hEZ,hLEK,hBEZ,Nat.add_assoc] using h
  have hE9 := q14_third_e_nine (d (i+11)) (e (i+11)) (carry e (i+12))
    (backCarry e (L+2) (i+11)) (backCarry e (L+2) (i+12))
    hDSmall.2.1 hELower
    (by simpa only [ScalarColumn,hLEK,Nat.add_assoc] using hEc) hEMap
  have hAK := q14_third_a_rows (a (i+11)) (carry a (i+11)) (carry a (i+12))
    (backCarry a (L+1) (i+11)) (backCarry a (L+1) (i+12))
    (by simpa only [ScalarColumn,Nat.add_assoc] using hAc)
    (by simpa only [hE9.1] using hAMap)
  have hDUR := q14_third_dur (d (i+11)) (u (i+11)) (r (i+11))
    (backCarry d (L+3) (i+12)) (backCarry u (L+3) (i+12))
    hDSmall.2.1 hDc.2.2.2.2.1 hUc.2.2.2.2.1 hDSmall.2.2 hUSmall.2.2
  have hRMap : q (i+11)+10*carry r (i+12)=
      2*r (i+11)+1+backCarry r (L+3) (i+12) := by
    have h := nongrowing_balance r (L+3) (i+11) hr hK3 hRNG
    rw [hRQ (i+11) hK3] at h
    simpa only [hLRK,hBRK,Nat.add_zero,Nat.add_assoc] using h
  have hRQK := q14_third_r_q (r (i+11)) (q (i+11)) (carry r (i+12))
    (backCarry r (L+3) (i+12))
    (by simpa only [ScalarColumn,hLRK,hBRK,Nat.add_assoc] using hRc) hRMap
  have hQMap : s (i+11)+10*(carry q (i+12)+1)=
      q (i+11)+17+backCarry q (L+3) (i+11) := by
    have h := growing_balance q (L+3) (i+11) hq hKPos hK3 hQG
    rw [hQS (i+11) hK3] at h
    simpa only [hKPred,hQZ,hLQK,hBQZ,Nat.add_assoc] using h
  have hQSK := q14_third_q_s (q (i+11)) (s (i+11)) (carry q (i+12))
    (backCarry q (L+3) (i+11)) (backCarry q (L+3) (i+12))
    (by simpa only [ScalarColumn,hLQK,Nat.add_assoc] using hQc) hQMap
  have hSMap : v (i+11)+10*(carry s (i+12)+backCarry s (L+4) (i+11))=
      2*s (i+11)+1+backCarry s (L+4) (i+12) := by
    have h := nongrowing_balance s (L+4) (i+11) hs hK4 hSNG
    rw [hSV (i+11) hK4] at h
    simpa only [hLSK,Nat.add_assoc] using h
  have hVUpperIf (hBS : backCarry s (L+4) (i+11)=1) : v (i+11)≤9 :=
    q14_third_v_bound (v (i+11)) (backCarry s (L+4) (i+11))
      (backCarry v (L+4) (i+11)) (backCarry v (L+4) (i+12))
      hBS hParentBound hVc.2.2.2.2.2.2.2.2
  have hSUpper : s (i+11)≤14 :=
    q14_third_s_upper (s (i+11)) (v (i+11)) (carry s (i+12))
      (backCarry s (L+4) (i+11)) (backCarry s (L+4) (i+12))
      (by simpa only [ScalarColumn,hLSK,Nat.add_assoc] using hSc) hSMap hVUpperIf
  have hResidue :=
    q14_third_guard_residues (s (i+11)) (backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))
      (by simpa only [hLSK] using hGuardK)
  have hRows := q14_third_rows (d (i+11)) (u (i+11)) (r (i+11))
    (q (i+11)) (s (i+11)) hDUR.2 hRQK.1 hQSK.1 hSUpper hResidue
  have hSVK := q14_third_s_v (s (i+11)) (v (i+11)) (carry s (i+12))
    (backCarry s (L+4) (i+11)) (backCarry s (L+4) (i+12))
    hRows.2 (by simpa only [ScalarColumn,hLSK,Nat.add_assoc] using hSc) hSMap
  have hVPorts := q14_third_v_ports (v (i+11)) (carry v (i+12))
    (backCarry v (L+4) (i+11)) (backCarry v (L+4) (i+12))
    (by simpa only [ScalarColumn,hLVK,Nat.add_assoc] using hVc)
  have hFourteen (hS14 : s (i+11)=14) :
      v (i+11)=9 ∧ backCarry s (L+4) (i+11)=1 ∧ backCarry v (L+4) (i+11)=0 ∧
      carry s (i+12)=1 ∧ carry v (i+12)=1 ∧
      backCarry s (L+4) (i+12)=0 ∧ backCarry v (L+4) (i+12)=0 := by
    have hBS : backCarry s (L+4) (i+11)=1 :=
      q14_third_back_fourteen (backCarry s (L+4) (i+11)) (backCarry s (L+4) (i+12))
        hSc.2.2.2.1
        (by simpa only [hS14] using hSc.2.2.2.2.2.2.2.2)
    have h14 := q14_third_s_fourteen (v (i+11)) (carry s (i+12))
      (backCarry s (L+4) (i+11)) (backCarry s (L+4) (i+12))
      (by simpa only [ScalarColumn,hS14,hLSK,Nat.add_assoc] using hSc)
      (hVUpperIf hBS) (by simpa only [hS14] using hSMap)
    have hBV0 : backCarry v (L+4) (i+11)=0 :=
      q14_third_parent_v_zero (backCarry s (L+4) (i+11))
        (backCarry v (L+4) (i+11)) hBS hParentBound
    have hVB := hVPorts.2.1 h14.1
    have hNextV0 : backCarry v (L+4) (i+12)=0 := hVB.2.symm.trans hBV0
    exact ⟨h14.1,hBS,hBV0,h14.2.1,hVB.1,h14.2.2.2,hNextV0⟩
  have hGuardTail (hS : s (i+11)=6 ∨ s (i+11)=11) :
      2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2 :=
    q14_third_guard_bound (s (i+11)) (backCarry s (L+4) (i+12))
      (backCarry v (L+4) (i+12)) hS
      (by simpa only [hLSK,hLVK] using hGuardK)
  have hAValues : a (i+11)=2 ∨ a (i+11)=11 := by
    rcases hAK with hLow | hHigh
    · exact Or.inl hLow.1
    · exact Or.inr hHigh.1
  have hLeading :=
    P196.Direct196Nongrowth.GrowingLeadingColumns.three_growing_leading_columns
      f a e L hf ha he hFG hAG hEG hFA hAE
  have hKNe : i+11≠L := by
    intro hLast
    have hAK9 : a (i+11)=9 :=
      (congrArg a hLast).trans ((admissible_last a L ha).trans hLeading.2.1)
    exact q14_third_a_not_nine (a (i+11)) hAValues hAK9
  have hKStrict : i+11<L := small_strict_room (i+11) L hKLe hKNe
  exact ⟨hKStrict,hRows,hE9,hAK,⟨hDSmall.1,hUSmall.1⟩,
    ⟨hDSmall.2.2,hUSmall.2.2⟩,hRQK,hQSK,hSVK,hVPorts,hFourteen,hGuardTail,
    ⟨hAMap,hEMap,hDMap,hUMap,hRMap,hQMap,hSMap⟩⟩

#print axioms three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_third

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenThird
