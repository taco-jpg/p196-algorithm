import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QSixteenNext

/-!
SOURCE_ONLY_UNCOMPILED. Preserve the complete original63 Q_X16 result.
The distinct Z=i+10 classification requires only its returned guardY at i+9.
Both E_Y phases and all inherited F phases remain; Z<=L+1 is derived.
The D_Z15 reduction explicitly uses guardY to bound S_Z<=14.
No guardZ, strict Z<L, A-column at Z, finite search, or native call is assumed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QSixteenFollowing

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

private theorem q16z_indices (L i : Nat) (_hY : i+9≤L) :
    i+10≤L+1 ∧ 0<i+10 ∧ i+10<L+2 ∧ i+10<L+3 ∧
    i+10<L+4 ∧ (i+10)-1=i+9 := by
  omega

private theorem q16z_e_high_normal (d e c b : Nat)
    (_h : d+10*(c+1)=e+15+b) : d+10*c=e+5+b := by
  omega

private theorem q16z_e_cap (d e c b l : Nat)
    (_hb : b≤1) (_hUpper : e+l≤10*c+9)
    (_hMap : d+10*c=e+5+b) : d≤15 := by
  omega

private theorem q16z_reflected_one (x c n : Nat)
    (_h : ScalarColumn x 0 c 1 n) : 9≤x := by
  rcases _h with ⟨_hx,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

private theorem q16z_d_cases (d u c b : Nat)
    (_hD : ScalarColumn d 0 c 1 b) (_hU : 9≤u) (_hCap : d≤15)
    (_hMap : u+10*(c+1)=2*d+b) :
    (d=9 ∧ u=9 ∧ c=0 ∧ b=1) ∨
    (d=14 ∧ u=9 ∧ c=1 ∧ b=1) ∨
    (d=15 ∧ (u=10 ∨ u=11) ∧ c=1) := by
  rcases _hD with ⟨_hd,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

private theorem q16z_u_nine (r c b : Nat)
    (_hU : ScalarColumn 9 0 c 1 b)
    (_hMap : r+10*(c+1)=18+b) : r=9 ∧ c=0 ∧ b=1 := by
  rcases _hU with ⟨_hx,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

private theorem q16z_r_nine (q c b : Nat)
    (_hR : ScalarColumn 9 1 c 0 b)
    (_hMap : q+10*c=19+b) : q=9 ∧ c=1 ∧ b=0 := by
  rcases _hR with ⟨_hx,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

private theorem q16z_q_nine (s c b : Nat)
    (_hQ : ScalarColumn 9 1 c 0 b)
    (_hMap : s+10*c=19) : s=9 ∧ c=1 ∧ b=0 := by
  rcases _hQ with ⟨_hx,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

private theorem q16z_s_nine (c b n : Nat)
    (_hS : ScalarColumn 9 0 c b n) : c=0 ∧ n=b := by
  rcases _hS with ⟨_hx,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

private theorem q16z_nine_v_values (v b n : Nat)
    (_hb : b≤1) (_hN : n=b) (_hMap : v+10*b=18+n) :
    (b=0 ∧ n=0 ∧ v=18) ∨ (b=1 ∧ n=1 ∧ v=9) := by
  omega

private theorem q16z_v_eighteen (c b n : Nat)
    (_hV : ScalarColumn 18 1 c b n) : c=1 ∧ b=1 := by
  rcases _hV with ⟨_hx,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

private theorem q16z_guard_zero (b : Nat) (_h : 2*1+b≤2) : b=0 := by
  omega

private theorem q16z_v_nine (c n : Nat)
    (_hV : ScalarColumn 9 1 c 0 n) : c=1 ∧ n=0 := by
  rcases _hV with ⟨_hx,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

private theorem q16z_fifteen_r (u r c b : Nat)
    (_hU : ScalarColumn u 0 c 1 b) (_hValue : u=10 ∨ u=11)
    (_hMap : r+10*(c+1)=2*u+b) : c=1 ∧ r≤3 := by
  rcases _hU with ⟨_hx,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

private theorem q16z_r_small (r q c b : Nat)
    (_hR : ScalarColumn r 1 c 0 b) (_hBound : r≤3)
    (_hMap : q+10*c=2*r+1+b) :
    c=0 ∧ 1≤q ∧ q≤8 ∧ q=2*r+1+b := by
  rcases _hR with ⟨_hx,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

private theorem q16z_q_small (q c n : Nat)
    (_hQ : ScalarColumn q 1 c 0 n) (_hq : q≤8) : c=0 := by
  rcases _hQ with ⟨_hx,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

private theorem q16z_s_value (s q : Nat) (_h : s=q+10) : 10≤s := by
  omega

private theorem q16z_s_large (s c b n : Nat)
    (_hS : ScalarColumn s 0 c b n) (_hs : 10≤s) : c=1 ∧ b=1 := by
  rcases _hS with ⟨_hx,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

private theorem q16z_v_upper (v c n : Nat)
    (_hV : ScalarColumn v 1 c 0 n) : v≤9 := by
  rcases _hV with ⟨_hx,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

private theorem q16z_s_cap (s v n : Nat)
    (_hv : v≤9) (_hMap : v+20=2*s+n) : s≤14 := by
  omega

private theorem q16z_q_cap (q s : Nat)
    (_hValue : s=q+10) (_hs : s≤14) : q≤4 := by
  omega

private theorem q16z_r_cap (q r n : Nat)
    (_hq : q≤4) (_hMap : q=2*r+1+n) : r≤1 := by
  omega

private theorem q16z_u_ten (u r b : Nat)
    (_hu : u=10 ∨ u=11) (_hr : r≤1)
    (_hMap : r+20=2*u+b) : u=10 ∧ r=b := by
  omega

private theorem q16z_d_next_zero (b : Nat) (_hMap : 30=30+b) : b=0 := by
  omega

private theorem q16z_zero_or_one (r : Nat) (_hr : r≤1) : r=0 ∨ r=1 := by
  omega

private theorem q16z_v_q (v q n : Nat)
    (_hMap : v+20=2*(q+10)+n) : v=2*q+n := by
  omega

private theorem q16z_e_fifteen (e l c b n : Nat)
    (_hE : ScalarColumn e l c b n) (_hMap : 15+10*c=e+5+b) :
    e=9 ∧ l=0 ∧ c=0 ∧ b=1 ∧ n=1 := by
  rcases _hE with ⟨_hx,_hl,_hc,_hb,_hn,_ll,_lu,_bl,_bu⟩
  omega

theorem three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_sixteen_following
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
    ((((((((((((i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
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
        (carry v (i+9)+backCarry v (L+4) (i+10)))) ∧    (d (i+7)=17 →
    r (i+7)=8 →
    _root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) →
    q (i+8)=16 →
    i+9≤L ∧
    (d (i+9)=9 ∧ u (i+9)=9 ∧ r (i+9)=9 ∧ q (i+9)=9) ∧
    (s (i+9)=6+backCarry q (L+3) (i+9) ∧
      v (i+9)=13+2*backCarry q (L+3) (i+9)+backCarry s (L+4) (i+10) ∧
      v (i+8)=12) ∧
    (carry d (i+9)=0 ∧ carry u (i+9)=0 ∧ carry r (i+9)=1 ∧
      carry q (i+9)=1 ∧ carry s (i+9)=1 ∧ carry v (i+9)=1) ∧
    (backCarry d (L+3) (i+9)=1 ∧ backCarry u (L+3) (i+9)=1 ∧
      backCarry r (L+3) (i+9)=0 ∧ backCarry s (L+4) (i+9)=0 ∧
      backCarry v (L+4) (i+9)=1) ∧
    (carry d (i+10)=0 ∧ carry u (i+10)=0 ∧ carry r (i+10)=1 ∧
      carry q (i+10)=1 ∧ carry s (i+10)=0 ∧ carry v (i+10)=1) ∧
    (backCarry d (L+3) (i+10)=1 ∧ backCarry u (L+3) (i+10)=1 ∧
      backCarry r (L+3) (i+10)=0 ∧
      backCarry q (L+3) (i+10)=backCarry q (L+3) (i+9)) ∧
    (backCarry q (L+3) (i+9)≤1 ∧ backCarry s (L+4) (i+10)≤1 ∧
      backCarry v (L+4) (i+10)≤1) ∧
    (carry e (i+9)=1 ∧
      ((e (i+9)=5 ∧ carry e (i+10)=0 ∧ backCarry e (L+2) (i+9)=0) ∨
       (e (i+9)=14 ∧ carry e (i+10)=1 ∧ backCarry e (L+2) (i+9)=1))) ∧
    (d (i+9)+10*(carry e (i+10)+1)=e (i+9)+14+backCarry e (L+2) (i+9) ∧
      u (i+9)+10*(carry d (i+10)+1)=2*d (i+9)+backCarry d (L+3) (i+10) ∧
      r (i+9)+10*(carry u (i+10)+1)=2*u (i+9)+backCarry u (L+3) (i+10) ∧
      q (i+9)+10*carry r (i+10)=2*r (i+9)+1+backCarry r (L+3) (i+10) ∧
      s (i+9)+10*(carry q (i+10)+1)=26+backCarry q (L+3) (i+9) ∧
      v (i+9)=2*s (i+9)+1+backCarry s (L+4) (i+10)) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+9))
      (carry s (i+9)+backCarry s (L+4) (i+10))
      (carry v (i+9)+backCarry v (L+4) (i+10)) ↔
      backCarry q (L+3) (i+9)=0 ∧
        2*backCarry s (L+4) (i+10)+backCarry v (L+4) (i+10)≤2))) ∧
  (d (i+7)=17 → r (i+7)=8 →
    _root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) →
    q (i+8)=16 →
    _root_.Direct196Nongrowth.DoubleLowGuard (s (i+9))
      (carry s (i+9)+backCarry s (L+4) (i+10))
      (carry v (i+9)+backCarry v (L+4) (i+10)) →
    i+10≤L+1 ∧
    (backCarry q (L+3) (i+9)=0 ∧ backCarry q (L+3) (i+10)=0) ∧
    (s (i+9)=6 ∧ v (i+9)=13+backCarry s (L+4) (i+10)) ∧
    (carry d (i+10)=0 ∧ carry u (i+10)=0 ∧ carry r (i+10)=1 ∧
      carry q (i+10)=1 ∧ carry s (i+10)=0 ∧ carry v (i+10)=1) ∧
    (backCarry d (L+3) (i+10)=1 ∧ backCarry u (L+3) (i+10)=1 ∧
      backCarry r (L+3) (i+10)=0 ∧ backCarry q (L+3) (i+10)=0) ∧
    (2*backCarry s (L+4) (i+10)+backCarry v (L+4) (i+10)≤2 ∧
      backCarry s (L+4) (i+10)≤1 ∧ backCarry v (L+4) (i+10)≤1 ∧
      backCarry q (L+3) (i+11)≤1 ∧ backCarry s (L+4) (i+11)≤1 ∧
      backCarry v (L+4) (i+11)≤1) ∧
    (d (i+10)+10*carry e (i+11)=e (i+10)+5+backCarry e (L+2) (i+10) ∧
      u (i+10)+10*(carry d (i+11)+1)=2*d (i+10)+backCarry d (L+3) (i+11) ∧
      r (i+10)+10*(carry u (i+11)+1)=2*u (i+10)+backCarry u (L+3) (i+11) ∧
      q (i+10)+10*carry r (i+11)=2*r (i+10)+1+backCarry r (L+3) (i+11) ∧
      s (i+10)+10*carry q (i+11)=q (i+10)+10 ∧
      v (i+10)+10*(carry s (i+11)+backCarry s (L+4) (i+10))=
        2*s (i+10)+backCarry s (L+4) (i+11)) ∧
    ((((d (i+10)=9 ∧ carry d (i+11)=0) ∨
       (d (i+10)=14 ∧ carry d (i+11)=1)) ∧
      backCarry d (L+3) (i+11)=1 ∧
      u (i+10)=9 ∧ r (i+10)=9 ∧ q (i+10)=9 ∧ s (i+10)=9 ∧
      carry u (i+11)=0 ∧ backCarry u (L+3) (i+11)=1 ∧
      carry r (i+11)=1 ∧ backCarry r (L+3) (i+11)=0 ∧
      carry q (i+11)=1 ∧ backCarry q (L+3) (i+11)=0 ∧
      carry s (i+11)=0 ∧ carry v (i+11)=1 ∧
      ((backCarry s (L+4) (i+10)=0 ∧ backCarry v (L+4) (i+10)=1 ∧
        v (i+10)=18 ∧ backCarry s (L+4) (i+11)=0) ∨
       (backCarry s (L+4) (i+10)=1 ∧ backCarry v (L+4) (i+10)=0 ∧
        v (i+10)=9 ∧ backCarry s (L+4) (i+11)=1 ∧
        backCarry v (L+4) (i+11)=0))) ∨
     (d (i+10)=15 ∧ u (i+10)=10 ∧ (r (i+10)=0 ∨ r (i+10)=1) ∧
      (1≤q (i+10) ∧ q (i+10)≤4) ∧
      s (i+10)=q (i+10)+10 ∧
      v (i+10)=2*q (i+10)+backCarry s (L+4) (i+11) ∧
      q (i+10)=2*r (i+10)+1+backCarry r (L+3) (i+11) ∧
      carry d (i+11)=1 ∧ backCarry d (L+3) (i+11)=0 ∧
      carry u (i+11)=1 ∧ backCarry u (L+3) (i+11)=r (i+10) ∧
      carry r (i+11)=0 ∧ carry q (i+11)=0 ∧ carry s (i+11)=1 ∧
      backCarry s (L+4) (i+10)=1 ∧ backCarry v (L+4) (i+10)=0 ∧
      e (i+9)=5 ∧ e (i+10)=9 ∧ carry e (i+10)=0 ∧ carry e (i+11)=0 ∧
      backCarry e (L+2) (i+10)=1 ∧ backCarry e (L+2) (i+11)=1 ∧
      v (i+10)≤9))) := by
  have hWhole := P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QSixteenNext.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_sixteen_next
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional
      hNextGuard hSHOne hSKZero
  refine ⟨hWhole, ?_⟩
  intro hDT hRT hGuardT hQX hGuardY
  have hInput := hWhole.2 hDT hRT hGuardT hQX
  rcases hInput with
    ⟨hYRoom,hValues,hSV,_hYLow,_hYBack,hZLow,hZBack,_hBits,hEPhases,_hMaps,hGuardIff⟩
  have hGuardPorts := hGuardIff.mp hGuardY
  have hBQZ : backCarry q (L+3) (i+10)=0 :=
    hZBack.2.2.2.trans hGuardPorts.1
  have hSY : s (i+9)=6 := by
    simpa only [hGuardPorts.1,Nat.add_zero] using hSV.1
  have hVY : v (i+9)=13+backCarry s (L+4) (i+10) := by
    simpa only [hGuardPorts.1,Nat.mul_zero,Nat.add_zero] using hSV.2.1
  rcases q16z_indices L i hYRoom with
    ⟨hZRoom,hZPos,hZ2,hZ3,hZ4,hZPred⟩
  have hDc := column_constraints d (L+3) (i+10) hd hZ3
  have hUc := column_constraints u (L+3) (i+10) hu hZ3
  have hRc := column_constraints r (L+3) (i+10) hr hZ3
  have hQc := column_constraints q (L+3) (i+10) hq hZ3
  have hSc := column_constraints s (L+4) (i+10) hs hZ4
  have hVc := column_constraints v (L+4) (i+10) hv hZ4
  have hEc := column_constraints e (L+2) (i+10) he hZ2
  have hDScalar : ScalarColumn (d (i+10)) 0 (carry d (i+11)) 1
      (backCarry d (L+3) (i+11)) := by
    simpa only [ScalarColumn,hZLow.1,hZBack.1,Nat.add_assoc] using hDc
  have hUScalar : ScalarColumn (u (i+10)) 0 (carry u (i+11)) 1
      (backCarry u (L+3) (i+11)) := by
    simpa only [ScalarColumn,hZLow.2.1,hZBack.2.1,Nat.add_assoc] using hUc
  have hRScalar : ScalarColumn (r (i+10)) 1 (carry r (i+11)) 0
      (backCarry r (L+3) (i+11)) := by
    simpa only [ScalarColumn,hZLow.2.2.1,hZBack.2.2.1,Nat.add_assoc] using hRc
  have hQScalar : ScalarColumn (q (i+10)) 1 (carry q (i+11)) 0
      (backCarry q (L+3) (i+11)) := by
    simpa only [ScalarColumn,hZLow.2.2.2.1,hBQZ,Nat.add_assoc] using hQc
  have hSScalar : ScalarColumn (s (i+10)) 0 (carry s (i+11))
      (backCarry s (L+4) (i+10)) (backCarry s (L+4) (i+11)) := by
    simpa only [ScalarColumn,hZLow.2.2.2.2.1,Nat.add_assoc] using hSc
  have hVScalar : ScalarColumn (v (i+10)) 1 (carry v (i+11))
      (backCarry v (L+4) (i+10)) (backCarry v (L+4) (i+11)) := by
    simpa only [ScalarColumn,hZLow.2.2.2.2.2,Nat.add_assoc] using hVc
  have hEMap : d (i+10)+10*carry e (i+11)=
      e (i+10)+5+backCarry e (L+2) (i+10) := by
    have h := growing_balance e (L+2) (i+10) he hZPos hZ2 hEG
    rw [hED (i+10) hZ2] at h
    rcases hEPhases.2 with hFive | hFourteen
    · simpa only [hZPred,hFive.1,hFive.2.1,hFive.2.2,
        Nat.add_zero,Nat.zero_add,Nat.add_assoc] using h
    · apply q16z_e_high_normal (d (i+10)) (e (i+10))
        (carry e (i+11)) (backCarry e (L+2) (i+10))
      simpa only [hZPred,hFourteen.1,hFourteen.2.1,hFourteen.2.2,
        Nat.add_assoc] using h
  have hDMap : u (i+10)+10*(carry d (i+11)+1)=
      2*d (i+10)+backCarry d (L+3) (i+11) := by
    have h := nongrowing_balance d (L+3) (i+10) hd hZ3 hDNG
    rw [hDU (i+10) hZ3] at h
    simpa only [hZLow.1,hZBack.1,Nat.add_zero,Nat.add_assoc] using h
  have hUMap : r (i+10)+10*(carry u (i+11)+1)=
      2*u (i+10)+backCarry u (L+3) (i+11) := by
    have h := nongrowing_balance u (L+3) (i+10) hu hZ3 hUNG
    rw [hUR (i+10) hZ3] at h
    simpa only [hZLow.2.1,hZBack.2.1,Nat.add_zero,Nat.add_assoc] using h
  have hRMap : q (i+10)+10*carry r (i+11)=
      2*r (i+10)+1+backCarry r (L+3) (i+11) := by
    have h := nongrowing_balance r (L+3) (i+10) hr hZ3 hRNG
    rw [hRQ (i+10) hZ3] at h
    simpa only [hZLow.2.2.1,hZBack.2.2.1,Nat.add_zero,Nat.add_assoc] using h
  have hQMap : s (i+10)+10*carry q (i+11)=q (i+10)+10 := by
    have h := growing_balance q (L+3) (i+10) hq hZPos hZ3 hQG
    rw [hQS (i+10) hZ3] at h
    simpa only [hZPred,hValues.2.2.2,hGuardPorts.1,hBQZ,hZLow.2.2.2.1,
      Nat.add_zero,Nat.zero_add,Nat.add_assoc] using h
  have hVMap : v (i+10)+10*(carry s (i+11)+backCarry s (L+4) (i+10))=
      2*s (i+10)+backCarry s (L+4) (i+11) := by
    have h := nongrowing_balance s (L+4) (i+10) hs hZ4 hSNG
    rw [hSV (i+10) hZ4] at h
    simpa only [hZLow.2.2.2.2.1,Nat.add_zero,Nat.add_assoc] using h
  have hCap := q16z_e_cap (d (i+10)) (e (i+10)) (carry e (i+11))
    (backCarry e (L+2) (i+10)) (carry e (i+10)) hEc.2.2.2.1
    (by simpa only [Nat.add_assoc] using hEc.2.2.2.2.2.2.1) hEMap
  have hULower := q16z_reflected_one (u (i+10)) (carry u (i+11))
    (backCarry u (L+3) (i+11)) hUScalar
  have hDCases := q16z_d_cases (d (i+10)) (u (i+10)) (carry d (i+11))
    (backCarry d (L+3) (i+11)) hDScalar hULower hCap hDMap
  have hNine : u (i+10)=9 →
      u (i+10)=9 ∧ r (i+10)=9 ∧ q (i+10)=9 ∧ s (i+10)=9 ∧
      carry u (i+11)=0 ∧ backCarry u (L+3) (i+11)=1 ∧
      carry r (i+11)=1 ∧ backCarry r (L+3) (i+11)=0 ∧
      carry q (i+11)=1 ∧ backCarry q (L+3) (i+11)=0 ∧
      carry s (i+11)=0 ∧ carry v (i+11)=1 ∧
      ((backCarry s (L+4) (i+10)=0 ∧ backCarry v (L+4) (i+10)=1 ∧
        v (i+10)=18 ∧ backCarry s (L+4) (i+11)=0) ∨
       (backCarry s (L+4) (i+10)=1 ∧ backCarry v (L+4) (i+10)=0 ∧
        v (i+10)=9 ∧ backCarry s (L+4) (i+11)=1 ∧
        backCarry v (L+4) (i+11)=0)) := by
    intro hU9
    have hUP := q16z_u_nine (r (i+10)) (carry u (i+11))
      (backCarry u (L+3) (i+11))
      (by simpa only [ScalarColumn,hU9] using hUScalar)
      (by simpa only [hU9] using hUMap)
    have hRP := q16z_r_nine (q (i+10)) (carry r (i+11))
      (backCarry r (L+3) (i+11))
      (by simpa only [ScalarColumn,hUP.1] using hRScalar)
      (by simpa only [hUP.1] using hRMap)
    have hQP := q16z_q_nine (s (i+10)) (carry q (i+11))
      (backCarry q (L+3) (i+11))
      (by simpa only [ScalarColumn,hRP.1] using hQScalar)
      (by simpa only [hRP.1] using hQMap)
    have hSP := q16z_s_nine (carry s (i+11))
      (backCarry s (L+4) (i+10)) (backCarry s (L+4) (i+11))
      (by simpa only [ScalarColumn,hQP.1] using hSScalar)
    have hVValues := q16z_nine_v_values (v (i+10))
      (backCarry s (L+4) (i+10)) (backCarry s (L+4) (i+11))
      hSc.2.2.2.1 hSP.2
      (by simpa only [hQP.1,hSP.1,Nat.zero_add] using hVMap)
    have hVFull : carry v (i+11)=1 ∧
        ((backCarry s (L+4) (i+10)=0 ∧ backCarry v (L+4) (i+10)=1 ∧
        v (i+10)=18 ∧ backCarry s (L+4) (i+11)=0) ∨
       (backCarry s (L+4) (i+10)=1 ∧ backCarry v (L+4) (i+10)=0 ∧
        v (i+10)=9 ∧ backCarry s (L+4) (i+11)=1 ∧
        backCarry v (L+4) (i+11)=0)) := by
      rcases hVValues with hEighteen | hNineV
      · have hVP := q16z_v_eighteen (carry v (i+11))
          (backCarry v (L+4) (i+10)) (backCarry v (L+4) (i+11))
          (by simpa only [ScalarColumn,hEighteen.2.2] using hVScalar)
        exact ⟨hVP.1,Or.inl ⟨hEighteen.1,hVP.2,hEighteen.2.2,hEighteen.2.1⟩⟩
      · have hBV0 := q16z_guard_zero (backCarry v (L+4) (i+10))
          (by simpa only [hNineV.1] using hGuardPorts.2)
        have hVP := q16z_v_nine (carry v (i+11))
          (backCarry v (L+4) (i+11))
          (by simpa only [ScalarColumn,hNineV.2.2,hBV0] using hVScalar)
        exact ⟨hVP.1,Or.inr ⟨hNineV.1,hBV0,hNineV.2.2,hNineV.2.1,hVP.2⟩⟩
    exact ⟨hU9,hUP.1,hRP.1,hQP.1,hUP.2.1,hUP.2.2,hRP.2.1,hRP.2.2,
      hQP.2.1,hQP.2.2,hSP.1,hVFull.1,hVFull.2⟩
  refine ⟨hZRoom,⟨hGuardPorts.1,hBQZ⟩,⟨hSY,hVY⟩,hZLow,
    ⟨hZBack.1,hZBack.2.1,hZBack.2.2.1,hBQZ⟩,
    ⟨hGuardPorts.2,hSc.2.2.2.1,hVc.2.2.2.1,
      hQc.2.2.2.2.1,hSc.2.2.2.2.1,hVc.2.2.2.2.1⟩,
    ⟨hEMap,hDMap,hUMap,hRMap,hQMap,hVMap⟩,?_⟩
  rcases hDCases with hD9 | hD14 | hD15
  · exact Or.inl ⟨Or.inl ⟨hD9.1,hD9.2.2.1⟩,hD9.2.2.2,hNine hD9.2.1⟩
  · exact Or.inl ⟨Or.inr ⟨hD14.1,hD14.2.2.1⟩,hD14.2.2.2,hNine hD14.2.1⟩
  · have hUP := q16z_fifteen_r (u (i+10)) (r (i+10)) (carry u (i+11))
      (backCarry u (L+3) (i+11)) hUScalar hD15.2.1 hUMap
    have hRP := q16z_r_small (r (i+10)) (q (i+10)) (carry r (i+11))
      (backCarry r (L+3) (i+11)) hRScalar hUP.2 hRMap
    have hQP := q16z_q_small (q (i+10)) (carry q (i+11))
      (backCarry q (L+3) (i+11)) hQScalar hRP.2.2.1
    have hSValue : s (i+10)=q (i+10)+10 := by
      simpa only [hQP,Nat.mul_zero,Nat.add_zero] using hQMap
    have hSGe := q16z_s_value (s (i+10)) (q (i+10)) hSValue
    have hSP := q16z_s_large (s (i+10)) (carry s (i+11))
      (backCarry s (L+4) (i+10)) (backCarry s (L+4) (i+11)) hSScalar hSGe
    have hBV0 := q16z_guard_zero (backCarry v (L+4) (i+10))
      (by simpa only [hSP.2] using hGuardPorts.2)
    have hVUpper := q16z_v_upper (v (i+10)) (carry v (i+11))
      (backCarry v (L+4) (i+11))
      (by simpa only [ScalarColumn,hBV0] using hVScalar)
    have hSCap := q16z_s_cap (s (i+10)) (v (i+10))
      (backCarry s (L+4) (i+11)) hVUpper
      (by simpa only [hSP.1,hSP.2] using hVMap)
    have hQCap := q16z_q_cap (q (i+10)) (s (i+10)) hSValue hSCap
    have hRCap := q16z_r_cap (q (i+10)) (r (i+10))
      (backCarry r (L+3) (i+11)) hQCap hRP.2.2.2
    have hU10 := q16z_u_ten (u (i+10)) (r (i+10))
      (backCarry u (L+3) (i+11)) hD15.2.1 hRCap
      (by simpa only [hUP.1] using hUMap)
    have hBD0 := q16z_d_next_zero (backCarry d (L+3) (i+11))
      (by simpa only [hD15.1,hD15.2.2,hU10.1] using hDMap)
    have hVValue := q16z_v_q (v (i+10)) (q (i+10))
      (backCarry s (L+4) (i+11))
      (by simpa only [hSP.1,hSP.2,hSValue] using hVMap)
    have hE15 := q16z_e_fifteen (e (i+10)) (carry e (i+10)) (carry e (i+11))
      (backCarry e (L+2) (i+10)) (backCarry e (L+2) (i+11))
      (by simpa only [ScalarColumn,Nat.add_assoc] using hEc)
      (by simpa only [hD15.1] using hEMap)
    have hEYFive : e (i+9)=5 := by
      rcases hEPhases.2 with hFive | hFourteen
      · exact hFive.1
      · exact False.elim (Nat.zero_ne_one (hE15.2.1.symm.trans hFourteen.2.1))
    exact Or.inr ⟨hD15.1,hU10.1,q16z_zero_or_one (r (i+10)) hRCap,
      ⟨hRP.2.1,hQCap⟩,hSValue,hVValue,hRP.2.2.2,hD15.2.2,hBD0,
      hUP.1,hU10.2.symm,hRP.1,hQP,hSP.1,hSP.2,hBV0,hEYFive,
      hE15.1,hE15.2.1,hE15.2.2.1,hE15.2.2.2.1,hE15.2.2.2.2,hVUpper⟩

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QSixteenFollowing
