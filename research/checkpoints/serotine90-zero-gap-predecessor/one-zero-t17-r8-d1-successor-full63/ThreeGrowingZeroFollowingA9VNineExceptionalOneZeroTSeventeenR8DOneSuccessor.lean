import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8NoRNine

/-!
SOURCE_ONLY_UNCOMPILED. Root179 / CurrentGaps433.
The original63 frame and the complete Root R_X-nine exclusion result are retained.
D_T17, R_T8, guardT and D_X1 are returned conditional inlets.
At Y=i+9 the SAME D/U/R/Q/S/V columns are all nine; E_Y=7 and A_Y=4 or13.
All incoming and outgoing listed carry ports are explicit. GuardY is derived.
Only Y≤L is claimed; no guardY premise or strict Y<L premise is added.
The retained parent preserves every F phase and all other free reflected bits.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8DOneSuccessor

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

private theorem small_reflected_one_lower (x n : Nat)
    (_hn : n≤1) (_h : 10≤x+n) : 9≤x := by
  omega

private theorem r8_s_nine_ports (v c b : Nat)
    (hS : ScalarColumn 9 0 c 1 b)
    (hMap : v+10*(c+1)=2*9+b) :
    v=9 ∧ c=0 ∧ b=1 := by
  rcases hS with ⟨_,_,_,_,hb,hLow,_,hBack,_⟩
  omega

private theorem r8_nine_back_column (c b : Nat)
    (h : ScalarColumn 9 0 c 1 b) : c=0 ∧ b=1 := by
  rcases h with ⟨_,_,_,_,hb,hLow,_,hBack,_⟩
  omega

private theorem r8_s_v_range (s v c b : Nat)
    (hS : ScalarColumn s 0 c 1 b) (hV : 9≤v)
    (hMap : v+10*(c+1)=2*s+b) :
    (s=9 ∧ v=9 ∧ c=0 ∧ b=1) ∨
    (14≤s ∧ s≤18 ∧ c=1 ∧ v+20=2*s+b) := by
  rcases hS with ⟨hs,_,hc,_,hb,hLow,hUpper,hBack,_⟩
  omega

private theorem small_normalize_twelve (y x c b : Nat)
    (h : y+10*(c+1)=x+12+1+b) : y+10*c=x+3+b := by
  omega

private theorem small_f_next_offset_three (x a l c b n : Nat)
    (hCol : ScalarColumn x l c b n)
    (ha : a=7 ∨ a=8) (hMap : a+10*c=x+3+b) :
    ((x+3=a ∧ c=0 ∧ b=0) ∨ (x=a+6 ∧ c=1 ∧ b=1)) ∧ x≤14 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  rcases ha with h7 | h8 <;> omega

private theorem d1_indices (L i : Nat) (hX : i+8<L) :
    i+9≤L ∧ i+8<L+3 ∧ i+8<L+4 ∧ 0<i+9 ∧
    i+9<L+1 ∧ i+9<L+2 ∧ i+9<L+3 ∧ i+9<L+4 ∧
    i+9-1=i+8 := by
  omega

private theorem d1_dx_ports (c b : Nat)
    (hCol : ScalarColumn 1 1 c 0 b)
    (hMap : 4+10*c=2*1+1+b) : c=0 ∧ b=1 := by
  rcases hCol with ⟨_,_,_,_,hb,hLow,_,_,_⟩
  omega

private theorem d1_ux_ports (c b : Nat)
    (hCol : ScalarColumn 4 1 c 0 b)
    (hMap : 10+10*c=2*4+1+b) : c=0 ∧ b=1 := by
  rcases hCol with ⟨_,_,_,_,hb,hLow,_,_,_⟩
  omega

private theorem d1_rx_ports (c b : Nat)
    (hCol : ScalarColumn 10 0 c 1 b)
    (hMap : 10*(c+1)=2*10+b) : c=1 ∧ b=0 := by
  rcases hCol with ⟨_,_,hc,_,hb,hLow,hUpper,_,_⟩
  omega

private theorem d1_qx_ports (c b n : Nat)
    (hCol : ScalarColumn 0 1 c b n)
    (hMap : 9+10*(c+1)=19+b) : c=0 ∧ b=0 := by
  rcases hCol with ⟨_,_,_,hb,_,hLow,_,_,_⟩
  omega

private theorem d1_e_balance (d e c b : Nat)
    (h : d+10*(c+1)=e+11+1+b) : d+10*c=e+2+b := by
  omega

private theorem d1_e_output_upper (d e c b : Nat)
    (hUpper : e+1≤10*c+9) (hb : b≤1)
    (hMap : d+10*c=e+2+b) : d≤11 := by
  omega

private theorem d1_a_output_upper (e a l c b : Nat)
    (hUpper : a+l≤10*c+9) (hb : b≤1)
    (hMap : e+10*c=a+3+b) : e≤13 := by
  omega

private theorem d1_a_low (a : Nat) (h : a+8=11) : a=3 := by
  omega

private theorem d1_d_nine (d u c b : Nat)
    (hCol : ScalarColumn d 0 c 1 b)
    (hD : d≤11) (hU : 9≤u)
    (hMap : u+10*(c+1)=2*d+b) :
    d=9 ∧ u=9 ∧ c=0 ∧ b=1 := by
  rcases hCol with ⟨_,_,hc,_,hb,hLow,hUpper,hBack,_⟩
  omega

private theorem d1_next_nine (x : Nat)
    (h : x+10=2*9+1) : x=9 := by
  omega

private theorem d1_r_nine_ports (c b : Nat)
    (hCol : ScalarColumn 9 1 c 0 b) : c=1 ∧ b=0 := by
  rcases hCol with ⟨_,_,hc,_,_,hLow,hUpper,_,hBackUpper⟩
  omega

private theorem d1_s_upper (q s c b : Nat)
    (hUpper : q≤10*c+9) (hb : b≤1)
    (hMap : s+10*c=q+b) : s≤10 := by
  omega

private theorem d1_sv_small (s v c b : Nat) (hs : s≤10)
    (h : (s=9 ∧ v=9 ∧ c=0 ∧ b=1) ∨
      (14≤s ∧ s≤18 ∧ c=1 ∧ v+20=2*s+b)) :
    s=9 ∧ v=9 ∧ c=0 ∧ b=1 := by
  omega

private theorem d1_nine_zero_low (c b n : Nat)
    (hCol : ScalarColumn 9 0 c b n) : c=0 := by
  rcases hCol with ⟨_,_,_,_,_,hLow,_,_,_⟩
  omega

private theorem d1_q_nine_back (b n : Nat)
    (hCol : ScalarColumn 9 0 0 b n)
    (hMap : 9=9+b) : b=0 ∧ n=0 := by
  rcases hCol with ⟨_,_,_,_,_,_,_,_,hBackUpper⟩
  omega

private theorem d1_e_nine (e c b n : Nat)
    (hCol : ScalarColumn e 1 c b n) (he : e≤13)
    (hMap : 9+10*c=e+2+b) : e=7 ∧ c=0 ∧ b=0 := by
  rcases hCol with ⟨_,_,hc,hb,hn,_,_,hBack,_⟩
  omega

private theorem d1_a_four (a : Nat) (h : a+3=7) : a=4 := by
  omega


theorem three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_d_one_successor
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
    ((((((((((i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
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
      (carry v (i+7)+backCarry v (L+4) (i+8)) → d (i+8)=1 →
    i+9≤L ∧
    (u (i+8)=4 ∧ r (i+8)=10 ∧ q (i+8)=0 ∧ s (i+8)=9 ∧ v (i+8)=9) ∧
    (e (i+8)=11 ∧ carry e (i+8)=0 ∧ carry e (i+9)=1 ∧ backCarry e (L+2) (i+8)=1) ∧
    (carry a (i+8)=0 ∧ ((a (i+8)=3 ∧ carry a (i+9)=0 ∧ backCarry a (L+1) (i+8)=0) ∨
      (a (i+8)=12 ∧ carry a (i+9)=1 ∧ backCarry a (L+1) (i+8)=1))) ∧
    (carry d (i+9)=0 ∧ carry u (i+9)=0 ∧ carry r (i+9)=1 ∧
      carry q (i+9)=0 ∧ carry s (i+9)=0 ∧ carry v (i+9)=0) ∧
    (backCarry d (L+3) (i+9)=1 ∧ backCarry u (L+3) (i+9)=1 ∧
      backCarry r (L+3) (i+9)=0 ∧ backCarry q (L+3) (i+9)=0 ∧
      backCarry s (L+4) (i+9)=1 ∧ backCarry v (L+4) (i+9)=1) ∧
    (d (i+9)=9 ∧ u (i+9)=9 ∧ r (i+9)=9 ∧ q (i+9)=9 ∧ s (i+9)=9 ∧ v (i+9)=9) ∧
    (e (i+9)=7 ∧ carry e (i+10)=0 ∧ backCarry e (L+2) (i+9)=0) ∧
    ((a (i+9)=4 ∧ carry a (i+10)=0 ∧ backCarry a (L+1) (i+9)=0) ∨
      (a (i+9)=13 ∧ carry a (i+10)=1 ∧ backCarry a (L+1) (i+9)=1)) ∧
    (carry d (i+10)=0 ∧ carry u (i+10)=0 ∧ carry r (i+10)=1 ∧
      carry q (i+10)=0 ∧ carry s (i+10)=0 ∧ carry v (i+10)=0) ∧
    (backCarry d (L+3) (i+10)=1 ∧ backCarry u (L+3) (i+10)=1 ∧
      backCarry r (L+3) (i+10)=0 ∧ backCarry q (L+3) (i+10)=0 ∧
      backCarry s (L+4) (i+10)=1 ∧ backCarry v (L+4) (i+10)=1) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+9))
      (carry s (i+9)+backCarry s (L+4) (i+10))
      (carry v (i+9)+backCarry v (L+4) (i+10))) ∧
    (e (i+9)+10*carry a (i+10)=a (i+9)+3+backCarry a (L+1) (i+9) ∧
      d (i+9)+10*carry e (i+10)=e (i+9)+2+backCarry e (L+2) (i+9) ∧
      u (i+9)+10*(carry d (i+10)+1)=2*d (i+9)+backCarry d (L+3) (i+10) ∧
      r (i+9)+10*(carry u (i+10)+1)=2*u (i+9)+backCarry u (L+3) (i+10) ∧
      q (i+9)+10*carry r (i+10)=2*r (i+9)+1+backCarry r (L+3) (i+10) ∧
      s (i+9)+10*carry q (i+10)=q (i+9)+backCarry q (L+3) (i+9) ∧
      v (i+9)+10*(carry s (i+10)+1)=2*s (i+9)+backCarry s (L+4) (i+10))) := by
  have hWhole := P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8NoRNine.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_no_r_nine
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional
      hNextGuard hSHOne hSKZero
  refine ⟨hWhole, ?_⟩
  intro hDT hRT hGuardT hDX
  have hRow := (hWhole.2 hDT hRT hGuardT).2.2 hDX
  rcases hRow with ⟨hUX,hRX,hQX,hSX⟩
  have hCommon := (((hWhole.1.1.2 hDT).2 hRT).2 hGuardT)
  rcases hCommon with
    ⟨hXRoom,_hQT,_hST,_hVT,hSVBits,hDURQBits,_hDValues,_hRows,
      hEAPorts,_hFOffsets,_hSVProfiles,hMaps,_hQBound,_hNine⟩
  have hTCommon := hWhole.1.1.1.2 hDT
  rcases hTCommon with
    ⟨_hXR,_hET,_hAT,hEBits,hABits,_hFPhase,_hNineContinuation⟩
  have hLEX : carry e (i+8)=0 := hEBits.2.1
  have hBEX : backCarry e (L+2) (i+8)=1 := hEBits.2.2.2
  have hLAX : carry a (i+8)=0 := hABits.2.1
  have hEAInput : e (i+8)=11 ∧ carry e (i+9)=1 ∧
      ((a (i+8)=3 ∧ carry a (i+9)=0 ∧ backCarry a (L+1) (i+8)=0) ∨
      (a (i+8)=12 ∧ carry a (i+9)=1 ∧ backCarry a (L+1) (i+8)=1)) := by
    rcases hEAPorts with hNine | hSmall
    · exact False.elim ((by decide : (1 : Nat)≠9) (hDX.symm.trans hNine.1))
    · have hEX : e (i+8)=11 := by simpa only [hDX] using hSmall.2.1
      refine ⟨hEX,hSmall.2.2.1,?_⟩
      rcases hSmall.2.2.2 with hLow | hHigh
      · exact Or.inl ⟨d1_a_low (a (i+8))
          (by simpa only [hEX] using hLow.1),hLow.2.1,hLow.2.2⟩
      · exact Or.inr ⟨by simpa only [hEX] using hHigh.1,hHigh.2.1,hHigh.2.2⟩
  rcases hEAInput with ⟨hEX,hLEY,hAXCases⟩
  have hLDX : carry d (i+8)=1 := hDURQBits.1
  have hLUX : carry u (i+8)=1 := hDURQBits.2.1
  have hLRX : carry r (i+8)=0 := hDURQBits.2.2.1
  have hLQX : carry q (i+8)=1 := hDURQBits.2.2.2.1
  have hBDX : backCarry d (L+3) (i+8)=0 := hDURQBits.2.2.2.2.1
  have hBUX : backCarry u (L+3) (i+8)=0 := hDURQBits.2.2.2.2.2.1
  have hBRX : backCarry r (L+3) (i+8)=1 := hDURQBits.2.2.2.2.2.2
  have hLSX : carry s (i+8)=0 := hSVBits.1
  have hLVX : carry v (i+8)=0 := hSVBits.2.1
  have hBSX : backCarry s (L+4) (i+8)=1 := hSVBits.2.2.2.2.1
  have hBVX : backCarry v (L+4) (i+8)=1 := hSVBits.2.2.2.2.2
  rcases d1_indices L i hXRoom with
    ⟨hYLe,hX3,hX4,hYPos,hY1,hY2,hY3,hY4,hYPred⟩
  have hDcX : ScalarColumn (d (i+8)) (carry d (i+8)) (carry d (i+9))
      (backCarry d (L+3) (i+8)) (backCarry d (L+3) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints d (L+3) (i+8) hd hX3
  have hUcX : ScalarColumn (u (i+8)) (carry u (i+8)) (carry u (i+9))
      (backCarry u (L+3) (i+8)) (backCarry u (L+3) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints u (L+3) (i+8) hu hX3
  have hRcX : ScalarColumn (r (i+8)) (carry r (i+8)) (carry r (i+9))
      (backCarry r (L+3) (i+8)) (backCarry r (L+3) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints r (L+3) (i+8) hr hX3
  have hQcX : ScalarColumn (q (i+8)) (carry q (i+8)) (carry q (i+9))
      (backCarry q (L+3) (i+8)) (backCarry q (L+3) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints q (L+3) (i+8) hq hX3
  have hScX : ScalarColumn (s (i+8)) (carry s (i+8)) (carry s (i+9))
      (backCarry s (L+4) (i+8)) (backCarry s (L+4) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints s (L+4) (i+8) hs hX4
  have hVcX : ScalarColumn (v (i+8)) (carry v (i+8)) (carry v (i+9))
      (backCarry v (L+4) (i+8)) (backCarry v (L+4) (i+9)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints v (L+4) (i+8) hv hX4
  have hDPorts := d1_dx_ports (carry d (i+9)) (backCarry d (L+3) (i+9))
    (by simpa only [hDX,hLDX,hBDX] using hDcX)
    (by simpa only [hDX,hUX,Nat.zero_add] using hMaps.1)
  have hUPorts := d1_ux_ports (carry u (i+9)) (backCarry u (L+3) (i+9))
    (by simpa only [hUX,hLUX,hBUX] using hUcX)
    (by simpa only [hUX,hRX,Nat.zero_add] using hMaps.2.1)
  have hRPorts := d1_rx_ports (carry r (i+9)) (backCarry r (L+3) (i+9))
    (by simpa only [hRX,hLRX,hBRX] using hRcX)
    (by simpa only [hRX,hQX,Nat.zero_add] using hMaps.2.2.1)
  have hQPorts := d1_qx_ports (carry q (i+9))
    (backCarry q (L+3) (i+8)) (backCarry q (L+3) (i+9))
    (by simpa only [hQX,hLQX] using hQcX)
    (by simpa only [hQX,hSX,Nat.zero_add] using hMaps.2.2.2.1)
  have hSPorts := r8_s_nine_ports (v (i+8))
    (carry s (i+9)) (backCarry s (L+4) (i+9))
    (by simpa only [hSX,hLSX,hBSX] using hScX)
    (by simpa only [hSX] using hMaps.2.2.2.2)
  have hVPorts := r8_nine_back_column (carry v (i+9)) (backCarry v (L+4) (i+9))
    (by simpa only [hSPorts.1,hLVX,hBVX] using hVcX)
  rcases hDPorts with ⟨hLDY,hBDY⟩
  rcases hUPorts with ⟨hLUY,hBUY⟩
  rcases hRPorts with ⟨hLRY,hBRY⟩
  rcases hQPorts with ⟨hLQY,hBQX⟩
  rcases hSPorts with ⟨hVX,hLSY,hBSY⟩
  rcases hVPorts with ⟨hLVY,hBVY⟩
  have hAcY : ScalarColumn (a (i+9)) (carry a (i+9)) (carry a (i+10))
      (backCarry a (L+1) (i+9)) (backCarry a (L+1) (i+10)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints a (L+1) (i+9) ha hY1
  have hEcY : ScalarColumn (e (i+9)) (carry e (i+9)) (carry e (i+10))
      (backCarry e (L+2) (i+9)) (backCarry e (L+2) (i+10)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints e (L+2) (i+9) he hY2
  have hDcY : ScalarColumn (d (i+9)) (carry d (i+9)) (carry d (i+10))
      (backCarry d (L+3) (i+9)) (backCarry d (L+3) (i+10)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints d (L+3) (i+9) hd hY3
  have hUcY : ScalarColumn (u (i+9)) (carry u (i+9)) (carry u (i+10))
      (backCarry u (L+3) (i+9)) (backCarry u (L+3) (i+10)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints u (L+3) (i+9) hu hY3
  have hRcY : ScalarColumn (r (i+9)) (carry r (i+9)) (carry r (i+10))
      (backCarry r (L+3) (i+9)) (backCarry r (L+3) (i+10)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints r (L+3) (i+9) hr hY3
  have hQcY : ScalarColumn (q (i+9)) (carry q (i+9)) (carry q (i+10))
      (backCarry q (L+3) (i+9)) (backCarry q (L+3) (i+10)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints q (L+3) (i+9) hq hY3
  have hScY : ScalarColumn (s (i+9)) (carry s (i+9)) (carry s (i+10))
      (backCarry s (L+4) (i+9)) (backCarry s (L+4) (i+10)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints s (L+4) (i+9) hs hY4
  have hVcY : ScalarColumn (v (i+9)) (carry v (i+9)) (carry v (i+10))
      (backCarry v (L+4) (i+9)) (backCarry v (L+4) (i+10)) := by
    simpa only [ScalarColumn,Nat.add_assoc] using
      column_constraints v (L+4) (i+9) hv hY4
  have hAMY := growing_balance a (L+1) (i+9) ha hYPos hY1 hAG
  rw [hAE (i+9) hY1,hYPred] at hAMY
  have hEMY := growing_balance e (L+2) (i+9) he hYPos hY2 hEG
  rw [hED (i+9) hY2,hYPred] at hEMY
  have hDMY := nongrowing_balance d (L+3) (i+9) hd hY3 hDNG
  rw [hDU (i+9) hY3] at hDMY
  have hUMY := nongrowing_balance u (L+3) (i+9) hu hY3 hUNG
  rw [hUR (i+9) hY3] at hUMY
  have hRMY := nongrowing_balance r (L+3) (i+9) hr hY3 hRNG
  rw [hRQ (i+9) hY3] at hRMY
  have hQMY := growing_balance q (L+3) (i+9) hq hYPos hY3 hQG
  rw [hQS (i+9) hY3,hYPred] at hQMY
  have hSMY := nongrowing_balance s (L+4) (i+9) hs hY4 hSNG
  rw [hSV (i+9) hY4] at hSMY
  have hAMap : e (i+9)+10*carry a (i+10)=a (i+9)+3+backCarry a (L+1) (i+9) := by
    rcases hAXCases with hLow | hHigh
    · simpa only [hLow.1,hLow.2.1,hLow.2.2,Nat.add_zero,Nat.add_assoc] using hAMY
    · exact small_normalize_twelve (e (i+9)) (a (i+9))
        (carry a (i+10)) (backCarry a (L+1) (i+9))
        (by simpa only [hHigh.1,hHigh.2.1,hHigh.2.2,Nat.add_assoc] using hAMY)
  have hEMap : d (i+9)+10*carry e (i+10)=e (i+9)+2+backCarry e (L+2) (i+9) := by
    exact d1_e_balance (d (i+9)) (e (i+9))
      (carry e (i+10)) (backCarry e (L+2) (i+9))
      (by simpa only [hEX,hLEY,hBEX,Nat.add_assoc] using hEMY)
  have hDMap : u (i+9)+10*(carry d (i+10)+1)=2*d (i+9)+backCarry d (L+3) (i+10) := by
    simpa only [hLDY,hBDY,Nat.add_zero,Nat.add_assoc] using hDMY
  have hUMap : r (i+9)+10*(carry u (i+10)+1)=2*u (i+9)+backCarry u (L+3) (i+10) := by
    simpa only [hLUY,hBUY,Nat.add_zero,Nat.add_assoc] using hUMY
  have hRMap : q (i+9)+10*carry r (i+10)=2*r (i+9)+1+backCarry r (L+3) (i+10) := by
    simpa only [hLRY,hBRY,Nat.add_zero,Nat.add_assoc] using hRMY
  have hQMap : s (i+9)+10*carry q (i+10)=q (i+9)+backCarry q (L+3) (i+9) := by
    simpa only [hQX,hLQY,hBQX,Nat.add_zero,Nat.add_assoc] using hQMY
  have hSMap : v (i+9)+10*(carry s (i+10)+1)=2*s (i+9)+backCarry s (L+4) (i+10) := by
    simpa only [hLSY,hBSY,Nat.add_zero,Nat.add_assoc] using hSMY
  have hDUpper : d (i+9)≤11 := d1_e_output_upper
    (d (i+9)) (e (i+9)) (carry e (i+10)) (backCarry e (L+2) (i+9))
    (by simpa only [hLEY] using hEcY.2.2.2.2.2.2.1)
    hEcY.2.2.2.1 hEMap
  have hULower : 9≤u (i+9) := small_reflected_one_lower
    (u (i+9)) (backCarry u (L+3) (i+10)) hUcY.2.2.2.2.1
    (by simpa only [hBUY] using hUcY.2.2.2.2.2.2.2.1)
  have hDYNine := d1_d_nine (d (i+9)) (u (i+9))
    (carry d (i+10)) (backCarry d (L+3) (i+10))
    (by simpa only [hLDY,hBDY] using hDcY) hDUpper hULower hDMap
  rcases hDYNine with ⟨hDY,hUY,hLDZ,hBDZ⟩
  have hUYNine := r8_nine_back_column (carry u (i+10)) (backCarry u (L+3) (i+10))
    (by simpa only [hUY,hLUY,hBUY] using hUcY)
  rcases hUYNine with ⟨hLUZ,hBUZ⟩
  have hRY : r (i+9)=9 := d1_next_nine (r (i+9))
    (by simpa only [hUY,hLUZ,hBUZ] using hUMap)
  have hRYPorts := d1_r_nine_ports (carry r (i+10)) (backCarry r (L+3) (i+10))
    (by simpa only [hRY,hLRY,hBRY] using hRcY)
  rcases hRYPorts with ⟨hLRZ,hBRZ⟩
  have hQY : q (i+9)=9 := d1_next_nine (q (i+9))
    (by simpa only [hRY,hLRZ,hBRZ,Nat.add_zero] using hRMap)
  have hLQZ : carry q (i+10)=0 := d1_nine_zero_low
    (carry q (i+10)) (backCarry q (L+3) (i+9)) (backCarry q (L+3) (i+10))
    (by simpa only [hQY,hLQY] using hQcY)
  have hSUpper : s (i+9)≤10 := d1_s_upper (q (i+9)) (s (i+9))
    (carry q (i+10)) (backCarry q (L+3) (i+9))
    (by simpa only [hLQY,Nat.add_zero] using hQcY.2.2.2.2.2.2.1)
    hQcY.2.2.2.1 hQMap
  have hVLower : 9≤v (i+9) := small_reflected_one_lower
    (v (i+9)) (backCarry v (L+4) (i+10)) hVcY.2.2.2.2.1
    (by simpa only [hBVY] using hVcY.2.2.2.2.2.2.2.1)
  have hSVRange := r8_s_v_range (s (i+9)) (v (i+9))
    (carry s (i+10)) (backCarry s (L+4) (i+10))
    (by simpa only [hLSY,hBSY] using hScY) hVLower hSMap
  have hSVNine := d1_sv_small (s (i+9)) (v (i+9))
    (carry s (i+10)) (backCarry s (L+4) (i+10)) hSUpper hSVRange
  rcases hSVNine with ⟨hSY,hVY,hLSZ,hBSZ⟩
  have hVYNine := r8_nine_back_column (carry v (i+10)) (backCarry v (L+4) (i+10))
    (by simpa only [hVY,hLVY,hBVY] using hVcY)
  rcases hVYNine with ⟨hLVZ,hBVZ⟩
  have hQYBack := d1_q_nine_back (backCarry q (L+3) (i+9))
    (backCarry q (L+3) (i+10))
    (by simpa only [hQY,hLQY,hLQZ] using hQcY)
    (by simpa only [hSY,hQY,hLQZ,Nat.mul_zero,Nat.add_zero] using hQMap)
  rcases hQYBack with ⟨hBQY,hBQZ⟩
  have hEUpper : e (i+9)≤13 := d1_a_output_upper
    (e (i+9)) (a (i+9)) (carry a (i+9)) (carry a (i+10))
    (backCarry a (L+1) (i+9)) hAcY.2.2.2.2.2.2.1 hAcY.2.2.2.1 hAMap
  have hEYNine := d1_e_nine (e (i+9)) (carry e (i+10))
    (backCarry e (L+2) (i+9)) (backCarry e (L+2) (i+10))
    (by simpa only [hLEY] using hEcY) hEUpper
    (by simpa only [hDY] using hEMap)
  rcases hEYNine with ⟨hEY,hLEZ,hBEY⟩
  have hAYRange := small_f_next_offset_three (a (i+9)) 7 (carry a (i+9))
    (carry a (i+10)) (backCarry a (L+1) (i+9)) (backCarry a (L+1) (i+10))
    hAcY (Or.inl rfl) (by simpa only [hEY] using hAMap)
  have hAYPorts : (a (i+9)=4 ∧ carry a (i+10)=0 ∧ backCarry a (L+1) (i+9)=0) ∨
      (a (i+9)=13 ∧ carry a (i+10)=1 ∧ backCarry a (L+1) (i+9)=1) := by
    rcases hAYRange.1 with hLow | hHigh
    · exact Or.inl ⟨d1_a_four (a (i+9)) hLow.1,hLow.2.1,hLow.2.2⟩
    · exact Or.inr ⟨by simpa only using hHigh.1,hHigh.2.1,hHigh.2.2⟩
  have hGuardY : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+9))
      (carry s (i+9)+backCarry s (L+4) (i+10))
      (carry v (i+9)+backCarry v (L+4) (i+10)) := by
    simpa only [hSY,hLSY,hLVY,hBSZ,hBVZ,Nat.zero_add] using
      ((_root_.Direct196Nongrowth.double_guard_nine 1 1).mpr
        (Or.inr ⟨rfl,Nat.le_refl 1⟩))
  exact ⟨hYLe,⟨hUX,hRX,hQX,hSX,hVX⟩,
    ⟨hEX,hLEX,hLEY,hBEX⟩,⟨hLAX,hAXCases⟩,
    ⟨hLDY,hLUY,hLRY,hLQY,hLSY,hLVY⟩,
    ⟨hBDY,hBUY,hBRY,hBQY,hBSY,hBVY⟩,
    ⟨hDY,hUY,hRY,hQY,hSY,hVY⟩,⟨hEY,hLEZ,hBEY⟩,hAYPorts,
    ⟨hLDZ,hLUZ,hLRZ,hLQZ,hLSZ,hLVZ⟩,
    ⟨hBDZ,hBUZ,hBRZ,hBQZ,hBSZ,hBVZ⟩,hGuardY,
    ⟨hAMap,hEMap,hDMap,hUMap,hRMap,hQMap,hSMap⟩⟩

#print axioms three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_d_one_successor

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8DOneSuccessor
