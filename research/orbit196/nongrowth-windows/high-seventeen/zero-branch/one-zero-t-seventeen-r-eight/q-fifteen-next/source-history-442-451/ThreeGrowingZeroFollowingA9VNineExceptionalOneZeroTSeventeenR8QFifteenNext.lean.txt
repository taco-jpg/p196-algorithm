import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QSeventeenNext

/-!
SOURCE_ONLY_UNCOMPILED. Preserve the whole original63 Q-seventeen parent.
The returned Q_X15 branch has reflected U_Y=0, unlike Q_X16.
Seven correlated D/U/R/Q/S successor rows are retained. Both E windows
exclude D_Y13; no inference is made from the coarse D_Y upper bound alone.
Current and next reflected Q/S/V bits are kept at their exact positions.
The guardY classification is returned, with no new caller guard or room.
Earlier F phases and all parent alternatives remain in the first conjunct.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFifteenNext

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

private theorem q17_d_ports (c b : Nat)
    (hD : ScalarColumn 3 1 c 0 b)
    (hMap : 8+10*c=2*3+1+b) : c=0 ∧ b=1 := by
  rcases hD with ⟨_,_,hc,_,hb,hl,_,_,_⟩
  omega

private theorem q17_d_upper (d e c b : Nat)
    (hb : b≤1) (hUpper : e+1≤10*c+9)
    (hMap : d+10*(c+1)=e+14+b) : d≤13 := by
  omega

private theorem q15_indices (L i : Nat) (hX : i+8<L) :
    i+8<L+3 ∧ i+9≤L ∧ 0<i+9 ∧ i+9<L+1 ∧
    i+9<L+2 ∧ i+9<L+3 ∧ i+9<L+4 ∧ (i+9)-1=i+8 := by
  omega

private theorem q15_row (d u r q s : Nat)
    (hRows : (d=1 ∧ u=4 ∧ r=9 ∧ q=9 ∧ s=9) ∨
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
    (d=9 ∧ u=9 ∧ r=9 ∧ q=9 ∧ s=9)) (hQ : q=15) :
    d=3 ∧ u=8 ∧ r=17 ∧ s=15 := by
  omega

private theorem q15_u_x_ports (c b : Nat)
    (hU : ScalarColumn 8 1 c 0 b)
    (hMap : 17+10*c=2*8+1+b) : c=0 ∧ b=0 := by
  rcases hU with ⟨_,_,hc,_,hb,hLow,_,_,_⟩
  omega

private theorem q15_r_x_ports (c b : Nat)
    (hR : ScalarColumn 17 0 c 1 b)
    (hMap : 15+10*(c+1)=2*17+b) : c=1 ∧ b=1 := by
  rcases hR with ⟨_,_,hc,_,hb,hLow,hUpper,_,_⟩
  omega

private theorem q15_q_x_ports (c b n : Nat)
    (hQ : ScalarColumn 15 1 c b n)
    (hMap : 15+10*(c+1)=15+18+1+b) : c=1 ∧ b=1 := by
  rcases hQ with ⟨_,_,hc,hb,_,hLow,hUpper,_,_⟩
  omega

private theorem q15_a_five (a : Nat) (h : a+8=13) : a=5 := by
  omega

private theorem q15_a_high_normalize (e a c b : Nat)
    (h : e+10*(c+1)=a+15+b) : e+10*c=a+5+b := by
  omega

private theorem q15_e_upper (e a c b l : Nat)
    (hb : b≤1) (hUpper : a+l≤10*c+9)
    (hMap : e+10*c=a+5+b) : e≤15 := by
  omega

private theorem q15_u_y_ports (u c b : Nat)
    (hU : ScalarColumn u 0 c 0 b) : c=0 ∧ u≤9 := by
  rcases hU with ⟨_,_,hc,_,_,hLow,_,_,hBack⟩
  omega

private theorem q15_u_lower (u r b : Nat)
    (hb : b≤1) (hR : 9≤r) (hMap : r=2*u+b) : 4≤u := by
  omega

private theorem q15_du_pre (d u c b : Nat)
    (hD : ScalarColumn d 0 c 1 b) (hCap : d≤13) (hU : 4≤u)
    (hMap : u+10*(c+1)=2*d+b) :
    (d=9 ∨ d=12 ∨ d=13) ∧
    ((d=9 ∧ u=9 ∧ c=0 ∧ b=1) ∨
     (d=12 ∧ u=4 ∧ c=1 ∧ b=0) ∨
     (d=12 ∧ u=5 ∧ c=1 ∧ b=1) ∨
     (d=13 ∧ u=6 ∧ c=1 ∧ b=0) ∨
     (d=13 ∧ u=7 ∧ c=1 ∧ b=1)) := by
  rcases hD with ⟨_,_,hc,_,hb,hLow,hUpper,hBack,_⟩
  omega

private theorem q15_de_profiles (d e c b n : Nat)
    (hD : d=9 ∨ d=12 ∨ d=13) (hCap : e≤15)
    (hE : ScalarColumn e 1 c b n)
    (hMap : d+10*(c+1)=e+14+b) :
    (d=9 ∨ d=12) ∧
    ((d=9 ∧ e=5 ∧ c=0 ∧ b=0) ∨
     (d=9 ∧ e=14 ∧ c=1 ∧ b=1) ∨
     (d=12 ∧ e=8 ∧ c=0 ∧ b=0)) := by
  rcases hE with ⟨_,_,hc,hb,hn,hLow,hUpper,hBack,hBackUpper⟩
  omega

private theorem q15_du_final (d u c b : Nat)
    (hD : d=9 ∨ d=12)
    (hPre : (d=9 ∧ u=9 ∧ c=0 ∧ b=1) ∨
     (d=12 ∧ u=4 ∧ c=1 ∧ b=0) ∨
     (d=12 ∧ u=5 ∧ c=1 ∧ b=1) ∨
     (d=13 ∧ u=6 ∧ c=1 ∧ b=0) ∨
     (d=13 ∧ u=7 ∧ c=1 ∧ b=1)) :
    ((d=9 ∧ u=9) ∨ (d=12 ∧ (u=4 ∨ u=5))) ∧
    ((d=9 ∧ c=0 ∧ b=1) ∨
     (d=12 ∧ u=4 ∧ c=1 ∧ b=0) ∨
     (d=12 ∧ u=5 ∧ c=1 ∧ b=1)) := by
  omega

private theorem q15_u_values (d u : Nat)
    (h : (d=9 ∧ u=9) ∨ (d=12 ∧ (u=4 ∨ u=5))) :
    u=4 ∨ u=5 ∨ u=9 := by
  omega

private theorem q15_ur_cases (u r b : Nat)
    (hValues : u=4 ∨ u=5 ∨ u=9) (hU : ScalarColumn u 0 0 0 b)
    (hR : 9≤r) (hMap : r=2*u+b) :
    (u=9 ∧ r=18) ∨ (u=4 ∧ r=9) ∨
    (u=5 ∧ r=10) ∨ (u=5 ∧ r=11) := by
  rcases hU with ⟨_,_,_,_,hb,_,_,_,hBack⟩
  omega

private theorem q15_r_values (u r : Nat)
    (h : (u=9 ∧ r=18) ∨ (u=4 ∧ r=9) ∨
      (u=5 ∧ r=10) ∨ (u=5 ∧ r=11)) :
    r=9 ∨ r=10 ∨ r=11 ∨ r=18 := by
  omega

private theorem q15_rq_cases (r q c b : Nat)
    (hValues : r=9 ∨ r=10 ∨ r=11 ∨ r=18)
    (hR : ScalarColumn r 1 c 1 b)
    (hMap : q+10*(c+1)=2*r+1+b) :
    c=1 ∧
    ((r=9 ∧ q=0) ∨ (r=10 ∧ q=1) ∨ (r=10 ∧ q=2) ∨
     (r=11 ∧ q=3) ∨ (r=11 ∧ q=4) ∨
     (r=18 ∧ q=17) ∨ (r=18 ∧ q=18)) := by
  rcases hR with ⟨_,_,hc,_,hb,hLow,hUpper,hBack,_⟩
  omega

private theorem q15_q_values (r q : Nat)
    (h : (r=9 ∧ q=0) ∨ (r=10 ∧ q=1) ∨ (r=10 ∧ q=2) ∨
     (r=11 ∧ q=3) ∨ (r=11 ∧ q=4) ∨
     (r=18 ∧ q=17) ∨ (r=18 ∧ q=18)) :
    q≤4 ∨ q=17 ∨ q=18 := by
  omega

private theorem q15_qs_cases (q s c b n : Nat)
    (hValues : q≤4 ∨ q=17 ∨ q=18)
    (hQ : ScalarColumn q 1 c b n)
    (hMap : s+10*(c+1)=q+16+b) :
    ((q≤4 ∧ s=q+6) ∨ (q=17 ∧ s=14) ∨ (q=18 ∧ s=15)) ∧
    ((q≤4 ∧ c=0 ∧ b=0) ∨ ((q=17 ∨ q=18) ∧ c=1 ∧ b=1)) := by
  rcases hQ with ⟨_,_,hc,hb,hn,hLow,hUpper,hBack,hBackUpper⟩
  omega

private theorem q15_correlated_rows (d u r q s : Nat)
    (hDU : (d=9 ∧ u=9) ∨ (d=12 ∧ (u=4 ∨ u=5)))
    (hUR : (u=9 ∧ r=18) ∨ (u=4 ∧ r=9) ∨
      (u=5 ∧ r=10) ∨ (u=5 ∧ r=11))
    (hRQ : (r=9 ∧ q=0) ∨ (r=10 ∧ q=1) ∨ (r=10 ∧ q=2) ∨
      (r=11 ∧ q=3) ∨ (r=11 ∧ q=4) ∨
      (r=18 ∧ q=17) ∨ (r=18 ∧ q=18))
    (hQS : (q≤4 ∧ s=q+6) ∨ (q=17 ∧ s=14) ∨ (q=18 ∧ s=15)) :
    ((d=9 ∧ u=9 ∧ r=18 ∧ q=17 ∧ s=14) ∨
     (d=9 ∧ u=9 ∧ r=18 ∧ q=18 ∧ s=15) ∨
     (d=12 ∧ u=4 ∧ r=9 ∧ q=0 ∧ s=6) ∨
     (d=12 ∧ u=5 ∧ r=10 ∧ q=1 ∧ s=7) ∨
     (d=12 ∧ u=5 ∧ r=10 ∧ q=2 ∧ s=8) ∨
     (d=12 ∧ u=5 ∧ r=11 ∧ q=3 ∧ s=9) ∨
     (d=12 ∧ u=5 ∧ r=11 ∧ q=4 ∧ s=10)) ∧
    (s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=14 ∨ s=15) := by
  omega

private theorem q15_fifteen_phase (s : Nat) (h : s=15) :
    s≠9 ∧ s≠14 ∧ s≠16 ∧ s≠17 := by
  omega

private theorem q15_sv_profiles (s v c b n : Nat)
    (hValues : s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=14 ∨ s=15)
    (hS : ScalarColumn s 1 c b n)
    (hMap : v+10*(c+b)=2*s+1+n) :
    (v≤2 ∨ 9≤v) ∧
    (((s=6 ∨ s=7 ∨ s=8) ∧ c=0 ∧ b=0 ∧ v=2*s+1+n) ∨
     (s=9 ∧ c=1 ∧ b=0 ∧ n=0 ∧ v=9) ∨
     (s=9 ∧ c=1 ∧ b=1 ∧ n=1 ∧ v=0) ∨
     (s=10 ∧ c=1 ∧ b=1 ∧ v=1+n) ∨
     (s=14 ∧ c=1 ∧ b=1 ∧ v=9+n) ∨
     (s=15 ∧ c=1 ∧ b=1 ∧ v=11+n)) := by
  rcases hS with ⟨_,_,hc,hb,hn,hLow,hUpper,hBack,hBackUpper⟩
  omega

private theorem q15_v_profiles (v c b n : Nat)
    (hValues : v≤2 ∨ 9≤v) (hV : ScalarColumn v 1 c b n) :
    (v≤2 ∧ c=0 ∧ b=0) ∨
    (v=9 ∧ c=1 ∧ n=b) ∨
    (10≤v ∧ c=1 ∧ b=1) := by
  rcases hV with ⟨_,_,hc,hb,hn,hLow,hUpper,hBack,hBackUpper⟩
  omega

private theorem q15_guard_iff (s c t : Nat)
    (hValues : s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=14 ∨ s=15)
    (hc : c≤1) (_ht : t≤1) :
    _root_.Direct196Nongrowth.DoubleLowGuard s (1+c) (1+t) ↔
      (s=9 ∨ s=10 ∨ s=14 ∨ s=15) ∨ (s=6 ∧ 2*c+t≤2) := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard
  omega

/-- Original63 retained; Q_X15 returns seven successor rows and the exact guardY alternative. -/
theorem three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fifteen_next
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
    (((((((((((i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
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
    ((d (i+7)=17) →
    (r (i+7)=8) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) →
    (q (i+8)=15) →
    i+9≤L ∧
    (carry d (i+9)=0 ∧ carry u (i+9)=0 ∧ carry r (i+9)=1 ∧
      carry q (i+9)=1 ∧ carry s (i+9)=1 ∧ carry v (i+9)=1) ∧
    (backCarry d (L+3) (i+9)=1 ∧ backCarry u (L+3) (i+9)=0 ∧
      backCarry r (L+3) (i+9)=1 ∧
      carry u (i+10)=0 ∧ carry r (i+10)=1) ∧
    ((d (i+9)=9 ∧ u (i+9)=9 ∧ r (i+9)=18 ∧ q (i+9)=17 ∧ s (i+9)=14) ∨
     (d (i+9)=9 ∧ u (i+9)=9 ∧ r (i+9)=18 ∧ q (i+9)=18 ∧ s (i+9)=15) ∨
     (d (i+9)=12 ∧ u (i+9)=4 ∧ r (i+9)=9 ∧ q (i+9)=0 ∧ s (i+9)=6) ∨
     (d (i+9)=12 ∧ u (i+9)=5 ∧ r (i+9)=10 ∧ q (i+9)=1 ∧ s (i+9)=7) ∨
     (d (i+9)=12 ∧ u (i+9)=5 ∧ r (i+9)=10 ∧ q (i+9)=2 ∧ s (i+9)=8) ∨
     (d (i+9)=12 ∧ u (i+9)=5 ∧ r (i+9)=11 ∧ q (i+9)=3 ∧ s (i+9)=9) ∨
     (d (i+9)=12 ∧ u (i+9)=5 ∧ r (i+9)=11 ∧ q (i+9)=4 ∧ s (i+9)=10)) ∧
    (carry e (i+9)=1 ∧
      ((d (i+9)=9 ∧ e (i+9)=5 ∧ carry e (i+10)=0 ∧ backCarry e (L+2) (i+9)=0) ∨
       (d (i+9)=9 ∧ e (i+9)=14 ∧ carry e (i+10)=1 ∧ backCarry e (L+2) (i+9)=1) ∨
       (d (i+9)=12 ∧ e (i+9)=8 ∧ carry e (i+10)=0 ∧ backCarry e (L+2) (i+9)=0))) ∧
    ((d (i+9)=9 ∧ carry d (i+10)=0 ∧ backCarry d (L+3) (i+10)=1) ∨
     (d (i+9)=12 ∧ u (i+9)=4 ∧ carry d (i+10)=1 ∧ backCarry d (L+3) (i+10)=0) ∨
     (d (i+9)=12 ∧ u (i+9)=5 ∧ carry d (i+10)=1 ∧ backCarry d (L+3) (i+10)=1)) ∧
    ((q (i+9)≤4 ∧ carry q (i+10)=0 ∧ backCarry q (L+3) (i+9)=0) ∨
     ((q (i+9)=17 ∨ q (i+9)=18) ∧ carry q (i+10)=1 ∧ backCarry q (L+3) (i+9)=1)) ∧
    (v (i+8)=10+backCarry s (L+4) (i+9)) ∧
    (((s (i+9)=6 ∨ s (i+9)=7 ∨ s (i+9)=8) ∧
        carry s (i+10)=0 ∧ backCarry s (L+4) (i+9)=0 ∧
        v (i+9)=2*s (i+9)+1+backCarry s (L+4) (i+10)) ∨
     (s (i+9)=9 ∧ carry s (i+10)=1 ∧ backCarry s (L+4) (i+9)=0 ∧
        backCarry s (L+4) (i+10)=0 ∧ v (i+9)=9) ∨
     (s (i+9)=9 ∧ carry s (i+10)=1 ∧ backCarry s (L+4) (i+9)=1 ∧
        backCarry s (L+4) (i+10)=1 ∧ v (i+9)=0) ∨
     (s (i+9)=10 ∧ carry s (i+10)=1 ∧ backCarry s (L+4) (i+9)=1 ∧
        v (i+9)=1+backCarry s (L+4) (i+10)) ∨
     (s (i+9)=14 ∧ carry s (i+10)=1 ∧ backCarry s (L+4) (i+9)=1 ∧
        v (i+9)=9+backCarry s (L+4) (i+10)) ∨
     (s (i+9)=15 ∧ carry s (i+10)=1 ∧ backCarry s (L+4) (i+9)=1 ∧
        v (i+9)=11+backCarry s (L+4) (i+10))) ∧
    ((v (i+9)≤2 ∧ carry v (i+10)=0 ∧ backCarry v (L+4) (i+9)=0) ∨
     (v (i+9)=9 ∧ carry v (i+10)=1 ∧
       backCarry v (L+4) (i+10)=backCarry v (L+4) (i+9)) ∨
     (10≤v (i+9) ∧ carry v (i+10)=1 ∧ backCarry v (L+4) (i+9)=1)) ∧
    (backCarry d (L+3) (i+10)≤1 ∧ backCarry u (L+3) (i+10)≤1 ∧
      backCarry r (L+3) (i+10)≤1 ∧ backCarry q (L+3) (i+10)≤1 ∧
      backCarry s (L+4) (i+10)≤1 ∧ backCarry v (L+4) (i+10)≤1) ∧
    (e (i+9)+10*carry a (i+10)=a (i+9)+5+backCarry a (L+1) (i+9) ∧
      d (i+9)+10*(carry e (i+10)+1)=e (i+9)+14+backCarry e (L+2) (i+9) ∧
      u (i+9)+10*(carry d (i+10)+1)=2*d (i+9)+backCarry d (L+3) (i+10) ∧
      r (i+9)=2*u (i+9)+backCarry u (L+3) (i+10) ∧
      q (i+9)+10*(carry r (i+10)+1)=2*r (i+9)+1+backCarry r (L+3) (i+10) ∧
      s (i+9)+10*(carry q (i+10)+1)=q (i+9)+16+backCarry q (L+3) (i+9) ∧
      v (i+9)+10*(carry s (i+10)+backCarry s (L+4) (i+9))=
        2*s (i+9)+1+backCarry s (L+4) (i+10)) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+9))
      (carry s (i+9)+backCarry s (L+4) (i+10))
      (carry v (i+9)+backCarry v (L+4) (i+10)) ↔
      (s (i+9)=9 ∨ s (i+9)=10 ∨ s (i+9)=14 ∨ s (i+9)=15) ∨
      (s (i+9)=6 ∧
        2*backCarry s (L+4) (i+10)+backCarry v (L+4) (i+10)≤2))) :=
by
  have hWhole := P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QSeventeenNext.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_seventeen_next
      f a e d L i hf ha he hi hRoom hFG 
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi 
      hDi hSmall hZero u r q s hd hu hr hq hDNG 
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v 
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional 
      hNextGuard hSHOne hSKZero
  refine ⟨hWhole, ?_⟩
  intro hDT hRT hGuardT hQX
  have hBase := hWhole.1
  have hCommon := (((hBase.1.1.2 hDT).2 hRT).2 hGuardT)
  rcases hCommon with
    ⟨hXRoom,_hQT,_hST,_hVT,_hSVBits,hBits,_hDValues,hRows,
      hEAPorts,_hFOffsets,hSVProfiles,hMaps,_hQBound,_hNine⟩
  have hRow := q15_row (d (i+8)) (u (i+8)) (r (i+8))
    (q (i+8)) (s (i+8)) hRows hQX
  rcases q15_indices L i hXRoom with
    ⟨hX3,hYRoom,hYPos,hY1,hY2,hY3,hY4,hYPred⟩
  have hUpstream := hBase.1.1.1.2 hDT
  have hBEX : backCarry e (L+2) (i+8)=1 :=
    hUpstream.2.2.2.1.2.2.2
  have hECase : e (i+8)=13 ∧ carry e (i+9)=1 := by
    rcases hEAPorts with hNine | hSmall
    · exact False.elim ((hBase.1.2 hDT hRT hGuardT).1 hNine.1)
    · rcases hSmall with ⟨_,hEX,hLEY,_⟩
      exact ⟨by simpa only [hRow.1] using hEX,hLEY⟩
  have hDX : ScalarColumn 3 1 (carry d (i+9)) 0
      (backCarry d (L+3) (i+9)) := by
    simpa only [ScalarColumn,hRow.1,hBits.1,hBits.2.2.2.2.1,Nat.add_assoc] using
      column_constraints d (L+3) (i+8) hd hX3
  have hUX : ScalarColumn 8 1 (carry u (i+9)) 0
      (backCarry u (L+3) (i+9)) := by
    simpa only [ScalarColumn,hRow.2.1,hBits.2.1,hBits.2.2.2.2.2.1,Nat.add_assoc] using
      column_constraints u (L+3) (i+8) hu hX3
  have hRX : ScalarColumn 17 0 (carry r (i+9)) 1
      (backCarry r (L+3) (i+9)) := by
    simpa only [ScalarColumn,hRow.2.2.1,hBits.2.2.1,hBits.2.2.2.2.2.2,Nat.add_assoc] using
      column_constraints r (L+3) (i+8) hr hX3
  have hQXc : ScalarColumn 15 1 (carry q (i+9))
      (backCarry q (L+3) (i+8)) (backCarry q (L+3) (i+9)) := by
    simpa only [ScalarColumn,hQX,hBits.2.2.2.1,Nat.add_assoc] using
      column_constraints q (L+3) (i+8) hq hX3
  have hDPorts := q17_d_ports (carry d (i+9)) (backCarry d (L+3) (i+9)) hDX
    (by simpa only [hRow.1,hRow.2.1] using hMaps.1)
  have hUPorts := q15_u_x_ports (carry u (i+9)) (backCarry u (L+3) (i+9)) hUX
    (by simpa only [hRow.2.1,hRow.2.2.1] using hMaps.2.1)
  have hRPorts := q15_r_x_ports (carry r (i+9)) (backCarry r (L+3) (i+9)) hRX
    (by simpa only [hQX,hRow.2.2.1] using hMaps.2.2.1)
  have hQPorts := q15_q_x_ports (carry q (i+9)) (backCarry q (L+3) (i+8))
    (backCarry q (L+3) (i+9)) hQXc
    (by simpa only [hQX,hRow.2.2.2] using hMaps.2.2.2.1)
  have hEc := column_constraints e (L+2) (i+9) he hY2
  have hEMap : d (i+9)+10*(carry e (i+10)+1)=
      e (i+9)+14+backCarry e (L+2) (i+9) := by
    have h := growing_balance e (L+2) (i+9) he hYPos hY2 hEG
    rw [hED (i+9) hY2] at h
    simpa only [hYPred,hECase.1,hECase.2,hBEX,Nat.add_assoc] using h
  have hDCap : d (i+9)≤13 :=
    q17_d_upper (d (i+9)) (e (i+9)) (carry e (i+10)) (backCarry e (L+2) (i+9))
      hEc.2.2.2.1
      (by simpa only [hECase.2,Nat.add_assoc] using hEc.2.2.2.2.2.2.1)
      hEMap
  have hDc := column_constraints d (L+3) (i+9) hd hY3
  have hUc := column_constraints u (L+3) (i+9) hu hY3
  have hRc := column_constraints r (L+3) (i+9) hr hY3
  have hQc := column_constraints q (L+3) (i+9) hq hY3
  have hSc := column_constraints s (L+4) (i+9) hs hY4
  have hVc := column_constraints v (L+4) (i+9) hv hY4
  have hAc := column_constraints a (L+1) (i+9) ha hY1
  have hAPhase :
      (a (i+8)=5 ∧ carry a (i+9)=0 ∧ backCarry a (L+1) (i+8)=0) ∨
      (a (i+8)=14 ∧ carry a (i+9)=1 ∧ backCarry a (L+1) (i+8)=1) := by
    rcases hEAPorts with hNine | hSmall
    · exact False.elim ((hBase.1.2 hDT hRT hGuardT).1 hNine.1)
    · rcases hSmall with ⟨_,_,_,hA⟩
      rcases hA with hLow | hHigh
      · exact Or.inl ⟨q15_a_five (a (i+8))
          (by simpa only [hECase.1] using hLow.1),hLow.2.1,hLow.2.2⟩
      · exact Or.inr ⟨by simpa only [hECase.1] using hHigh.1,
          hHigh.2.1,hHigh.2.2⟩
  have hAMap : e (i+9)+10*carry a (i+10)=
      a (i+9)+5+backCarry a (L+1) (i+9) := by
    have h := growing_balance a (L+1) (i+9) ha hYPos hY1 hAG
    rw [hAE (i+9) hY1] at h
    rcases hAPhase with hLow | hHigh
    · simpa only [hYPred,hLow.1,hLow.2.1,hLow.2.2,
        Nat.add_zero,Nat.add_assoc] using h
    · exact q15_a_high_normalize (e (i+9)) (a (i+9))
        (carry a (i+10)) (backCarry a (L+1) (i+9))
        (by simpa only [hYPred,hHigh.1,hHigh.2.1,hHigh.2.2,Nat.add_assoc] using h)
  have hECap : e (i+9)≤15 :=
    q15_e_upper (e (i+9)) (a (i+9)) (carry a (i+10))
      (backCarry a (L+1) (i+9)) (carry a (i+9))
      hAc.2.2.2.1
      (by simpa only [Nat.add_assoc] using hAc.2.2.2.2.2.2.1)
      hAMap
  have hUYPorts := q15_u_y_ports (u (i+9)) (carry u (i+10))
    (backCarry u (L+3) (i+10))
    (by simpa only [ScalarColumn,hUPorts.1,hUPorts.2,Nat.add_assoc] using hUc)
  have hRLower : 9≤r (i+9) :=
    small_reflected_one_lower (r (i+9)) (backCarry r (L+3) (i+10))
      (by simpa only [Nat.add_assoc] using hRc.2.2.2.2.1)
      (by simpa only [hRPorts.2,Nat.mul_one,Nat.add_assoc] using
        hRc.2.2.2.2.2.2.2.1)
  have hUMap : r (i+9)=2*u (i+9)+backCarry u (L+3) (i+10) := by
    have h := nongrowing_balance u (L+3) (i+9) hu hY3 hUNG
    rw [hUR (i+9) hY3] at h
    simpa only [hUPorts.1,hUPorts.2,hUYPorts.1,
      Nat.add_zero,Nat.zero_add,Nat.mul_zero,Nat.add_assoc] using h
  have hULower : 4≤u (i+9) :=
    q15_u_lower (u (i+9)) (r (i+9)) (backCarry u (L+3) (i+10))
      (by simpa only [Nat.add_assoc] using hUc.2.2.2.2.1) hRLower hUMap
  have hDMap : u (i+9)+10*(carry d (i+10)+1)=
      2*d (i+9)+backCarry d (L+3) (i+10) := by
    have h := nongrowing_balance d (L+3) (i+9) hd hY3 hDNG
    rw [hDU (i+9) hY3] at h
    simpa only [hDPorts.1,hDPorts.2,Nat.add_zero,Nat.add_assoc] using h
  have hDUPre := q15_du_pre (d (i+9)) (u (i+9))
    (carry d (i+10)) (backCarry d (L+3) (i+10))
    (by simpa only [ScalarColumn,hDPorts.1,hDPorts.2,Nat.add_assoc] using hDc)
    hDCap hULower hDMap
  have hDE := q15_de_profiles (d (i+9)) (e (i+9)) (carry e (i+10))
    (backCarry e (L+2) (i+9)) (backCarry e (L+2) (i+10))
    hDUPre.1 hECap
    (by simpa only [ScalarColumn,hECase.2,Nat.add_assoc] using hEc)
    hEMap
  have hDU := q15_du_final (d (i+9)) (u (i+9))
    (carry d (i+10)) (backCarry d (L+3) (i+10)) hDE.1 hDUPre.2
  have hUValues := q15_u_values (d (i+9)) (u (i+9)) hDU.1
  have hUR := q15_ur_cases (u (i+9)) (r (i+9))
    (backCarry u (L+3) (i+10)) hUValues
    (by simpa only [ScalarColumn,hUPorts.1,hUPorts.2,hUYPorts.1,Nat.add_assoc] using hUc)
    hRLower hUMap
  have hRValues := q15_r_values (u (i+9)) (r (i+9)) hUR
  have hRMap : q (i+9)+10*(carry r (i+10)+1)=
      2*r (i+9)+1+backCarry r (L+3) (i+10) := by
    have h := nongrowing_balance r (L+3) (i+9) hr hY3 hRNG
    rw [hRQ (i+9) hY3] at h
    simpa only [hRPorts.1,hRPorts.2,Nat.add_assoc] using h
  have hRQ := q15_rq_cases (r (i+9)) (q (i+9))
    (carry r (i+10)) (backCarry r (L+3) (i+10)) hRValues
    (by simpa only [ScalarColumn,hRPorts.1,hRPorts.2,Nat.add_assoc] using hRc)
    hRMap
  have hQValues := q15_q_values (r (i+9)) (q (i+9)) hRQ.2
  have hQMap : s (i+9)+10*(carry q (i+10)+1)=
      q (i+9)+16+backCarry q (L+3) (i+9) := by
    have h := growing_balance q (L+3) (i+9) hq hYPos hY3 hQG
    rw [hQS (i+9) hY3] at h
    simpa only [hYPred,hQX,hQPorts.1,hQPorts.2,Nat.add_assoc] using h
  have hQS := q15_qs_cases (q (i+9)) (s (i+9))
    (carry q (i+10)) (backCarry q (L+3) (i+9)) (backCarry q (L+3) (i+10))
    hQValues
    (by simpa only [ScalarColumn,hQPorts.1,Nat.add_assoc] using hQc)
    hQMap
  have hRowsY := q15_correlated_rows (d (i+9)) (u (i+9))
    (r (i+9)) (q (i+9)) (s (i+9)) hDU.1 hUR hRQ.2 hQS.1
  have hFifteen := q15_fifteen_phase (s (i+8)) hRow.2.2.2
  have hSVInput : v (i+8)=10+backCarry s (L+4) (i+9) ∧
      carry s (i+9)=1 ∧ carry v (i+9)=1 := by
    rcases hSVProfiles with hNine | hFourteen | hFifteenRow | hSixteen | hSeventeen
    · exact False.elim (hFifteen.1 hNine.1)
    · exact False.elim (hFifteen.2.1 hFourteen.1)
    · exact hFifteenRow.2
    · exact False.elim (hFifteen.2.2.1 hSixteen.1)
    · exact False.elim (hFifteen.2.2.2 hSeventeen.1)
  have hVMap : v (i+9)+10*(carry s (i+10)+backCarry s (L+4) (i+9))=
      2*s (i+9)+1+backCarry s (L+4) (i+10) := by
    have h := nongrowing_balance s (L+4) (i+9) hs hY4 hSNG
    rw [hSV (i+9) hY4] at h
    simpa only [hSVInput.2.1,Nat.add_assoc] using h
  have hSVY := q15_sv_profiles (s (i+9)) (v (i+9)) (carry s (i+10))
    (backCarry s (L+4) (i+9)) (backCarry s (L+4) (i+10)) hRowsY.2
    (by simpa only [ScalarColumn,hSVInput.2.1,Nat.add_assoc] using hSc)
    hVMap
  have hVY := q15_v_profiles (v (i+9)) (carry v (i+10))
    (backCarry v (L+4) (i+9)) (backCarry v (L+4) (i+10)) hSVY.1
    (by simpa only [ScalarColumn,hSVInput.2.2,Nat.add_assoc] using hVc)
  have hGuard :
      _root_.Direct196Nongrowth.DoubleLowGuard (s (i+9))
        (carry s (i+9)+backCarry s (L+4) (i+10))
        (carry v (i+9)+backCarry v (L+4) (i+10)) ↔
      (s (i+9)=9 ∨ s (i+9)=10 ∨ s (i+9)=14 ∨ s (i+9)=15) ∨
      (s (i+9)=6 ∧
        2*backCarry s (L+4) (i+10)+backCarry v (L+4) (i+10)≤2) := by
    simpa only [hSVInput.2.1,hSVInput.2.2] using
      q15_guard_iff (s (i+9)) (backCarry s (L+4) (i+10))
        (backCarry v (L+4) (i+10)) hRowsY.2
        (by simpa only [Nat.add_assoc] using hSc.2.2.2.2.1)
        (by simpa only [Nat.add_assoc] using hVc.2.2.2.2.1)
  exact ⟨hYRoom,
    ⟨hDPorts.1,hUPorts.1,hRPorts.1,hQPorts.1,hSVInput.2.1,hSVInput.2.2⟩,
    ⟨hDPorts.2,hUPorts.2,hRPorts.2,hUYPorts.1,hRQ.1⟩,
    hRowsY.1,⟨hECase.2,hDE.2⟩,hDU.2,hQS.2,hSVInput.1,hSVY.2,hVY,
    ⟨by simpa only [Nat.add_assoc] using hDc.2.2.2.2.1,
     by simpa only [Nat.add_assoc] using hUc.2.2.2.2.1,
     by simpa only [Nat.add_assoc] using hRc.2.2.2.2.1,
     by simpa only [Nat.add_assoc] using hQc.2.2.2.2.1,
     by simpa only [Nat.add_assoc] using hSc.2.2.2.2.1,
     by simpa only [Nat.add_assoc] using hVc.2.2.2.2.1⟩,
    ⟨hAMap,hEMap,hDMap,hUMap,hRMap,hQMap,hVMap⟩,hGuard⟩

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFifteenNext
