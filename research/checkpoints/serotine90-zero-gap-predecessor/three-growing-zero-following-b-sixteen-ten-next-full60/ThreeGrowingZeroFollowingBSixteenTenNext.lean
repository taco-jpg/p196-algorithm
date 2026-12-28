import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenNext

/-!
SOURCE_ONLY_UNCOMPILED. Exact corrected original59 plus Q_(i+3)=10.
The entire parent conclusion remains literal, including both F phases and
the conditional strict K-room. H=i+4 and K=i+5 retain their exact widths.
SAME D/U/R columns force U_H9, R_H0 and Q_H=backR_K in {0,1};
S_H=Q_H+1, V_T1 and V_H=2*S_H+1+backS_K follow from the SAME S/V columns.
The named guard at H is equivalent to Q_H0, S_H1 and backR_K0.
The next Q/S/V reflected bits remain free and explicitly bounded.
No new guard or room premise, no native/finite/accepted-proof replay.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenTenNext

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

private theorem q10_indices (L i : Nat) (h : i+4<L) :
    i+3<L+4 ∧ i+4<L+1 ∧ i+4<L+2 ∧ i+4<L+3 ∧ i+4<L+4 := by
  omega

private theorem small_nine_zero_ports (c n : Nat)
    (hCol : ScalarColumn 9 1 c 0 n) : c=1 ∧ n=0 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_u_nine (u : Nat) (h : u+10=19) : u=9 := by
  omega

private theorem small_nine_one_ports (c n : Nat)
    (hCol : ScalarColumn 9 1 c 1 n) : c=1 ∧ n=1 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_r_zero (r : Nat) (h : r+20=20) : r=0 := by
  omega

private theorem small_zero_low (c n : Nat)
    (hCol : ScalarColumn 0 0 c 0 n) : c=0 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_bit_choice (x : Nat) (hx : x≤1) : x=0 ∨ x=1 := by
  omega

private theorem small_q_zero_one_ports (q c b n : Nat)
    (hCol : ScalarColumn q 1 c b n) (hq : q=0 ∨ q=1) :
    c=0 ∧ b=0 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_s_choice (s q : Nat)
    (hq : q=0 ∨ q=1) (h : s=q+1) : s=1 ∨ s=2 := by
  omega

private theorem small_s_ports (s c b n : Nat)
    (hCol : ScalarColumn s 1 c b n) (hs : s=1 ∨ s=2) :
    c=0 ∧ b=0 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_ten_back (b : Nat)
    (hCol : ScalarColumn 10 1 1 b 0) : b=1 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_v_t_one (v : Nat) (h : v+20=21) : v=1 := by
  omega

private theorem small_v_one_ports (l c b n : Nat)
    (hCol : ScalarColumn 1 l c b n) : c=0 ∧ b=0 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_v_h_bounds (v s n : Nat)
    (hs : s=1 ∨ s=2) (hn : n≤1) (h : v=2*s+1+n) :
    3≤v ∧ v≤6 := by
  omega

private theorem small_v_h_ports (v c b n : Nat)
    (hCol : ScalarColumn v 0 c b n) (hv : 3≤v ∧ v≤6) :
    c=0 ∧ b=0 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_high_ports (x l c b n : Nat)
    (hCol : ScalarColumn x l c b n) (hx : 10≤x) :
    c=1 ∧ b=1 := by
  rcases hCol with ⟨hX,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_fourteen (f : Nat)
    (h : f+7=14 ∨ f=14+2) : f=7 ∨ f=16 := by
  omega

private theorem small_s_zero_iff (s q : Nat) (h : s=q+1) :
    (q=0 ↔ s=1) := by
  omega

private theorem small_guard_one (b c : Nat)
    (hb : b≤1) (hc : c≤1) :
    _root_.Direct196Nongrowth.DoubleLowGuard 1 (1+b) c := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard
  omega

private theorem small_guard_two_false (b c : Nat)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard 2 (1+b) c) : False := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  omega

theorem three_growing_zero_following_b_sixteen_ten_next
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
    (hQAtT : q (i+3)=10) :
    ((a (i+3)=d (i+3) ∧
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
    (d (i+4)=9 ∧ e (i+4)=12 ∧ a (i+4)=14 ∧
      (f (i+4)=7 ∨ f (i+4)=16) ∧ u (i+4)=9 ∧ r (i+4)=0) ∧
    (q (i+4)=backCarry r (L+3) (i+5) ∧
      (q (i+4)=0 ∨ q (i+4)=1) ∧ s (i+4)=q (i+4)+1 ∧
      (s (i+4)=1 ∨ s (i+4)=2)) ∧
    (v (i+3)=1 ∧ v (i+4)=2*s (i+4)+1+backCarry s (L+4) (i+5) ∧
      3≤v (i+4) ∧ v (i+4)≤6) ∧
    (carry a (i+5)=1 ∧ carry e (i+5)=1 ∧ carry d (i+5)=1 ∧
      carry u (i+5)=1 ∧ carry r (i+5)=0 ∧ carry q (i+5)=0 ∧
      carry s (i+5)=0 ∧ carry v (i+5)=0) ∧
    (backCarry a (L+1) (i+4)=1 ∧ backCarry e (L+2) (i+4)=1 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧ backCarry q (L+3) (i+4)=0 ∧
      backCarry s (L+4) (i+4)=0 ∧ backCarry v (L+4) (i+4)=0) ∧
    (carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=0 ∧
      backCarry s (L+4) (i+3)=1 ∧ backCarry d (L+3) (i+5)=0 ∧
      backCarry u (L+3) (i+5)=1) ∧
    (backCarry q (L+3) (i+5)≤1 ∧ backCarry s (L+4) (i+5)≤1 ∧
      backCarry v (L+4) (i+5)≤1) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) ↔ q (i+4)=0) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) ↔ s (i+4)=1) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) ↔ backCarry r (L+3) (i+5)=0) := by
  have hWhole :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenNext.three_growing_zero_following_b_sixteen_next
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSixteen
  have hParent := hWhole
  rcases hParent with ⟨hB,hHR,hATET,hFT,hAH,hFH,hLow,hRows,hQMapH⟩
  rcases hLow with ⟨hLAH,hLEH,hLDH,hLUH,hLRH,hLQH,hLSH⟩
  have hTen :
      s (i+3)=10 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧ d (i+4)=9 ∧ e (i+4)=12 ∧
      s (i+4)=q (i+4)+1 := by
    rcases hRows with h10 | h11 | h14 | h15
    · rcases h10 with ⟨hUT,hRT,hQT,hST,hBDH,hBUH,hBRH,hDH,hEH,hUC,hRB,hQB,hSRel⟩
      exact ⟨hST,hBDH,hBUH,hBRH,hDH,hEH,hSRel⟩
    · exact False.elim ((by decide : (11 : Nat)≠10) (h11.2.2.1.symm.trans hQAtT))
    · exact False.elim ((by decide : (14 : Nat)≠10) (h14.2.2.1.symm.trans hQAtT))
    · exact False.elim ((by decide : (15 : Nat)≠10) (h15.2.2.1.symm.trans hQAtT))
  rcases hTen with ⟨hST,hBDH,hBUH,hBRH,hDH,hEH,hSRel⟩
  have hLST : carry s (i+3)=1 := hB.2.2.1.2.1
  rcases q10_indices L i hHR with ⟨hTSR,hAHR,hEHR,hDHR,hSHR⟩
  have hDcH : ScalarColumn 9 1 (carry d (i+5)) 0
      (backCarry d (L+3) (i+5)) := by
    simpa only [hDH,hLDH,hBDH,Nat.add_assoc] using
      column_constraints d (L+3) (i+4) hd hDHR
  rcases small_nine_zero_ports (carry d (i+5))
    (backCarry d (L+3) (i+5)) hDcH with ⟨hLDK,hBDK⟩
  have hDMapH : u (i+4)+10=19 := by
    have h := nongrowing_balance d (L+3) (i+4) hd hDHR hDNG
    rw [hDU (i+4) hDHR] at h
    simpa only [hDH,hLDH,hBDH,hLDK,hBDK,Nat.add_zero,Nat.zero_add,
      Nat.mul_zero,Nat.add_assoc] using h
  have hUH : u (i+4)=9 := small_u_nine (u (i+4)) hDMapH
  have hUcH : ScalarColumn 9 1 (carry u (i+5)) 1
      (backCarry u (L+3) (i+5)) := by
    simpa only [hUH,hLUH,hBUH,Nat.add_assoc] using
      column_constraints u (L+3) (i+4) hu hDHR
  rcases small_nine_one_ports (carry u (i+5))
    (backCarry u (L+3) (i+5)) hUcH with ⟨hLUK,hBUK⟩
  have hUMapH : r (i+4)+20=20 := by
    have h := nongrowing_balance u (L+3) (i+4) hu hDHR hUNG
    rw [hUR (i+4) hDHR] at h
    simpa only [hUH,hLUH,hBUH,hLUK,hBUK,Nat.add_assoc] using h
  have hRH : r (i+4)=0 := small_r_zero (r (i+4)) hUMapH
  have hRcH : ScalarColumn 0 0 (carry r (i+5)) 0
      (backCarry r (L+3) (i+5)) := by
    simpa only [hRH,hLRH,hBRH,Nat.add_assoc] using
      column_constraints r (L+3) (i+4) hr hDHR
  have hLRK : carry r (i+5)=0 :=
    small_zero_low (carry r (i+5)) (backCarry r (L+3) (i+5)) hRcH
  have hQBack : q (i+4)=backCarry r (L+3) (i+5) := by
    have h := nongrowing_balance r (L+3) (i+4) hr hDHR hRNG
    rw [hRQ (i+4) hDHR] at h
    simpa only [hRH,hLRH,hBRH,hLRK,Nat.add_zero,Nat.zero_add,
      Nat.mul_zero,Nat.add_assoc] using h
  have hBRKBound := back_bit r (L+3) (i+5) hr
  have hQChoice : q (i+4)=0 ∨ q (i+4)=1 := by
    simpa only [hQBack] using
      small_bit_choice (backCarry r (L+3) (i+5)) hBRKBound
  have hQcH : ScalarColumn (q (i+4)) 1 (carry q (i+5))
      (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5)) := by
    simpa only [hLQH,Nat.add_assoc] using
      column_constraints q (L+3) (i+4) hq hDHR
  rcases small_q_zero_one_ports (q (i+4)) (carry q (i+5))
    (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5)) hQcH hQChoice
    with ⟨hLQK,hBQH⟩
  have hSChoice : s (i+4)=1 ∨ s (i+4)=2 :=
    small_s_choice (s (i+4)) (q (i+4)) hQChoice hSRel
  have hScH : ScalarColumn (s (i+4)) 1 (carry s (i+5))
      (backCarry s (L+4) (i+4)) (backCarry s (L+4) (i+5)) := by
    simpa only [hLSH,Nat.add_assoc] using
      column_constraints s (L+4) (i+4) hs hSHR
  rcases small_s_ports (s (i+4)) (carry s (i+5))
    (backCarry s (L+4) (i+4)) (backCarry s (L+4) (i+5)) hScH hSChoice
    with ⟨hLSK,hBSH⟩
  have hScT : ScalarColumn 10 1 1 (backCarry s (L+4) (i+3)) 0 := by
    simpa only [hST,hLST,hLSH,hBSH,Nat.add_assoc] using
      column_constraints s (L+4) (i+3) hs hTSR
  have hBST : backCarry s (L+4) (i+3)=1 :=
    small_ten_back (backCarry s (L+4) (i+3)) hScT
  have hSMapT : v (i+3)+20=21 := by
    have h := nongrowing_balance s (L+4) (i+3) hs hTSR hSNG
    rw [hSV (i+3) hTSR] at h
    simpa only [hST,hLST,hLSH,hBST,hBSH,Nat.add_zero,Nat.add_assoc] using h
  have hVT : v (i+3)=1 := small_v_t_one (v (i+3)) hSMapT
  have hVcT : ScalarColumn 1 (carry v (i+3)) (carry v (i+4))
      (backCarry v (L+4) (i+3)) (backCarry v (L+4) (i+4)) := by
    simpa only [hVT,Nat.add_assoc] using
      column_constraints v (L+4) (i+3) hv hTSR
  rcases small_v_one_ports (carry v (i+3)) (carry v (i+4))
    (backCarry v (L+4) (i+3)) (backCarry v (L+4) (i+4)) hVcT
    with ⟨hLVH,hBVT⟩
  have hVMapH : v (i+4)=2*s (i+4)+1+backCarry s (L+4) (i+5) := by
    have h := nongrowing_balance s (L+4) (i+4) hs hSHR hSNG
    rw [hSV (i+4) hSHR] at h
    simpa only [hLSH,hLSK,hBSH,Nat.add_zero,Nat.zero_add,
      Nat.mul_zero,Nat.add_assoc] using h
  have hBSKBound := back_bit s (L+4) (i+5) hs
  have hBQKBound := back_bit q (L+3) (i+5) hq
  have hBVKBound := back_bit v (L+4) (i+5) hv
  have hVBounds : 3≤v (i+4) ∧ v (i+4)≤6 :=
    small_v_h_bounds (v (i+4)) (s (i+4)) (backCarry s (L+4) (i+5))
      hSChoice hBSKBound hVMapH
  have hVcH : ScalarColumn (v (i+4)) 0 (carry v (i+5))
      (backCarry v (L+4) (i+4)) (backCarry v (L+4) (i+5)) := by
    simpa only [hLVH,Nat.add_assoc] using
      column_constraints v (L+4) (i+4) hv hSHR
  rcases small_v_h_ports (v (i+4)) (carry v (i+5))
    (backCarry v (L+4) (i+4)) (backCarry v (L+4) (i+5)) hVcH hVBounds
    with ⟨hLVK,hBVH⟩
  have hAH14 : a (i+4)=14 := by
    simpa only [hEH] using hAH
  have hFHChoice : f (i+4)=7 ∨ f (i+4)=16 :=
    small_f_fourteen (f (i+4)) (by
      rcases hFH with h7 | h16
      · exact Or.inl (by simpa only [hAH14] using h7.1)
      · exact Or.inr (by simpa only [hAH14] using h16.1))
  have hAcH : ScalarColumn 14 1 (carry a (i+5))
      (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5)) := by
    simpa only [hAH14,hLAH,Nat.add_assoc] using
      column_constraints a (L+1) (i+4) ha hAHR
  rcases small_high_ports 14 1 (carry a (i+5))
    (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
    hAcH (by decide : 10≤(14 : Nat)) with ⟨hLAK,hBAH⟩
  have hEcH : ScalarColumn 12 0 (carry e (i+5))
      (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5)) := by
    simpa only [hEH,hLEH,Nat.add_assoc] using
      column_constraints e (L+2) (i+4) he hEHR
  rcases small_high_ports 12 0 (carry e (i+5))
    (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
    hEcH (by decide : 10≤(12 : Nat)) with ⟨hLEK,hBEH⟩
  have hGuardQ :
      _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) ↔ q (i+4)=0 := by
    constructor
    · intro hGuard
      rcases hQChoice with h0 | h1
      · exact h0
      · have hS2 : s (i+4)=2 := by
          simpa only [h1] using hSRel
        exact False.elim (small_guard_two_false
          (backCarry s (L+4) (i+5)) (backCarry v (L+4) (i+5)) (by
            simpa only [hS2,hLSH,hLVH,Nat.zero_add] using hGuard))
    · intro h0
      have hS1 : s (i+4)=1 := by
        simpa only [h0] using hSRel
      have hGuard := small_guard_one (backCarry s (L+4) (i+5))
        (backCarry v (L+4) (i+5)) hBSKBound hBVKBound
      simpa only [hS1,hLSH,hLVH,Nat.zero_add] using hGuard
  have hQSZero : q (i+4)=0 ↔ s (i+4)=1 :=
    small_s_zero_iff (s (i+4)) (q (i+4)) hSRel
  have hQRZero : q (i+4)=0 ↔ backCarry r (L+3) (i+5)=0 := by
    constructor
    · intro h0
      exact hQBack.symm.trans h0
    · intro h0
      exact hQBack.trans h0
  exact ⟨hWhole,
    ⟨hDH,hEH,hAH14,hFHChoice,hUH,hRH⟩,
    ⟨hQBack,hQChoice,hSRel,hSChoice⟩,
    ⟨hVT,hVMapH,hVBounds.1,hVBounds.2⟩,
    ⟨hLAK,hLEK,hLDK,hLUK,hLRK,hLQK,hLSK,hLVK⟩,
    ⟨hBAH,hBEH,hBDH,hBUH,hBRH,hBQH,hBSH,hBVH⟩,
    ⟨hLVH,hBVT,hBST,hBDK,hBUK⟩,
    ⟨hBQKBound,hBSKBound,hBVKBound⟩,
    hGuardQ,hGuardQ.trans hQSZero,hGuardQ.trans hQRZero⟩

#print axioms P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenTenNext.three_growing_zero_following_b_sixteen_ten_next

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenTenNext
