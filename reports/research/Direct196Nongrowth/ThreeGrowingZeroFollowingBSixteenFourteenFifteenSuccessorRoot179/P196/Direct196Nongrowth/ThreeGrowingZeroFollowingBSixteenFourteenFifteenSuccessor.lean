import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenNineExclusion

/-!
SOURCE_ONLY_UNCOMPILED. Original60 and the entire no-nine result are retained.
D_H15 is a returned condition. The following A carry window forces E_K>=1,
then reflected D_K1, U_H12, Q_H10..13 and S_H+4=Q_H.
Only inherited H<L is used; K=L is preserved. A following-H guard is an
explicit returned refinement, never a new caller premise. No global claim.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFifteenSuccessor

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

private theorem small_nine_zero_low (c b n : Nat)
    (hCol : ScalarColumn 9 0 c b n) : c=0 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_u_low_one (u c b n : Nat)
    (hCol : ScalarColumn u 1 c b n) (hu : 9≤u) : c=1 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_r_low_zero (r c b n : Nat)
    (hCol : ScalarColumn r 0 c b n) (hr : r≤8) : c=0 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_high_d_low (d c b : Nat)
    (_hCol : ScalarColumn d 1 c 1 b)
    (_hD : d=14 ∨ d=15 ∨ d=16) : c=1 := by
  rcases _hCol with ⟨_hx,_hl,_hc,_hr,_hb,_hLo,_hUp,_hBL,_hBU⟩
  omega

private theorem small_e_back_zero (b p : Nat)
    (_hB : b≤1) (_hEq : 15+10*p=15+b) : b=0 := by
  omega

private theorem small_next_back_zero (b : Nat)
    (_h : 9+b≤9) : b=0 := by
  omega

private theorem small_zero_back_bound (x b : Nat)
    (_h : x+b≤9) : x≤9 := by
  omega

private theorem small_small_zero_low (x c : Nat)
    (_hX : x≤9) (_hLow : 10*c≤x) : c=0 := by
  omega

private theorem fifteen_indices (L i : Nat) (h : i+4<L) :
    0<i+4 ∧ 0<i+5 ∧ i+4<L+1 ∧ i+4<L+2 ∧ i+4<L+3 ∧
    i+5<L+1 ∧ i+5<L+2 ∧ i+5<L+3 ∧
    i+4-1=i+3 ∧ i+5-1=i+4 := by
  omega

private theorem small_eleven_ports (c b n : Nat)
    (h : ScalarColumn 11 1 c b n) : c=1 ∧ b=1 := by
  rcases h with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_positive_following_e (e a c b : Nat)
    (hLow : 10*c≤a+1)
    (hMap : e+10*(c+1)=a+11+1+b) : 1≤e := by
  omega

private theorem small_following_d_bounds (d e : Nat)
    (hLo : 1≤e) (hHi : e≤9) (hMap : d=e+9) : 10≤d ∧ d≤18 := by
  omega

private theorem small_reflected_high (x b n : Nat)
    (hb : b≤1) (hx : 10≤x) (hUpper : x+n≤10*b+9) : b=1 := by
  omega

private theorem small_fifteen_twelve (d u b : Nat)
    (hD : d=15) (hB : b=1)
    (hMap : u+20=2*d+1+b) : u=12 := by
  omega

private theorem small_twelve_r (r u b : Nat)
    (hU : u=12) (hB : b≤1)
    (hMap : r+20=2*u+1+b) : r=5 ∨ r=6 := by
  omega

private theorem small_q_ten_thirteen (q r b : Nat)
    (hR : r=5 ∨ r=6) (hB : b≤1)
    (hMap : q=2*r+b) : 10≤q ∧ q≤13 := by
  omega

private theorem small_shift_four (s q : Nat)
    (hMap : s+20=q+16) : s+4=q := by
  omega

private theorem small_s_six_nine (s q : Nat)
    (hLo : 10≤q) (hHi : q≤13) (hMap : s+4=q) : 6≤s ∧ s≤9 := by
  omega

private theorem small_guard_six_nine (s b t : Nat)
    (hLo : 6≤s) (hHi : s≤9)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard s (1+b) t) :
    s=6 ∨ s=9 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  omega

private theorem small_guard_correlated (s q : Nat)
    (hMap : s+4=q) (hS : s=6 ∨ s=9) :
    (q=10 ∧ s=6) ∨ (q=13 ∧ s=9) := by
  omega

theorem three_growing_zero_following_b_sixteen_fourteen_fifteen_successor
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
    (d (i+4)=15 →
      e (i+4)=9 ∧ a (i+4)=11 ∧
      backCarry d (L+3) (i+5)=1 ∧ u (i+4)=12 ∧
      (r (i+4)=5 ∨ r (i+4)=6) ∧
      10≤q (i+4) ∧ q (i+4)≤13 ∧ s (i+4)+4=q (i+4) ∧
      6≤s (i+4) ∧ s (i+4)≤9 ∧
      carry a (i+5)=1 ∧ backCarry a (L+1) (i+4)=1 ∧
      carry e (i+5)=0 ∧ backCarry e (L+2) (i+4)=0 ∧
      backCarry e (L+2) (i+5)=0 ∧
      1≤e (i+5) ∧ e (i+5)≤9 ∧ d (i+5)=e (i+5)+9 ∧
      10≤d (i+5) ∧ d (i+5)≤18 ∧
      (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
        (carry s (i+4)+backCarry s (L+4) (i+5))
        (carry v (i+4)+backCarry v (L+4) (i+5)) →
        (q (i+4)=10 ∧ s (i+4)=6) ∨ (q (i+4)=13 ∧ s (i+4)=9))) := by
  have hWhole :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenNineExclusion.three_growing_zero_following_b_sixteen_fourteen_not_nine
      f a e d L i hf ha he hi
      hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev
      hFLow hALow hELow hFi hDi hSmall hZero u r q
      s hd hu hr hq hDNG hUNG hRNG hQG hDU
      hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv
      hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSixteen hQAtT
  refine ⟨hWhole,?_⟩
  intro hDH
  have hProjection := hWhole.1
  rcases hProjection with
    ⟨hBase,_hNoBackSixteen,_hUUpper,hRUpper,_hQUpper,_hSUpper⟩
  rcases hBase with
    ⟨_hOld,hHRoom,hATET,_hFT,hAH,_hFH,hLow,hRows,hQMapH⟩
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
  have hDValues : d (i+4)=14 ∨ d (i+4)=15 ∨ d (i+4)=16 := by
    rcases hDE with hFourteen | hHigh
    · exact Or.inl hFourteen.1
    · exact Or.inr hHigh.1
  rcases fifteen_indices L i hHRoom with
    ⟨hHPos,hKPos,hAHR,hEHR,hDHR,hAKR,hEKR,hDKR,hHPrev,hKPrev⟩
  have hDcH : ScalarColumn (d (i+4)) 1 (carry d (i+5))
      1 (backCarry d (L+3) (i+5)) := by
    simpa only [hLDH,hBDH,Nat.add_assoc] using
      column_constraints d (L+3) (i+4) hd hDHR
  have hUcH : ScalarColumn (u (i+4)) 1 (carry u (i+5))
      1 (backCarry u (L+3) (i+5)) := by
    simpa only [hLUH,hBUH,Nat.add_assoc] using
      column_constraints u (L+3) (i+4) hu hDHR
  have hRcH : ScalarColumn (r (i+4)) 0 (carry r (i+5))
      0 (backCarry r (L+3) (i+5)) := by
    simpa only [hLRH,hBRH,Nat.add_assoc] using
      column_constraints r (L+3) (i+4) hr hDHR
  have hLDK : carry d (i+5)=1 :=
    small_high_d_low (d (i+4)) (carry d (i+5))
      (backCarry d (L+3) (i+5)) hDcH hDValues
  have hLUK : carry u (i+5)=1 :=
    small_u_low_one (u (i+4)) (carry u (i+5)) 1
      (backCarry u (L+3) (i+5)) hUcH hULower
  have hLRK : carry r (i+5)=0 :=
    small_r_low_zero (r (i+4)) (carry r (i+5)) 0
      (backCarry r (L+3) (i+5)) hRcH hRUpper
  have hDMapH : u (i+4)+20=
      2*d (i+4)+1+backCarry d (L+3) (i+5) := by
    have h := nongrowing_balance d (L+3) (i+4) hd hDHR hDNG
    rw [hDU (i+4) hDHR] at h
    simpa only [hLDK,hBDH,hLDH,Nat.add_assoc] using h
  have hUMapH : r (i+4)+20=
      2*u (i+4)+1+backCarry u (L+3) (i+5) := by
    have h := nongrowing_balance u (L+3) (i+4) hu hDHR hUNG
    rw [hUR (i+4) hDHR] at h
    simpa only [hLUK,hBUH,hLUH,Nat.add_assoc] using h
  have hRMapH : q (i+4)=2*r (i+4)+backCarry r (L+3) (i+5) := by
    have h := nongrowing_balance r (L+3) (i+4) hr hDHR hRNG
    rw [hRQ (i+4) hDHR] at h
    simpa only [hLRK,hBRH,hLRH,Nat.add_zero,Nat.zero_add,
      Nat.mul_zero,Nat.add_assoc] using h
  have hEH : e (i+4)=9 := by
    rcases hDE with hFourteen | hHigh
    · exact False.elim ((by decide : (14 : Nat)≠15)
        (hFourteen.1.symm.trans hDH))
    · exact hHigh.2
  have hEcH : ScalarColumn 9 0 (carry e (i+5))
      (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5)) := by
    simpa only [hEH,hLEH,Nat.add_assoc] using
      column_constraints e (L+2) (i+4) he hEHR
  have hLEK : carry e (i+5)=0 :=
    small_nine_zero_low (carry e (i+5))
      (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5)) hEcH
  have hEMapH :
      15+10*backCarry e (L+2) (i+3)=15+backCarry e (L+2) (i+4) := by
    have h := growing_balance e (L+2) (i+4) he hHPos hEHR hEG
    rw [hED (i+4) hEHR] at h
    simpa only [hHPrev,hDH,hEH,hATET.2,hLEH,hLEK,
      Nat.add_zero,Nat.zero_add] using h
  have hBEH : backCarry e (L+2) (i+4)=0 :=
    small_e_back_zero (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+3))
      (back_bit e (L+2) (i+4) he) hEMapH
  have hBEK : backCarry e (L+2) (i+5)=0 :=
    small_next_back_zero (backCarry e (L+2) (i+5))
      (by simpa only [hBEH,Nat.mul_zero,Nat.zero_add]
        using hEcH.2.2.2.2.2.2.2.2)
  have hEcK : ScalarColumn (e (i+5)) 0 (carry e (i+6))
      0 (backCarry e (L+2) (i+6)) := by
    simpa only [hLEK,hBEK,Nat.add_assoc] using
      column_constraints e (L+2) (i+5) he hEKR
  have hEKUpper : e (i+5)≤9 :=
    small_zero_back_bound (e (i+5)) (backCarry e (L+2) (i+6))
      (by simpa only [Nat.mul_zero,Nat.zero_add]
        using hEcK.2.2.2.2.2.2.2.2)
  have hLEJ : carry e (i+6)=0 :=
    small_small_zero_low (e (i+5)) (carry e (i+6)) hEKUpper
      (by simpa only [Nat.add_zero] using hEcK.2.2.2.2.2.1)
  have hEMapK : d (i+5)=e (i+5)+9 := by
    have h := growing_balance e (L+2) (i+5) he hKPos hEKR hEG
    rw [hED (i+5) hEKR] at h
    simpa only [hKPrev,hEH,hLEK,hBEH,hBEK,hLEJ,
      Nat.add_zero,Nat.zero_add,Nat.mul_zero] using h
  have hAH11 : a (i+4)=11 := by
    simpa only [hEH] using hAH
  have hAcH : ScalarColumn 11 1 (carry a (i+5))
      (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5)) := by
    simpa only [hAH11,hLAH,Nat.add_assoc] using
      column_constraints a (L+1) (i+4) ha hAHR
  rcases small_eleven_ports (carry a (i+5))
      (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5)) hAcH
    with ⟨hLAK,hBAH⟩
  have hAcK : ScalarColumn (a (i+5)) 1 (carry a (i+6))
      (backCarry a (L+1) (i+5)) (backCarry a (L+1) (i+6)) := by
    simpa only [hLAK,Nat.add_assoc] using
      column_constraints a (L+1) (i+5) ha hAKR
  have hAMapK :
      e (i+5)+10*(carry a (i+6)+1)=
        a (i+5)+11+1+backCarry a (L+1) (i+5) := by
    have h := growing_balance a (L+1) (i+5) ha hKPos hAKR hAG
    rw [hAE (i+5) hAKR] at h
    simpa only [hKPrev,hAH11,hLAK,hBAH,Nat.add_assoc] using h
  have hEKPos : 1≤e (i+5) :=
    small_positive_following_e (e (i+5)) (a (i+5))
      (carry a (i+6)) (backCarry a (L+1) (i+5))
      hAcK.2.2.2.2.2.1 hAMapK
  have hDKBounds : 10≤d (i+5) ∧ d (i+5)≤18 :=
    small_following_d_bounds (d (i+5)) (e (i+5))
      hEKPos hEKUpper hEMapK
  have hDcK : ScalarColumn (d (i+5)) 1 (carry d (i+6))
      (backCarry d (L+3) (i+5)) (backCarry d (L+3) (i+6)) := by
    simpa only [hLDK,Nat.add_assoc] using
      column_constraints d (L+3) (i+5) hd hDKR
  have hBDK : backCarry d (L+3) (i+5)=1 :=
    small_reflected_high (d (i+5)) (backCarry d (L+3) (i+5))
      (backCarry d (L+3) (i+6)) hDcK.2.2.2.1 hDKBounds.1
      hDcK.2.2.2.2.2.2.2.2
  have hUH : u (i+4)=12 :=
    small_fifteen_twelve (d (i+4)) (u (i+4))
      (backCarry d (L+3) (i+5)) hDH hBDK hDMapH
  have hRRows : r (i+4)=5 ∨ r (i+4)=6 :=
    small_twelve_r (r (i+4)) (u (i+4)) (backCarry u (L+3) (i+5))
      hUH (back_bit u (L+3) (i+5) hu) hUMapH
  have hQBounds : 10≤q (i+4) ∧ q (i+4)≤13 :=
    small_q_ten_thirteen (q (i+4)) (r (i+4)) (backCarry r (L+3) (i+5))
      hRRows (back_bit r (L+3) (i+5) hr) hRMapH
  have hQcH : ScalarColumn (q (i+4)) 1 (carry q (i+5))
      (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5)) := by
    simpa only [hLQH,Nat.add_assoc] using
      column_constraints q (L+3) (i+4) hq hDHR
  have hLQK : carry q (i+5)=1 :=
    small_u_low_one (q (i+4)) (carry q (i+5))
      (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5)) hQcH
      (Nat.le_trans (by decide : (9 : Nat)≤10) hQBounds.1)
  have hBQH : backCarry q (L+3) (i+4)=1 :=
    small_reflected_high (q (i+4)) (backCarry q (L+3) (i+4))
      (backCarry q (L+3) (i+5)) hQcH.2.2.2.1 hQBounds.1
      hQcH.2.2.2.2.2.2.2.2
  have hSHMap : s (i+4)+4=q (i+4) :=
    small_shift_four (s (i+4)) (q (i+4))
      (by simpa only [hLQK,hQAtT,hBQH,Nat.add_assoc] using hQMapH)
  have hSBounds : 6≤s (i+4) ∧ s (i+4)≤9 :=
    small_s_six_nine (s (i+4)) (q (i+4)) hQBounds.1 hQBounds.2 hSHMap
  refine ⟨hEH,hAH11,hBDK,hUH,hRRows,hQBounds.1,hQBounds.2,hSHMap,
    hSBounds.1,hSBounds.2,hLAK,hBAH,hLEK,hBEH,hBEK,
    hEKPos,hEKUpper,hEMapK,hDKBounds.1,hDKBounds.2,?_⟩
  intro hGuardH
  have hSRows : s (i+4)=6 ∨ s (i+4)=9 :=
    small_guard_six_nine (s (i+4)) (backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5))
      hSBounds.1 hSBounds.2 (by simpa only [hLSH] using hGuardH)
  exact small_guard_correlated (s (i+4)) (q (i+4)) hSHMap hSRows

#print axioms three_growing_zero_following_b_sixteen_fourteen_fifteen_successor

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFifteenSuccessor
