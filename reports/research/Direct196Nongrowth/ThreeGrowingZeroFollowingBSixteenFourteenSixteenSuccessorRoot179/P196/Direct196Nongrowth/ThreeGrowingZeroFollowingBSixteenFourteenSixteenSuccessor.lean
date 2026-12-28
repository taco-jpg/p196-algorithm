import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenNext
import P196.Direct196Nongrowth.GrowingLeadingColumns

/-!
SOURCE_ONLY_UNCOMPILED. Original60, with the whole selected parent result retained.
The returned D_H16 inlet gives K<L, two correlated E/D/A/F rows, and Q_H14/15/16.
The leading-column supplier excludes K=L; neither F phase is assumed away.
GuardH is a returned conditional refinement, never a new caller premise.
The full imported audits have 60, 61 and 62 explicit arguments respectively.
No native, finite-search, old-gate, accepted-ray or leading-proof replay.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenSixteenSuccessor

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

private theorem successor_indices (L i : Nat) (_hRoom : i+4<L) :
    0<i+4 ∧ 0<i+5 ∧ i+4<L+1 ∧ i+4<L+2 ∧ i+4<L+3 ∧
    i+5≤L ∧ i+5<L+1 ∧ i+5<L+2 ∧ i+5<L+3 ∧
    (i+4)-1=i+3 ∧ (i+5)-1=i+4 := by
  omega

private theorem boundary_successor_index (L i : Nat) (_h : i+5=L) :
    i+6=L+1 := by
  omega

private theorem small_strict_room (x y : Nat) (_h : x≤y) (_hne : x≠y) :
    x<y := by
  omega

private theorem small_high_low (x c b n : Nat)
    (_h : ScalarColumn x 1 c b n) (_hx : 9≤x) : c=1 := by
  rcases _h with ⟨_,_,hc,_,_,_,hUpper,_,_⟩
  omega

private theorem small_eleven_carries (c b n : Nat)
    (_h : ScalarColumn 11 1 c b n) : c=1 ∧ b=1 := by
  rcases _h with ⟨_,_,hc,hb,hn,_,hLowUpper,_,hBackUpper⟩
  omega

private theorem small_nine_low_zero (c b n : Nat)
    (_h : ScalarColumn 9 0 c b n) : c=0 := by
  rcases _h with ⟨_,_,_,_,_,hLower,_,_,_⟩
  omega

private theorem small_e_h_reflected (p b : Nat)
    (_hb : b≤1) (_h : 16+10*p=15+b) : p=0 ∧ b=1 := by
  omega

private theorem small_nine_one_reflected (n : Nat)
    (_hn : n≤1) (_h : 10≤9+n) : n=1 := by
  omega

private theorem small_nine_zero_reflected (n : Nat)
    (_h : 9+n≤9) : n=0 := by
  omega

private theorem small_reflected_one_lower (x n : Nat)
    (_hn : n≤1) (_h : 10≤x+n) : 9≤x := by
  omega

private theorem small_e_next_cancel (x y c : Nat)
    (_h : x+10*(c+1)=y+10) : x+10*c=y := by
  omega

private theorem small_boundary_contradiction (x b : Nat)
    (_hx : 9≤x) (_hb : b≤1) (_h : x+20=9+11+1+b) : False := by
  omega

private theorem small_four_from_eleven (x : Nat)
    (_h : x+7=11) : x=4 := by
  omega

private theorem small_f_high_cancel (x y c b : Nat)
    (_h : y+10*(c+1)=x+13+1+b) : y+10*c=x+4+b := by
  omega

private theorem small_f_low_bound (x y c b : Nat)
    (_hb : b≤1) (_hUpper : x≤10*c+9)
    (_h : y+10*c=x+4+b) : y≤14 := by
  omega

private theorem small_f_high_bound (x y c b : Nat)
    (_hb : b≤1) (_hUpper : x+1≤10*c+9)
    (_h : y+10*c=x+4+b) : y≤14 := by
  omega

private theorem small_a_next_cases (x y c b n : Nat)
    (_h : ScalarColumn y 1 c b n) (_hx : 9≤x) (_hy : y≤14)
    (_hMap : x+10*(c+1)=y+11+1+b) :
    c=0 ∧ b=0 ∧ ((x=9 ∧ y=7) ∨ (x=10 ∧ y=8)) := by
  rcases _h with ⟨_,_,hc,hb,hn,hLowLower,hLowUpper,hBackLower,hBackUpper⟩
  omega

private theorem small_e_nine_output (x c n : Nat)
    (_h : ScalarColumn 9 0 c 1 n) (_hMap : x+10*c=9) :
    x=9 ∧ c=0 ∧ n=1 := by
  rcases _h with ⟨_,_,_,_,hn,hLowLower,_,hBackLower,_⟩
  omega

private theorem small_e_ten_output (x c n : Nat)
    (_h : ScalarColumn 10 0 c 1 n) (_hMap : x+10*c=10) :
    x=0 ∧ c=1 := by
  rcases _h with ⟨_,_,hc,_,_,_,hLowUpper,_,_⟩
  omega

private theorem small_f_next_values (x y c b n : Nat)
    (_hc : c≤1) (_hb : b≤1) (_hn : n≤1)
    (_hLower : 10*b≤x+n) (_hUpper : x+n≤10*b+9)
    (_hMap : y+10*c=x+4+b) (_hy : y=7 ∨ y=8) :
    (y=7 ∧ (x=3 ∨ x=12)) ∨ (y=8 ∧ (x=4 ∨ x=13)) := by
  omega

private theorem small_u_h (x : Nat) (_h : x+20=33) : x=13 := by
  omega

private theorem small_r_h (x b : Nat) (_h : x+20=2*13+1+b) :
    x=7+b := by
  omega

private theorem small_low_zero (x c : Nat)
    (_hx : x≤8) (_h : 10*c≤x) : c=0 := by
  omega

private theorem small_q_h (q r t b : Nat)
    (_hr : r=7+t) (_hq : q=2*r+b) : q=14+2*t+b := by
  omega

private theorem small_q_h_lower (q t b : Nat)
    (_h : q=14+2*t+b) : 14≤q := by
  omega

private theorem small_q_high_carries (q c b n : Nat)
    (_h : ScalarColumn q 1 c b n) (_hq : 14≤q) : c=1 ∧ b=1 := by
  rcases _h with ⟨_,_,hc,hb,hn,_,hLowUpper,_,hBackUpper⟩
  omega

private theorem small_s_h (q s : Nat) (_h : s+20=q+14+1+1) :
    s+4=q := by
  omega

private theorem small_zero_d_next (c n y : Nat)
    (_h : ScalarColumn 0 1 c 0 n) (_hMap : y+10*c=1+n) :
    c=0 ∧ (y=1 ∨ y=2) := by
  rcases _h with ⟨_,_,_,_,hn,hLowLower,_,_,_⟩
  omega

private theorem small_small_u_carries (x c b n : Nat)
    (_h : ScalarColumn x 1 c b n) (_hx : x=1 ∨ x=2) :
    c=0 ∧ b=0 := by
  rcases _h with ⟨_,_,_,_,hn,hLowLower,_,hBackLower,_⟩
  omega

private theorem small_small_u_output (x y n : Nat)
    (_hx : x=1 ∨ x=2) (_hn : n≤1) (_h : y=2*x+1+n) :
    3≤y ∧ y≤6 := by
  omega

private theorem small_small_reflected_zero (x b n : Nat)
    (_hx : x≤8) (_hn : n≤1) (_h : 10*b≤x+n) : b=0 := by
  omega

private theorem small_nine_d_output (y : Nat) (_h : y+10=19) :
    y=9 := by
  omega

private theorem small_nine_back_match (b n : Nat)
    (_hb : b≤1) (_hn : n≤1)
    (_hLower : 10*b≤9+n) (_hUpper : 9+n≤10*b+9) : n=b := by
  omega

private theorem small_nine_u_rows (r t : Nat)
    (_ht : t≤1) (_h : r+10*(1+t)=19+t) :
    (t=0 ∧ r=9) ∨ (t=1 ∧ r=0) := by
  omega

private theorem small_q_low_bit (q b : Nat)
    (_hb : b≤1) (_h : q=14+b) : q=14 ∨ q=15 := by
  omega

private theorem small_guard_narrow (q s b t : Nat)
    (_hq : q=14 ∨ q=15 ∨ q=16) (_hMap : s+4=q)
    (_hGuard : _root_.Direct196Nongrowth.DoubleLowGuard s (1+b) t) :
    (q=14 ∧ s=10) ∨ (q=15 ∧ s=11) := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at _hGuard
  omega

private theorem small_guard_back_zero (q r t b : Nat)
    (_hq : q=14 ∨ q=15) (_hr : r=7+t)
    (_hMap : q=14+2*t+b) : t=0 ∧ r=7 := by
  omega

theorem three_growing_zero_following_b_sixteen_fourteen_sixteen_successor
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
    (((a (i+3)=d (i+3) ∧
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
    (d (i+4)=16 →
    i+5<L ∧
    u (i+4)=13 ∧
    ((f (i+4)=4 ∧ carry f (i+5)=0 ∧ backCarry f L (i+4)=0) ∨
      (f (i+4)=13 ∧ carry f (i+5)=1 ∧ backCarry f L (i+4)=1)) ∧
    (carry d (i+5)=1 ∧ carry u (i+5)=1 ∧ carry r (i+5)=0 ∧
      carry q (i+5)=1 ∧ backCarry d (L+3) (i+5)=0 ∧
      carry e (i+5)=0 ∧ backCarry e (L+2) (i+5)=1 ∧
      carry a (i+5)=1 ∧ backCarry a (L+1) (i+4)=1 ∧
      carry a (i+6)=0 ∧ backCarry a (L+1) (i+5)=0) ∧
    (r (i+4)=7+backCarry u (L+3) (i+5) ∧
      q (i+4)=14+2*backCarry u (L+3) (i+5)+backCarry r (L+3) (i+5) ∧
      s (i+4)+4=q (i+4)) ∧
    ((d (i+5)=9 ∧ e (i+5)=9 ∧ a (i+5)=7 ∧
        (f (i+5)=3 ∨ f (i+5)=12) ∧
        carry e (i+6)=0 ∧ backCarry e (L+2) (i+6)=1) ∨
      (d (i+5)=0 ∧ e (i+5)=10 ∧ a (i+5)=8 ∧
        (f (i+5)=4 ∨ f (i+5)=13) ∧ carry e (i+6)=1)) ∧
    ((d (i+5)=0 ∧ (u (i+5)=1 ∨ u (i+5)=2) ∧
        3≤r (i+5) ∧ r (i+5)≤6 ∧
        backCarry u (L+3) (i+5)=0 ∧ backCarry r (L+3) (i+5)=0 ∧
        q (i+4)=14) ∨
      (d (i+5)=9 ∧ u (i+5)=9 ∧
        ((backCarry u (L+3) (i+5)=0 ∧ r (i+5)=9 ∧
          (q (i+4)=14 ∨ q (i+4)=15)) ∨
         (backCarry u (L+3) (i+5)=1 ∧ r (i+5)=0 ∧
          backCarry r (L+3) (i+5)=0 ∧ q (i+4)=16)))) ∧
    (q (i+4)=14 ∨ q (i+4)=15 ∨ q (i+4)=16) ∧
    (d (i+5)=0 → q (i+4)=14) ∧
    ((q (i+4)=15 ∨ q (i+4)=16) → d (i+5)=9) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
        (carry s (i+4)+backCarry s (L+4) (i+5))
        (carry v (i+4)+backCarry v (L+4) (i+5)) →
      backCarry u (L+3) (i+5)=0 ∧ r (i+4)=7 ∧
      ((q (i+4)=14 ∧ s (i+4)=10) ∨ (q (i+4)=15 ∧ s (i+4)=11)))) := by
  have hWhole :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenNext.three_growing_zero_following_b_sixteen_fourteen_next
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
      u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev
      hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSixteen hQAtT
  refine ⟨hWhole, ?_⟩
  intro hDH
  have hParent := hWhole
  rcases hParent with ⟨hBase,hSixteen,_hUUpper,hRUpper,_hQUpper,_hSUpper⟩
  rcases hBase with ⟨_hB,hHR,hATET,_hFT,hAH,hFH,hLow,hRows,hQMapH⟩
  rcases hLow with ⟨hLAH,hLEH,hLDH,hLUH,hLRH,hLQH,hLSH⟩
  have hSelected :
      backCarry d (L+3) (i+4)=1 ∧
      backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧ e (i+4)=9 := by
    rcases hRows with h10 | h11 | h14 | h15
    · exact False.elim ((by decide : (10 : Nat)≠14) (h10.2.2.1.symm.trans hQAtT))
    · exact False.elim ((by decide : (11 : Nat)≠14) (h11.2.2.1.symm.trans hQAtT))
    · rcases h14 with
        ⟨_hUT,_hRT,_hQT,_hST,hBDH,hBUH,hBRH,hDE,_hULo,_hUUp,_hRUp,_hSLo,_hSUp⟩
      rcases hDE with hFourteen | hHigh
      · exact False.elim ((by decide : (14 : Nat)≠16) (hFourteen.1.symm.trans hDH))
      · exact ⟨hBDH,hBUH,hBRH,hHigh.2⟩
    · exact False.elim ((by decide : (15 : Nat)≠14) (h15.2.2.1.symm.trans hQAtT))
  rcases hSelected with ⟨hBDH,hBUH,hBRH,hEH⟩
  have hBDK : backCarry d (L+3) (i+5)=0 := hSixteen hDH
  have hAH11 : a (i+4)=11 := by
    simpa only [hEH] using hAH
  rcases successor_indices L i hHR with
    ⟨hHPos,hKPos,hAHR,hEHR,hDHR,hKLe,hAKR,hEKR,hDKR,hHPrev,hKPrev⟩
  have hDcH : ScalarColumn 16 1 (carry d (i+5)) 1 0 := by
    simpa only [hDH,hLDH,hBDH,hBDK,Nat.add_assoc] using
      column_constraints d (L+3) (i+4) hd hDHR
  have hLDK : carry d (i+5)=1 :=
    small_high_low 16 (carry d (i+5)) 1 0 hDcH (by decide)
  have hDMapH : u (i+4)+20=33 := by
    have h := nongrowing_balance d (L+3) (i+4) hd hDHR hDNG
    rw [hDU (i+4) hDHR] at h
    simpa only [hDH,hLDK,hBDH,hLDH,hBDK,Nat.add_assoc] using h
  have hUH : u (i+4)=13 := small_u_h (u (i+4)) hDMapH
  have hUcH : ScalarColumn 13 1 (carry u (i+5))
      1 (backCarry u (L+3) (i+5)) := by
    simpa only [hUH,hLUH,hBUH,Nat.add_assoc] using
      column_constraints u (L+3) (i+4) hu hDHR
  have hLUK : carry u (i+5)=1 :=
    small_high_low 13 (carry u (i+5)) 1
      (backCarry u (L+3) (i+5)) hUcH (by decide)
  have hUMapH : r (i+4)+20=2*13+1+backCarry u (L+3) (i+5) := by
    have h := nongrowing_balance u (L+3) (i+4) hu hDHR hUNG
    rw [hUR (i+4) hDHR] at h
    simpa only [hUH,hLUK,hBUH,hLUH,Nat.add_assoc] using h
  have hRH : r (i+4)=7+backCarry u (L+3) (i+5) :=
    small_r_h (r (i+4)) (backCarry u (L+3) (i+5)) hUMapH
  have hRcH : ScalarColumn (r (i+4)) 0 (carry r (i+5))
      0 (backCarry r (L+3) (i+5)) := by
    simpa only [hLRH,hBRH,Nat.add_assoc] using
      column_constraints r (L+3) (i+4) hr hDHR
  have hLRK : carry r (i+5)=0 :=
    small_low_zero (r (i+4)) (carry r (i+5)) hRUpper
      (by simpa only [Nat.add_zero] using hRcH.2.2.2.2.2.1)
  have hRMapH : q (i+4)=2*r (i+4)+backCarry r (L+3) (i+5) := by
    have h := nongrowing_balance r (L+3) (i+4) hr hDHR hRNG
    rw [hRQ (i+4) hDHR] at h
    simpa only [hLRK,hBRH,hLRH,Nat.add_zero,Nat.zero_add,Nat.mul_zero] using h
  have hQH : q (i+4)=14+2*backCarry u (L+3) (i+5)+
      backCarry r (L+3) (i+5) :=
    small_q_h (q (i+4)) (r (i+4))
      (backCarry u (L+3) (i+5)) (backCarry r (L+3) (i+5)) hRH hRMapH
  have hQLower : 14≤q (i+4) :=
    small_q_h_lower (q (i+4))
      (backCarry u (L+3) (i+5)) (backCarry r (L+3) (i+5)) hQH
  have hQcH : ScalarColumn (q (i+4)) 1 (carry q (i+5))
      (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5)) := by
    simpa only [hLQH,Nat.add_assoc] using
      column_constraints q (L+3) (i+4) hq hDHR
  rcases small_q_high_carries (q (i+4)) (carry q (i+5))
    (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5))
    hQcH hQLower with ⟨hLQK,hBQH⟩
  have hSH : s (i+4)+4=q (i+4) :=
    small_s_h (q (i+4)) (s (i+4))
      (by simpa only [hLQK,hBQH,hQAtT] using hQMapH)
  have hEcH : ScalarColumn 9 0 (carry e (i+5))
      (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5)) := by
    simpa only [hEH,hLEH,Nat.add_assoc] using
      column_constraints e (L+2) (i+4) he hEHR
  have hLEK : carry e (i+5)=0 :=
    small_nine_low_zero (carry e (i+5))
      (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5)) hEcH
  have hEMapH : 16+10*backCarry e (L+2) (i+3)=
      15+backCarry e (L+2) (i+4) := by
    have h := growing_balance e (L+2) (i+4) he hHPos hEHR hEG
    rw [hED (i+4) hEHR] at h
    simpa only [hHPrev,hDH,hEH,hATET.2,hLEH,hLEK,Nat.add_zero,Nat.zero_add] using h
  have hBEH : backCarry e (L+2) (i+4)=1 :=
    (small_e_h_reflected (backCarry e (L+2) (i+3))
      (backCarry e (L+2) (i+4))
      (back_bit e (L+2) (i+4) he) hEMapH).2
  have hBEK : backCarry e (L+2) (i+5)=1 :=
    small_nine_one_reflected (backCarry e (L+2) (i+5))
      (back_bit e (L+2) (i+5) he)
      (by simpa only [hBEH,Nat.mul_one] using hEcH.2.2.2.2.2.2.2.1)
  have hEcK : ScalarColumn (e (i+5)) 0 (carry e (i+6))
      1 (backCarry e (L+2) (i+6)) := by
    simpa only [hLEK,hBEK,Nat.add_assoc] using
      column_constraints e (L+2) (i+5) he hEKR
  have hELower : 9≤e (i+5) :=
    small_reflected_one_lower (e (i+5)) (backCarry e (L+2) (i+6))
      hEcK.2.2.2.2.1
      (by simpa only [Nat.mul_one] using hEcK.2.2.2.2.2.2.2.1)
  have hEMapK : d (i+5)+10*carry e (i+6)=e (i+5) := by
    apply small_e_next_cancel (d (i+5)) (e (i+5)) (carry e (i+6))
    have h := growing_balance e (L+2) (i+5) he hKPos hEKR hEG
    rw [hED (i+5) hEKR] at h
    simpa only [hKPrev,hEH,hLEK,hBEH,hBEK,Nat.add_zero,Nat.zero_add,Nat.add_assoc] using h
  have hAcH : ScalarColumn 11 1 (carry a (i+5))
      (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5)) := by
    simpa only [hAH11,hLAH,Nat.add_assoc] using
      column_constraints a (L+1) (i+4) ha hAHR
  rcases small_eleven_carries (carry a (i+5))
    (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
    hAcH with ⟨hLAK,hBAH⟩
  have hAmapK : e (i+5)+10*(carry a (i+6)+1)=
      a (i+5)+11+1+backCarry a (L+1) (i+5) := by
    have h := growing_balance a (L+1) (i+5) ha hKPos hAKR hAG
    rw [hAE (i+5) hAKR] at h
    simpa only [hKPrev,hAH11,hLAK,hBAH] using h
  have hLeading :=
    P196.Direct196Nongrowth.GrowingLeadingColumns.three_growing_leading_columns
      f a e L hf ha he hFG hAG hEG hFA hAE
  have hKNotLast : i+5≠L := by
    intro hLast
    have hAKNine : a (i+5)=9 :=
      (congrArg a hLast).trans ((admissible_last a L ha).trans hLeading.2.1)
    have hAJOne : carry a (i+6)=1 := by
      simpa only [boundary_successor_index L i hLast] using hAG
    exact small_boundary_contradiction (e (i+5)) (backCarry a (L+1) (i+5))
      hELower (back_bit a (L+1) (i+5) ha)
      (by simpa only [hAKNine,hAJOne] using hAmapK)
  have hKR : i+5<L := small_strict_room (i+5) L hKLe hKNotLast
  have hFPhases :
      (f (i+4)=4 ∧ carry f (i+5)=0 ∧ backCarry f L (i+4)=0) ∨
      (f (i+4)=13 ∧ carry f (i+5)=1 ∧ backCarry f L (i+4)=1) := by
    rcases hFH with hLowF | hHighF
    · exact Or.inl
        ⟨small_four_from_eleven (f (i+4)) (hLowF.1.trans hAH11),
          hLowF.2.1,hLowF.2.2.1⟩
    · exact Or.inr
        ⟨by simpa only [hAH11] using hHighF.1,hHighF.2.1,hHighF.2.2⟩
  have hFcK := column_constraints f L (i+5) hf hKR
  have hFMapK := growing_balance f L (i+5) hf hKPos hKR hFG
  rw [hFA (i+5) hKR] at hFMapK
  have hFNormalized :
      a (i+5)+10*carry f (i+6)=f (i+5)+4+backCarry f L (i+5) ∧
      a (i+5)≤14 := by
    rcases hFPhases with hLowF | hHighF
    · have hMap : a (i+5)+10*carry f (i+6)=
          f (i+5)+4+backCarry f L (i+5) := by
        simpa only [hKPrev,hLowF.1,hLowF.2.1,hLowF.2.2,
          Nat.add_zero,Nat.zero_add] using hFMapK
      exact ⟨hMap,small_f_low_bound (f (i+5)) (a (i+5))
        (carry f (i+6)) (backCarry f L (i+5)) hFcK.2.2.2.1
        (by simpa only [hLowF.2.1,Nat.add_zero] using hFcK.2.2.2.2.2.2.1) hMap⟩
    · have hMap : a (i+5)+10*carry f (i+6)=
          f (i+5)+4+backCarry f L (i+5) := by
        apply small_f_high_cancel (f (i+5)) (a (i+5))
          (carry f (i+6)) (backCarry f L (i+5))
        simpa only [hKPrev,hHighF.1,hHighF.2.1,hHighF.2.2] using hFMapK
      exact ⟨hMap,small_f_high_bound (f (i+5)) (a (i+5))
        (carry f (i+6)) (backCarry f L (i+5)) hFcK.2.2.2.1
        (by simpa only [hHighF.2.1] using hFcK.2.2.2.2.2.2.1) hMap⟩
  have hAcK : ScalarColumn (a (i+5)) 1 (carry a (i+6))
      (backCarry a (L+1) (i+5)) (backCarry a (L+1) (i+6)) := by
    simpa only [hLAK,Nat.add_assoc] using
      column_constraints a (L+1) (i+5) ha hAKR
  rcases small_a_next_cases (e (i+5)) (a (i+5)) (carry a (i+6))
    (backCarry a (L+1) (i+5)) (backCarry a (L+1) (i+6))
    hAcK hELower hFNormalized.2 hAmapK with ⟨hLAJ,hBAK,hEACases⟩
  have hAValues : a (i+5)=7 ∨ a (i+5)=8 := by
    rcases hEACases with hNine | hTen
    · exact Or.inl hNine.2
    · exact Or.inr hTen.2
  have hFValues :=
    small_f_next_values (f (i+5)) (a (i+5)) (carry f (i+6))
      (backCarry f L (i+5)) (backCarry f L (i+6))
      hFcK.2.2.1 hFcK.2.2.2.1 hFcK.2.2.2.2.1
      hFcK.2.2.2.2.2.2.2.1 hFcK.2.2.2.2.2.2.2.2
      hFNormalized.1 hAValues
  have hKRows :
      (d (i+5)=9 ∧ e (i+5)=9 ∧ a (i+5)=7 ∧
        (f (i+5)=3 ∨ f (i+5)=12) ∧
        carry e (i+6)=0 ∧ backCarry e (L+2) (i+6)=1) ∨
      (d (i+5)=0 ∧ e (i+5)=10 ∧ a (i+5)=8 ∧
        (f (i+5)=4 ∨ f (i+5)=13) ∧ carry e (i+6)=1) := by
    rcases hEACases with hNine | hTen
    · rcases small_e_nine_output (d (i+5)) (carry e (i+6))
        (backCarry e (L+2) (i+6))
        (by simpa only [hNine.1] using hEcK)
        (by simpa only [hNine.1] using hEMapK) with ⟨hDKNine,hLEJ,hBEJ⟩
      have hFCase : f (i+5)=3 ∨ f (i+5)=12 := by
        rcases hFValues with hSeven | hEight
        · exact hSeven.2
        · exact False.elim ((by decide : (7 : Nat)≠8) (hNine.2.symm.trans hEight.1))
      exact Or.inl ⟨hDKNine,hNine.1,hNine.2,hFCase,hLEJ,hBEJ⟩
    · rcases small_e_ten_output (d (i+5)) (carry e (i+6))
        (backCarry e (L+2) (i+6))
        (by simpa only [hTen.1] using hEcK)
        (by simpa only [hTen.1] using hEMapK) with ⟨hDKZero,hLEJ⟩
      have hFCase : f (i+5)=4 ∨ f (i+5)=13 := by
        rcases hFValues with hSeven | hEight
        · exact False.elim ((by decide : (8 : Nat)≠7) (hTen.2.symm.trans hSeven.1))
        · exact hEight.2
      exact Or.inr ⟨hDKZero,hTen.1,hTen.2,hFCase,hLEJ⟩
  have hDcK : ScalarColumn (d (i+5)) 1 (carry d (i+6))
      0 (backCarry d (L+3) (i+6)) := by
    simpa only [hLDK,hBDK,Nat.add_assoc] using
      column_constraints d (L+3) (i+5) hd hDKR
  have hUcK : ScalarColumn (u (i+5)) 1 (carry u (i+6))
      (backCarry u (L+3) (i+5)) (backCarry u (L+3) (i+6)) := by
    simpa only [hLUK,Nat.add_assoc] using
      column_constraints u (L+3) (i+5) hu hDKR
  have hRcK : ScalarColumn (r (i+5)) 0 (carry r (i+6))
      (backCarry r (L+3) (i+5)) (backCarry r (L+3) (i+6)) := by
    simpa only [hLRK,Nat.add_assoc] using
      column_constraints r (L+3) (i+5) hr hDKR
  have hDMapK : u (i+5)+10*carry d (i+6)=
      2*d (i+5)+1+backCarry d (L+3) (i+6) := by
    have h := nongrowing_balance d (L+3) (i+5) hd hDKR hDNG
    rw [hDU (i+5) hDKR] at h
    simpa only [hLDK,hBDK,Nat.add_zero,Nat.add_assoc] using h
  have hUMapK : r (i+5)+10*(carry u (i+6)+backCarry u (L+3) (i+5))=
      2*u (i+5)+1+backCarry u (L+3) (i+6) := by
    have h := nongrowing_balance u (L+3) (i+5) hu hDKR hUNG
    rw [hUR (i+5) hDKR] at h
    simpa only [hLUK,Nat.add_assoc] using h
  have hFlow :
      (d (i+5)=0 ∧ (u (i+5)=1 ∨ u (i+5)=2) ∧
        3≤r (i+5) ∧ r (i+5)≤6 ∧
        backCarry u (L+3) (i+5)=0 ∧ backCarry r (L+3) (i+5)=0 ∧
        q (i+4)=14) ∨
      (d (i+5)=9 ∧ u (i+5)=9 ∧
        ((backCarry u (L+3) (i+5)=0 ∧ r (i+5)=9 ∧
          (q (i+4)=14 ∨ q (i+4)=15)) ∨
         (backCarry u (L+3) (i+5)=1 ∧ r (i+5)=0 ∧
          backCarry r (L+3) (i+5)=0 ∧ q (i+4)=16))) := by
    rcases hKRows with hNine | hZero
    · have hBDJ : backCarry d (L+3) (i+6)=0 :=
        small_nine_zero_reflected (backCarry d (L+3) (i+6))
          (by simpa only [hNine.1,Nat.mul_zero,Nat.zero_add] using hDcK.2.2.2.2.2.2.2.2)
      have hLDJ : carry d (i+6)=1 :=
        small_high_low 9 (carry d (i+6)) 0 (backCarry d (L+3) (i+6))
          (by simpa only [hNine.1] using hDcK) (by decide)
      have hUKNine : u (i+5)=9 :=
        small_nine_d_output (u (i+5))
          (by simpa only [hNine.1,hLDJ,hBDJ,Nat.add_zero] using hDMapK)
      have hLUJ : carry u (i+6)=1 :=
        small_high_low 9 (carry u (i+6))
          (backCarry u (L+3) (i+5)) (backCarry u (L+3) (i+6))
          (by simpa only [hUKNine] using hUcK) (by decide)
      have hBUJ : backCarry u (L+3) (i+6)=backCarry u (L+3) (i+5) :=
        small_nine_back_match (backCarry u (L+3) (i+5))
          (backCarry u (L+3) (i+6)) hUcK.2.2.2.1 hUcK.2.2.2.2.1
          (by simpa only [hUKNine] using hUcK.2.2.2.2.2.2.2.1)
          (by simpa only [hUKNine] using hUcK.2.2.2.2.2.2.2.2)
      have hURows := small_nine_u_rows (r (i+5)) (backCarry u (L+3) (i+5))
        hUcK.2.2.2.1
        (by simpa only [hUKNine,hLUJ,hBUJ] using hUMapK)
      rcases hURows with hBackZero | hBackOne
      · have hQCase : q (i+4)=14 ∨ q (i+4)=15 :=
          small_q_low_bit (q (i+4)) (backCarry r (L+3) (i+5))
            (back_bit r (L+3) (i+5) hr)
            (by simpa only [hBackZero.1,Nat.mul_zero,Nat.add_zero] using hQH)
        exact Or.inr ⟨hNine.1,hUKNine,Or.inl ⟨hBackZero.1,hBackZero.2,hQCase⟩⟩
      · have hBRKZero : backCarry r (L+3) (i+5)=0 :=
          small_small_reflected_zero (r (i+5))
            (backCarry r (L+3) (i+5)) (backCarry r (L+3) (i+6))
            (by simpa only [hBackOne.2] using (by decide : (0 : Nat)≤8))
            hRcK.2.2.2.2.1 hRcK.2.2.2.2.2.2.2.1
        have hQSixteen : q (i+4)=16 := by
          simpa only [hBackOne.1,hBRKZero,Nat.mul_one,Nat.add_zero] using hQH
        exact Or.inr
          ⟨hNine.1,hUKNine,Or.inr ⟨hBackOne.1,hBackOne.2,hBRKZero,hQSixteen⟩⟩
    · rcases small_zero_d_next (carry d (i+6))
        (backCarry d (L+3) (i+6)) (u (i+5))
        (by simpa only [hZero.1] using hDcK)
        (by simpa only [hZero.1,Nat.mul_zero,Nat.zero_add] using hDMapK)
        with ⟨_hLDJ,hUValues⟩
      rcases small_small_u_carries (u (i+5)) (carry u (i+6))
        (backCarry u (L+3) (i+5)) (backCarry u (L+3) (i+6))
        hUcK hUValues with ⟨hLUJ,hBUKZero⟩
      have hRBounds : 3≤r (i+5) ∧ r (i+5)≤6 :=
        small_small_u_output (u (i+5)) (r (i+5)) (backCarry u (L+3) (i+6))
          hUValues hUcK.2.2.2.2.1
          (by simpa only [hLUJ,hBUKZero,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hUMapK)
      have hBRKZero : backCarry r (L+3) (i+5)=0 :=
        small_small_reflected_zero (r (i+5))
          (backCarry r (L+3) (i+5)) (backCarry r (L+3) (i+6))
          (Nat.le_trans hRBounds.2 (by decide : (6 : Nat)≤8))
          hRcK.2.2.2.2.1 hRcK.2.2.2.2.2.2.2.1
      have hQFourteen : q (i+4)=14 := by
        simpa only [hBUKZero,hBRKZero,Nat.mul_zero,Nat.add_zero] using hQH
      exact Or.inl
        ⟨hZero.1,hUValues,hRBounds.1,hRBounds.2,hBUKZero,hBRKZero,hQFourteen⟩
  have hQValues : q (i+4)=14 ∨ q (i+4)=15 ∨ q (i+4)=16 := by
    rcases hFlow with hZero | hNine
    · exact Or.inl hZero.2.2.2.2.2.2
    · rcases hNine.2.2 with hBackZero | hBackOne
      · rcases hBackZero.2.2 with hFourteen | hFifteen
        · exact Or.inl hFourteen
        · exact Or.inr (Or.inl hFifteen)
      · exact Or.inr (Or.inr hBackOne.2.2.2)
  have hDZeroQ : d (i+5)=0 → q (i+4)=14 := by
    intro hZeroD
    rcases hFlow with hZero | hNine
    · exact hZero.2.2.2.2.2.2
    · exact False.elim ((by decide : (0 : Nat)≠9) (hZeroD.symm.trans hNine.1))
  have hQHighD : (q (i+4)=15 ∨ q (i+4)=16) → d (i+5)=9 := by
    intro hHigh
    rcases hFlow with hZero | hNine
    · rcases hHigh with hFifteen | hSixteen
      · exact False.elim
          ((by decide : (14 : Nat)≠15) (hZero.2.2.2.2.2.2.symm.trans hFifteen))
      · exact False.elim
          ((by decide : (14 : Nat)≠16) (hZero.2.2.2.2.2.2.symm.trans hSixteen))
    · exact hNine.1
  have hGuardRefinement :
      _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
        (carry s (i+4)+backCarry s (L+4) (i+5))
        (carry v (i+4)+backCarry v (L+4) (i+5)) →
      backCarry u (L+3) (i+5)=0 ∧ r (i+4)=7 ∧
      ((q (i+4)=14 ∧ s (i+4)=10) ∨ (q (i+4)=15 ∧ s (i+4)=11)) := by
    intro hGuard
    have hNarrow := small_guard_narrow (q (i+4)) (s (i+4))
      (backCarry s (L+4) (i+5)) (carry v (i+4)+backCarry v (L+4) (i+5))
      hQValues hSH (by simpa only [hLSH] using hGuard)
    have hQTwo : q (i+4)=14 ∨ q (i+4)=15 := by
      rcases hNarrow with hFourteen | hFifteen
      · exact Or.inl hFourteen.1
      · exact Or.inr hFifteen.1
    have hBack := small_guard_back_zero (q (i+4)) (r (i+4))
      (backCarry u (L+3) (i+5)) (backCarry r (L+3) (i+5))
      hQTwo hRH hQH
    exact ⟨hBack.1,hBack.2,hNarrow⟩
  exact ⟨hKR,hUH,hFPhases,
    ⟨hLDK,hLUK,hLRK,hLQK,hBDK,hLEK,hBEK,hLAK,hBAH,hLAJ,hBAK⟩,
    ⟨hRH,hQH,hSH⟩,hKRows,hFlow,hQValues,hDZeroQ,hQHighD,hGuardRefinement⟩

#print axioms three_growing_zero_following_b_sixteen_fourteen_sixteen_successor

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenSixteenSuccessor
