import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFifteenSuccessor

/-!
SOURCE_ONLY_UNCOMPILED. Original60 and the complete DH15 successor are retained.
The returned DH15 and H-guard imply six correlated next-column D/E/U/R rows.
All SAME carry maps and unforced reflected bits are retained; no added room premise.
No native execution or accepted dependency proof replay has occurred.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFifteenFollowing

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

private theorem small_high_low (x c b n : Nat)
    (_h : ScalarColumn x 1 c b n) (_hx : 9≤x) : c=1 := by
  rcases _h with ⟨_,_,hc,_,_,_,hUpper,_,_⟩
  omega

private theorem small_low_zero (x c : Nat)
    (_hx : x≤8) (_h : 10*c≤x) : c=0 := by
  omega

private theorem small_reflected_one_lower (x n : Nat)
    (_hn : n≤1) (_h : 10≤x+n) : 9≤x := by
  omega

private theorem small_small_u_output (x y n : Nat)
    (_hx : x=1 ∨ x=2) (_hn : n≤1) (_h : y=2*x+1+n) :
    3≤y ∧ y≤6 := by
  omega

private theorem kflow_indices (L i : Nat) (h : i+4<L) :
    i+4<L+3 ∧ i+5<L+3 := by
  omega

private theorem kflow_r_bound (r : Nat) (h : r=5 ∨ r=6) : r≤8 := by
  omega

private theorem kflow_r_shift (r b : Nat) (h : r+20=25+b) : r=5+b := by
  omega

private theorem kflow_ten_ports (r b t : Nat) (ht : t≤1)
    (hR : r=5+b) (hQ : 10=2*r+t) : b=0 ∧ t=0 := by
  omega

private theorem kflow_thirteen_ports (r b t : Nat) (ht : t≤1)
    (hR : r=5+b) (hQ : 13=2*r+t) : b=1 ∧ t=1 := by
  omega

private theorem kflow_zero_upper (r b : Nat) (h : r+b≤9) : r≤9 := by
  omega

private theorem kflow_ten_u (u r c b : Nat)
    (hU : ScalarColumn u 1 c 0 b) (hR : r≤9)
    (hMap : r+10*c=2*u+1+b) : u≤4 ∨ u=9 := by
  rcases hU with ⟨_,_,hc,_,hb,hLowLower,hLowUpper,_,hBackUpper⟩
  omega

private theorem kflow_ten_d (d u b : Nat)
    (hd : 10≤d) (hb : b≤1) (hU : u≤4 ∨ u=9)
    (hMap : u+20=2*d+1+b) :
    (d=10 ∧ (u=1 ∨ u=2)) ∨
    (d=11 ∧ (u=3 ∨ u=4)) ∨
    (d=14 ∧ u=9 ∧ b=0) := by
  omega

private theorem kflow_four_bound (u : Nat)
    (h : (u=1 ∨ u=2) ∨ (u=3 ∨ u=4)) : u≤4 := by
  omega

private theorem kflow_small_low (u c : Nat)
    (hu : u≤4) (h : 10*c≤u+1) : c=0 := by
  omega

private theorem kflow_three_four_r (u r b : Nat)
    (hu : u=3 ∨ u=4) (hr : r≤9)
    (hMap : r=2*u+1+b) : 7≤r ∧ r≤9 := by
  omega

private theorem kflow_nine_r (r c b : Nat)
    (hU : ScalarColumn 9 1 c 0 b)
    (hMap : r+10*c=19+b) : r=9 ∧ c=1 ∧ b=0 := by
  rcases hU with ⟨_,_,hc,_,hb,hLowLower,_,_,hBackUpper⟩
  omega

private theorem kflow_thirteen_rows (d u r b t : Nat)
    (hd : d≤18) (hb : b≤1) (ht : t≤1) (hr : 9≤r)
    (hD : u+20=2*d+1+b) (hU : r+20=2*u+1+t) :
    (d=16 ∧ u=14 ∧ (r=9 ∨ r=10) ∧ b=1) ∨
    (d=17 ∧ (u=15 ∨ u=16) ∧ 11≤r ∧ r≤14) ∨
    (d=18 ∧ (u=17 ∨ u=18) ∧ 15≤r ∧ r≤18) := by
  omega

private theorem kflow_e_shift (d e v : Nat)
    (h : d=e+9) (hv : d=v+9) : e=v := by
  omega

theorem three_growing_zero_following_b_sixteen_fourteen_fifteen_following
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
    (((((a (i+3)=d (i+3) ∧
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
        (q (i+4)=10 ∧ s (i+4)=6) ∨ (q (i+4)=13 ∧ s (i+4)=9)))) ∧
    (d (i+4)=15 →
    _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) →
    carry d (i+5)=1 ∧ carry u (i+5)=1 ∧ carry r (i+5)=0 ∧
    carry d (i+6)=1 ∧
    (u (i+5)+20=2*d (i+5)+1+backCarry d (L+3) (i+6)) ∧
    (r (i+5)+10*(carry u (i+6)+backCarry u (L+3) (i+5))=
      2*u (i+5)+1+backCarry u (L+3) (i+6)) ∧
    ((q (i+4)=10 ∧ s (i+4)=6 ∧
        backCarry u (L+3) (i+5)=0 ∧ backCarry r (L+3) (i+5)=0 ∧
        ((d (i+5)=10 ∧ e (i+5)=1 ∧ (u (i+5)=1 ∨ u (i+5)=2) ∧
            3≤r (i+5) ∧ r (i+5)≤6) ∨
         (d (i+5)=11 ∧ e (i+5)=2 ∧ (u (i+5)=3 ∨ u (i+5)=4) ∧
            7≤r (i+5) ∧ r (i+5)≤9) ∨
         (d (i+5)=14 ∧ e (i+5)=5 ∧ u (i+5)=9 ∧ r (i+5)=9 ∧
            backCarry d (L+3) (i+6)=0 ∧ backCarry u (L+3) (i+6)=0))) ∨
      (q (i+4)=13 ∧ s (i+4)=9 ∧
        backCarry u (L+3) (i+5)=1 ∧ backCarry r (L+3) (i+5)=1 ∧
        ((d (i+5)=16 ∧ e (i+5)=7 ∧ u (i+5)=14 ∧
            (r (i+5)=9 ∨ r (i+5)=10) ∧ backCarry d (L+3) (i+6)=1) ∨
         (d (i+5)=17 ∧ e (i+5)=8 ∧ (u (i+5)=15 ∨ u (i+5)=16) ∧
            11≤r (i+5) ∧ r (i+5)≤14) ∨
         (d (i+5)=18 ∧ e (i+5)=9 ∧ (u (i+5)=17 ∨ u (i+5)=18) ∧
            15≤r (i+5) ∧ r (i+5)≤18))))) := by
  have hWhole :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFifteenSuccessor.three_growing_zero_following_b_sixteen_fourteen_fifteen_successor
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSixteen hQAtT
  refine ⟨hWhole, ?_⟩
  intro hDH hGuardH
  have hBase := hWhole.1.1.1
  rcases hBase with ⟨_hOld,hHR,_hATET,_hFT,_hAH,_hFH,hLow,hCases,_hQMapH⟩
  rcases hLow with ⟨_hLAH,_hLEH,hLDH,hLUH,hLRH,_hLQH,_hLSH⟩
  have hPorts : backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 := by
    rcases hCases with h10 | h11 | h14 | h15
    · exact False.elim ((by decide : (10 : Nat)≠14) (h10.2.2.1.symm.trans hQAtT))
    · exact False.elim ((by decide : (11 : Nat)≠14) (h11.2.2.1.symm.trans hQAtT))
    · rcases h14 with
        ⟨_hUT,_hRT,_hQT,_hST,_hBDH,hBUH,hBRH,_hDE,_hULo,_hUUp,_hRUp,_hSLo,_hSUp⟩
      exact ⟨hBUH,hBRH⟩
    · exact False.elim ((by decide : (15 : Nat)≠14) (h15.2.2.1.symm.trans hQAtT))
  rcases hPorts with ⟨hBUH,hBRH⟩
  have hFifteen := hWhole.2 hDH
  rcases hFifteen with
    ⟨_hEH,_hAH,hBDK,hUH,hRH,_hQLo,_hQUp,_hSH,_hSLo,_hSUp,
      _hLAK,_hBAH,_hLEK,_hBEH,_hBEK,_hEKLo,_hEKUp,hDKEq,hDKLo,hDKUp,hGuard⟩
  rcases kflow_indices L i hHR with ⟨hHDR,hKDR⟩
  have hDcH : ScalarColumn 15 1 (carry d (i+5))
      (backCarry d (L+3) (i+4)) 1 := by
    simpa only [hDH,hLDH,hBDK,Nat.add_assoc] using
      column_constraints d (L+3) (i+4) hd hHDR
  have hLDK : carry d (i+5)=1 :=
    small_high_low 15 (carry d (i+5)) (backCarry d (L+3) (i+4)) 1
      hDcH (by decide)
  have hUcH : ScalarColumn 12 1 (carry u (i+5))
      1 (backCarry u (L+3) (i+5)) := by
    simpa only [hUH,hLUH,hBUH,Nat.add_assoc] using
      column_constraints u (L+3) (i+4) hu hHDR
  have hLUK : carry u (i+5)=1 :=
    small_high_low 12 (carry u (i+5)) 1 (backCarry u (L+3) (i+5))
      hUcH (by decide)
  have hRcH : ScalarColumn (r (i+4)) 0 (carry r (i+5))
      0 (backCarry r (L+3) (i+5)) := by
    simpa only [hLRH,hBRH,Nat.add_assoc] using
      column_constraints r (L+3) (i+4) hr hHDR
  have hLRK : carry r (i+5)=0 :=
    small_low_zero (r (i+4)) (carry r (i+5))
      (kflow_r_bound (r (i+4)) hRH)
      (by simpa only [Nat.add_zero] using hRcH.2.2.2.2.2.1)
  have hUMapH : r (i+4)+20=25+backCarry u (L+3) (i+5) := by
    have h := nongrowing_balance u (L+3) (i+4) hu hHDR hUNG
    rw [hUR (i+4) hHDR] at h
    simpa only [hUH,hLUK,hBUH,hLUH,Nat.add_assoc] using h
  have hRShift : r (i+4)=5+backCarry u (L+3) (i+5) :=
    kflow_r_shift (r (i+4)) (backCarry u (L+3) (i+5)) hUMapH
  have hRMapH : q (i+4)=2*r (i+4)+backCarry r (L+3) (i+5) := by
    have h := nongrowing_balance r (L+3) (i+4) hr hHDR hRNG
    rw [hRQ (i+4) hHDR] at h
    simpa only [hLRK,hBRH,hLRH,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using h
  have hDcK : ScalarColumn (d (i+5)) 1 (carry d (i+6))
      1 (backCarry d (L+3) (i+6)) := by
    simpa only [hLDK,hBDK,Nat.add_assoc] using
      column_constraints d (L+3) (i+5) hd hKDR
  have hLDJ : carry d (i+6)=1 :=
    small_high_low (d (i+5)) (carry d (i+6)) 1
      (backCarry d (L+3) (i+6)) hDcK
      (Nat.le_trans (by decide : (9 : Nat)≤10) hDKLo)
  have hUcK : ScalarColumn (u (i+5)) 1 (carry u (i+6))
      (backCarry u (L+3) (i+5)) (backCarry u (L+3) (i+6)) := by
    simpa only [hLUK,Nat.add_assoc] using
      column_constraints u (L+3) (i+5) hu hKDR
  have hRcK : ScalarColumn (r (i+5)) 0 (carry r (i+6))
      (backCarry r (L+3) (i+5)) (backCarry r (L+3) (i+6)) := by
    simpa only [hLRK,Nat.add_assoc] using
      column_constraints r (L+3) (i+5) hr hKDR
  have hDMapK : u (i+5)+20=2*d (i+5)+1+backCarry d (L+3) (i+6) := by
    have h := nongrowing_balance d (L+3) (i+5) hd hKDR hDNG
    rw [hDU (i+5) hKDR] at h
    simpa only [hLDJ,hBDK,hLDK,Nat.add_assoc] using h
  have hUMapK : r (i+5)+10*(carry u (i+6)+backCarry u (L+3) (i+5))=
      2*u (i+5)+1+backCarry u (L+3) (i+6) := by
    have h := nongrowing_balance u (L+3) (i+5) hu hKDR hUNG
    rw [hUR (i+5) hKDR] at h
    simpa only [hLUK,Nat.add_assoc] using h
  have hRows :
    ((q (i+4)=10 ∧ s (i+4)=6 ∧
        backCarry u (L+3) (i+5)=0 ∧ backCarry r (L+3) (i+5)=0 ∧
        ((d (i+5)=10 ∧ e (i+5)=1 ∧ (u (i+5)=1 ∨ u (i+5)=2) ∧
            3≤r (i+5) ∧ r (i+5)≤6) ∨
         (d (i+5)=11 ∧ e (i+5)=2 ∧ (u (i+5)=3 ∨ u (i+5)=4) ∧
            7≤r (i+5) ∧ r (i+5)≤9) ∨
         (d (i+5)=14 ∧ e (i+5)=5 ∧ u (i+5)=9 ∧ r (i+5)=9 ∧
            backCarry d (L+3) (i+6)=0 ∧ backCarry u (L+3) (i+6)=0))) ∨
      (q (i+4)=13 ∧ s (i+4)=9 ∧
        backCarry u (L+3) (i+5)=1 ∧ backCarry r (L+3) (i+5)=1 ∧
        ((d (i+5)=16 ∧ e (i+5)=7 ∧ u (i+5)=14 ∧
            (r (i+5)=9 ∨ r (i+5)=10) ∧ backCarry d (L+3) (i+6)=1) ∨
         (d (i+5)=17 ∧ e (i+5)=8 ∧ (u (i+5)=15 ∨ u (i+5)=16) ∧
            11≤r (i+5) ∧ r (i+5)≤14) ∨
         (d (i+5)=18 ∧ e (i+5)=9 ∧ (u (i+5)=17 ∨ u (i+5)=18) ∧
            15≤r (i+5) ∧ r (i+5)≤18)))) := by
    rcases hGuard hGuardH with hTen | hThirteen
    · rcases kflow_ten_ports (r (i+4)) (backCarry u (L+3) (i+5))
        (backCarry r (L+3) (i+5)) (back_bit r (L+3) (i+5) hr) hRShift
        (by simpa only [hTen.1] using hRMapH) with ⟨hBUK,hBRK⟩
      have hUZero : ScalarColumn (u (i+5)) 1 (carry u (i+6))
          0 (backCarry u (L+3) (i+6)) := by
        simpa only [hBUK] using hUcK
      have hRUpper : r (i+5)≤9 :=
        kflow_zero_upper (r (i+5)) (backCarry r (L+3) (i+6))
          (by simpa only [hBRK,Nat.mul_zero,Nat.zero_add] using hRcK.2.2.2.2.2.2.2.2)
      have hUZeroMap : r (i+5)+10*carry u (i+6)=
          2*u (i+5)+1+backCarry u (L+3) (i+6) := by
        simpa only [hBUK,Nat.add_zero] using hUMapK
      have hUValues := kflow_ten_u (u (i+5)) (r (i+5))
        (carry u (i+6)) (backCarry u (L+3) (i+6))
        hUZero hRUpper hUZeroMap
      have hDValues := kflow_ten_d (d (i+5)) (u (i+5))
        (backCarry d (L+3) (i+6)) hDKLo hDcK.2.2.2.2.1 hUValues hDMapK
      rcases hDValues with hD10 | hD11 | hD14
      · have hLUJ : carry u (i+6)=0 :=
          kflow_small_low (u (i+5)) (carry u (i+6))
            (kflow_four_bound (u (i+5)) (Or.inl hD10.2)) hUZero.2.2.2.2.2.1
        have hRNorm : r (i+5)=2*u (i+5)+1+backCarry u (L+3) (i+6) := by
          simpa only [hLUJ,Nat.mul_zero,Nat.add_zero] using hUZeroMap
        have hRBounds := small_small_u_output (u (i+5)) (r (i+5))
          (backCarry u (L+3) (i+6)) hD10.2 hUZero.2.2.2.2.1 hRNorm
        have hE : e (i+5)=1 :=
          kflow_e_shift (d (i+5)) (e (i+5)) 1 hDKEq hD10.1
        exact Or.inl ⟨hTen.1,hTen.2,hBUK,hBRK,
          Or.inl ⟨hD10.1,hE,hD10.2,hRBounds.1,hRBounds.2⟩⟩
      · have hLUJ : carry u (i+6)=0 :=
          kflow_small_low (u (i+5)) (carry u (i+6))
            (kflow_four_bound (u (i+5)) (Or.inr hD11.2)) hUZero.2.2.2.2.2.1
        have hRNorm : r (i+5)=2*u (i+5)+1+backCarry u (L+3) (i+6) := by
          simpa only [hLUJ,Nat.mul_zero,Nat.add_zero] using hUZeroMap
        have hRBounds := kflow_three_four_r (u (i+5)) (r (i+5))
          (backCarry u (L+3) (i+6)) hD11.2 hRUpper hRNorm
        have hE : e (i+5)=2 :=
          kflow_e_shift (d (i+5)) (e (i+5)) 2 hDKEq hD11.1
        exact Or.inl ⟨hTen.1,hTen.2,hBUK,hBRK,
          Or.inr (Or.inl ⟨hD11.1,hE,hD11.2,hRBounds.1,hRBounds.2⟩)⟩
      · have hRNine := kflow_nine_r (r (i+5)) (carry u (i+6))
          (backCarry u (L+3) (i+6))
          (by simpa only [hD14.2.1] using hUZero)
          (by simpa only [hD14.2.1] using hUZeroMap)
        have hE : e (i+5)=5 :=
          kflow_e_shift (d (i+5)) (e (i+5)) 5 hDKEq hD14.1
        exact Or.inl ⟨hTen.1,hTen.2,hBUK,hBRK,
          Or.inr (Or.inr ⟨hD14.1,hE,hD14.2.1,hRNine.1,hD14.2.2,hRNine.2.2⟩)⟩
    · rcases kflow_thirteen_ports (r (i+4)) (backCarry u (L+3) (i+5))
        (backCarry r (L+3) (i+5)) (back_bit r (L+3) (i+5) hr) hRShift
        (by simpa only [hThirteen.1] using hRMapH) with ⟨hBUK,hBRK⟩
      have hULower : 9≤u (i+5) :=
        small_reflected_one_lower (u (i+5)) (backCarry u (L+3) (i+6))
          hUcK.2.2.2.2.1
          (by simpa only [hBUK,Nat.mul_one] using hUcK.2.2.2.2.2.2.2.1)
      have hRLower : 9≤r (i+5) :=
        small_reflected_one_lower (r (i+5)) (backCarry r (L+3) (i+6))
          hRcK.2.2.2.2.1
          (by simpa only [hBRK,Nat.mul_one] using hRcK.2.2.2.2.2.2.2.1)
      have hLUJ : carry u (i+6)=1 :=
        small_high_low (u (i+5)) (carry u (i+6))
          (backCarry u (L+3) (i+5)) (backCarry u (L+3) (i+6)) hUcK hULower
      have hUOneMap : r (i+5)+20=2*u (i+5)+1+backCarry u (L+3) (i+6) := by
        simpa only [hLUJ,hBUK] using hUMapK
      have hDValues := kflow_thirteen_rows (d (i+5)) (u (i+5)) (r (i+5))
        (backCarry d (L+3) (i+6)) (backCarry u (L+3) (i+6))
        hDKUp hDcK.2.2.2.2.1 hUcK.2.2.2.2.1 hRLower hDMapK hUOneMap
      rcases hDValues with hD16 | hD17 | hD18
      · have hE : e (i+5)=7 :=
          kflow_e_shift (d (i+5)) (e (i+5)) 7 hDKEq hD16.1
        exact Or.inr ⟨hThirteen.1,hThirteen.2,hBUK,hBRK,
          Or.inl ⟨hD16.1,hE,hD16.2.1,hD16.2.2.1,hD16.2.2.2⟩⟩
      · have hE : e (i+5)=8 :=
          kflow_e_shift (d (i+5)) (e (i+5)) 8 hDKEq hD17.1
        exact Or.inr ⟨hThirteen.1,hThirteen.2,hBUK,hBRK,
          Or.inr (Or.inl ⟨hD17.1,hE,hD17.2.1,hD17.2.2.1,hD17.2.2.2⟩)⟩
      · have hE : e (i+5)=9 :=
          kflow_e_shift (d (i+5)) (e (i+5)) 9 hDKEq hD18.1
        exact Or.inr ⟨hThirteen.1,hThirteen.2,hBUK,hBRK,
          Or.inr (Or.inr ⟨hD18.1,hE,hD18.2.1,hD18.2.2.1,hD18.2.2.2⟩)⟩
  exact ⟨hLDK,hLUK,hLRK,hLDJ,hDMapK,hUMapK,hRows⟩

#print axioms three_growing_zero_following_b_sixteen_fourteen_fifteen_following

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFifteenFollowing
