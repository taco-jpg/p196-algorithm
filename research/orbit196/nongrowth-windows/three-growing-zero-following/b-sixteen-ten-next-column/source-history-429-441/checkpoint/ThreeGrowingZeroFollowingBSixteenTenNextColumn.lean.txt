import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenTenNext

/-!
SOURCE_ONLY_UNCOMPILED. Original60 is unchanged and its whole conclusion is retained.
Under Q_H0 only as a conclusion implication, K=i+5 has D_K in {4,5,6,9}.
The correlated U/R/Q rows and exact carry balances preserve free next reflected bits.
Inherited H=i+4<L supplies K<L+3, without a new guardK or strict K<L premise.
Both original F phases and all conditional room alternatives remain literal.
No native, finite-search, accepted-proof replay, ray or induction.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenTenNextColumn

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

private theorem k_room (L i : Nat) (_h : i+4<L) : i+5<L+3 := by
  omega

private theorem small_reflected_zero_upper (x b : Nat)
    (_h : x+b≤10*0+9) : x≤9 := by
  omega

private theorem small_reflected_one_lower (x b : Nat)
    (_hb : b≤1) (_h : 10*1≤x+b) : 9≤x := by
  omega

private theorem small_low_one (x c : Nat)
    (_hc : c≤1) (_hx : 9≤x) (_h : x+1≤10*c+9) : c=1 := by
  omega

private theorem small_u_upper (u r b : Nat)
    (_hR : r≤9) (_h : r+20=2*u+1+b) : u≤14 := by
  omega

private theorem small_low_zero (x c : Nat)
    (_hx : x≤9) (_h : 10*c≤x+0) : c=0 := by
  omega

private theorem small_q_upper (q r b : Nat)
    (_hR : r+b≤9) (_h : q=2*r+b) : q≤18 := by
  omega

private theorem small_d_cases (d u c b : Nat)
    (hCol : ScalarColumn d 1 c 0 b)
    (_hUL : 9≤u) (_hUU : u≤14) (_hMap : u+10*c=2*d+1+b) :
    d=4 ∨ d=5 ∨ d=6 ∨ d=9 := by
  rcases hCol with ⟨_hx,_hl,hc,_hr,_hb,_hlo,_hhi,_hbl,_hbh⟩
  have hcCases : c=0 ∨ c=1 := by omega
  rcases hcCases with rfl | rfl <;> omega

private theorem small_d_four (u c b : Nat)
    (hCol : ScalarColumn 4 1 c 0 b) (_hMap : u+10*c=2*4+1+b) :
    (u=9 ∨ u=10) ∧ c=0 := by
  rcases hCol with ⟨_hx,_hl,_hc,_hr,_hb,_hlo,_hhi,_hbl,_hbh⟩
  omega

private theorem small_d_five (u c b : Nat)
    (hCol : ScalarColumn 5 1 c 0 b) (_hMap : u+10*c=2*5+1+b) :
    (u=11 ∨ u=12) ∧ c=0 := by
  rcases hCol with ⟨_hx,_hl,_hc,_hr,_hb,_hlo,_hhi,_hbl,_hbh⟩
  omega

private theorem small_d_six (u c b : Nat)
    (hCol : ScalarColumn 6 1 c 0 b) (_hMap : u+10*c=2*6+1+b) :
    (u=13 ∨ u=14) ∧ c=0 := by
  rcases hCol with ⟨_hx,_hl,_hc,_hr,_hb,_hlo,_hhi,_hbl,_hbh⟩
  omega

private theorem small_d_nine (u c b : Nat)
    (hCol : ScalarColumn 9 1 c 0 b) (_hMap : u+10*c=2*9+1+b) :
    u=9 ∧ c=1 ∧ b=0 := by
  rcases hCol with ⟨_hx,_hl,_hc,_hr,_hb,_hlo,_hhi,_hbl,_hbh⟩
  omega

private theorem small_r_four (u r b : Nat)
    (hU : u=9 ∨ u=10) (_hb : b≤1) (_hMap : r+20=2*u+1+b) :
    r≤2 := by
  rcases hU with rfl | rfl <;> omega

private theorem small_r_five (u r b : Nat)
    (hU : u=11 ∨ u=12) (_hb : b≤1) (_hMap : r+20=2*u+1+b) :
    3≤r ∧ r≤6 := by
  rcases hU with rfl | rfl <;> omega

private theorem small_r_six (u r b : Nat)
    (hU : u=13 ∨ u=14) (_hb : b≤1) (_hR : r≤9)
    (_hMap : r+20=2*u+1+b) : 7≤r ∧ r≤9 := by
  rcases hU with rfl | rfl <;> omega

private theorem small_r_nine (r b : Nat)
    (_hb : b≤1) (_hMap : r+20=19+b) : r=0 ∧ b=1 := by
  omega

private theorem small_q_four (q r b : Nat)
    (_hR : r≤2) (_hb : b≤1) (_hMap : q=2*r+b) : q≤5 := by
  omega

private theorem small_q_five (q r b : Nat)
    (_hR : 3≤r ∧ r≤6) (_hb : b≤1) (_hMap : q=2*r+b) :
    6≤q ∧ q≤13 := by
  omega

private theorem small_q_six (q r b : Nat)
    (_hR : 7≤r) (_hBack : r+b≤9) (_hMap : q=2*r+b) :
    14≤q ∧ q≤18 := by
  omega

private theorem small_q_nine (q b : Nat)
    (_hb : b≤1) (_hMap : q=b) : q=0 ∨ q=1 := by
  omega

theorem three_growing_zero_following_b_sixteen_ten_next_column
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
      (carry v (i+4)+backCarry v (L+4) (i+5)) ↔ backCarry r (L+3) (i+5)=0)) ∧
    (q (i+4)=0 →
      i+5<L+3 ∧
      (backCarry r (L+3) (i+5)=0 ∧ d (i+5)≤9 ∧
        9≤u (i+5) ∧ u (i+5)≤14 ∧ r (i+5)≤9 ∧ q (i+5)≤18) ∧
      (carry u (i+6)=1 ∧ carry r (i+6)=0 ∧
        backCarry d (L+3) (i+6)≤1 ∧ backCarry u (L+3) (i+6)≤1 ∧
        backCarry r (L+3) (i+6)≤1) ∧
      (u (i+5)+10*carry d (i+6)=
          2*d (i+5)+1+backCarry d (L+3) (i+6) ∧
        r (i+5)+20=2*u (i+5)+1+backCarry u (L+3) (i+6) ∧
        q (i+5)=2*r (i+5)+backCarry r (L+3) (i+6)) ∧
      (d (i+5)=4 ∨ d (i+5)=5 ∨ d (i+5)=6 ∨ d (i+5)=9) ∧
      ((d (i+5)=4 ∧ (u (i+5)=9 ∨ u (i+5)=10) ∧
          r (i+5)≤2 ∧ q (i+5)≤5 ∧ carry d (i+6)=0) ∨
       (d (i+5)=5 ∧ (u (i+5)=11 ∨ u (i+5)=12) ∧
          3≤r (i+5) ∧ r (i+5)≤6 ∧
          6≤q (i+5) ∧ q (i+5)≤13 ∧ carry d (i+6)=0) ∨
       (d (i+5)=6 ∧ (u (i+5)=13 ∨ u (i+5)=14) ∧
          7≤r (i+5) ∧ r (i+5)≤9 ∧
          14≤q (i+5) ∧ q (i+5)≤18 ∧ carry d (i+6)=0) ∨
       (d (i+5)=9 ∧ u (i+5)=9 ∧ r (i+5)=0 ∧
          (q (i+5)=0 ∨ q (i+5)=1) ∧ carry d (i+6)=1 ∧
          backCarry d (L+3) (i+6)=0 ∧ backCarry u (L+3) (i+6)=1))) := by
  have hWhole :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenTenNext.three_growing_zero_following_b_sixteen_ten_next
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSixteen hQAtT
  refine ⟨hWhole, ?_⟩
  intro hQHZero
  rcases hWhole with
    ⟨hBase,_hHColumns,hQPorts,_hVPorts,hKLows,_hHBacks,hMixed,
      _hNextBits,_hGuardQ,_hGuardS,_hGuardR⟩
  have hHR : i+4<L := hBase.2.1
  have hKR : i+5<L+3 := k_room L i hHR
  rcases hKLows with
    ⟨_hLAK,_hLEK,hLDK,hLUK,hLRK,_hLQK,_hLSK,_hLVK⟩
  rcases hMixed with ⟨_hLVH,_hBVT,_hBST,hBDK,hBUK⟩
  have hBRK : backCarry r (L+3) (i+5)=0 :=
    hQPorts.1.symm.trans hQHZero
  have hDcK : ScalarColumn (d (i+5)) 1 (carry d (i+6)) 0
      (backCarry d (L+3) (i+6)) := by
    simpa only [hLDK,hBDK,Nat.add_assoc] using
      column_constraints d (L+3) (i+5) hd hKR
  have hUcK : ScalarColumn (u (i+5)) 1 (carry u (i+6)) 1
      (backCarry u (L+3) (i+6)) := by
    simpa only [hLUK,hBUK,Nat.add_assoc] using
      column_constraints u (L+3) (i+5) hu hKR
  have hRcK : ScalarColumn (r (i+5)) 0 (carry r (i+6)) 0
      (backCarry r (L+3) (i+6)) := by
    simpa only [hLRK,hBRK,Nat.add_assoc] using
      column_constraints r (L+3) (i+5) hr hKR
  have hDBound : d (i+5)≤9 :=
    small_reflected_zero_upper (d (i+5)) (backCarry d (L+3) (i+6))
      hDcK.2.2.2.2.2.2.2.2
  have hULower : 9≤u (i+5) :=
    small_reflected_one_lower (u (i+5)) (backCarry u (L+3) (i+6))
      hUcK.2.2.2.2.1 hUcK.2.2.2.2.2.2.2.1
  have hRBound : r (i+5)≤9 :=
    small_reflected_zero_upper (r (i+5)) (backCarry r (L+3) (i+6))
      hRcK.2.2.2.2.2.2.2.2
  have hLUJ : carry u (i+6)=1 :=
    small_low_one (u (i+5)) (carry u (i+6))
      hUcK.2.2.1 hULower hUcK.2.2.2.2.2.2.1
  have hLRJ : carry r (i+6)=0 :=
    small_low_zero (r (i+5)) (carry r (i+6))
      hRBound hRcK.2.2.2.2.2.1
  have hDMap : u (i+5)+10*carry d (i+6)=
      2*d (i+5)+1+backCarry d (L+3) (i+6) := by
    have h := nongrowing_balance d (L+3) (i+5) hd hKR hDNG
    rw [hDU (i+5) hKR] at h
    simpa only [hLDK,hBDK,Nat.add_zero,Nat.add_assoc] using h
  have hUMap : r (i+5)+20=
      2*u (i+5)+1+backCarry u (L+3) (i+6) := by
    have h := nongrowing_balance u (L+3) (i+5) hu hKR hUNG
    rw [hUR (i+5) hKR] at h
    simpa only [hLUK,hBUK,hLUJ,Nat.add_assoc] using h
  have hRMap : q (i+5)=
      2*r (i+5)+backCarry r (L+3) (i+6) := by
    have h := nongrowing_balance r (L+3) (i+5) hr hKR hRNG
    rw [hRQ (i+5) hKR] at h
    simpa only [hLRK,hBRK,hLRJ,Nat.add_zero,Nat.zero_add,
      Nat.mul_zero,Nat.add_assoc] using h
  have hUUpper : u (i+5)≤14 :=
    small_u_upper (u (i+5)) (r (i+5)) (backCarry u (L+3) (i+6))
      hRBound hUMap
  have hRWindow : r (i+5)+backCarry r (L+3) (i+6)≤9 := by
    simpa only [Nat.mul_zero,Nat.zero_add] using hRcK.2.2.2.2.2.2.2.2
  have hQBound : q (i+5)≤18 :=
    small_q_upper (q (i+5)) (r (i+5)) (backCarry r (L+3) (i+6))
      hRWindow hRMap
  have hBDJBound : backCarry d (L+3) (i+6)≤1 := hDcK.2.2.2.2.1
  have hBUJBound : backCarry u (L+3) (i+6)≤1 := hUcK.2.2.2.2.1
  have hBRJBound : backCarry r (L+3) (i+6)≤1 := hRcK.2.2.2.2.1
  have hCases : d (i+5)=4 ∨ d (i+5)=5 ∨ d (i+5)=6 ∨ d (i+5)=9 :=
    small_d_cases (d (i+5)) (u (i+5)) (carry d (i+6))
      (backCarry d (L+3) (i+6)) hDcK hULower hUUpper hDMap
  have hRows :
      (d (i+5)=4 ∧ (u (i+5)=9 ∨ u (i+5)=10) ∧
        r (i+5)≤2 ∧ q (i+5)≤5 ∧ carry d (i+6)=0) ∨
      (d (i+5)=5 ∧ (u (i+5)=11 ∨ u (i+5)=12) ∧
        3≤r (i+5) ∧ r (i+5)≤6 ∧
        6≤q (i+5) ∧ q (i+5)≤13 ∧ carry d (i+6)=0) ∨
      (d (i+5)=6 ∧ (u (i+5)=13 ∨ u (i+5)=14) ∧
        7≤r (i+5) ∧ r (i+5)≤9 ∧
        14≤q (i+5) ∧ q (i+5)≤18 ∧ carry d (i+6)=0) ∨
      (d (i+5)=9 ∧ u (i+5)=9 ∧ r (i+5)=0 ∧
        (q (i+5)=0 ∨ q (i+5)=1) ∧ carry d (i+6)=1 ∧
        backCarry d (L+3) (i+6)=0 ∧ backCarry u (L+3) (i+6)=1) := by
    rcases hCases with h4 | h5 | h6 | h9
    · rcases small_d_four (u (i+5)) (carry d (i+6))
        (backCarry d (L+3) (i+6))
        (by simpa only [h4] using hDcK)
        (by simpa only [h4] using hDMap) with ⟨hU4,hLD4⟩
      have hR4 := small_r_four (u (i+5)) (r (i+5))
        (backCarry u (L+3) (i+6)) hU4 hBUJBound hUMap
      have hQ4 := small_q_four (q (i+5)) (r (i+5))
        (backCarry r (L+3) (i+6)) hR4 hBRJBound hRMap
      exact Or.inl ⟨h4,hU4,hR4,hQ4,hLD4⟩
    · rcases small_d_five (u (i+5)) (carry d (i+6))
        (backCarry d (L+3) (i+6))
        (by simpa only [h5] using hDcK)
        (by simpa only [h5] using hDMap) with ⟨hU5,hLD5⟩
      have hR5 := small_r_five (u (i+5)) (r (i+5))
        (backCarry u (L+3) (i+6)) hU5 hBUJBound hUMap
      have hQ5 := small_q_five (q (i+5)) (r (i+5))
        (backCarry r (L+3) (i+6)) hR5 hBRJBound hRMap
      exact Or.inr (Or.inl ⟨h5,hU5,hR5.1,hR5.2,hQ5.1,hQ5.2,hLD5⟩)
    · rcases small_d_six (u (i+5)) (carry d (i+6))
        (backCarry d (L+3) (i+6))
        (by simpa only [h6] using hDcK)
        (by simpa only [h6] using hDMap) with ⟨hU6,hLD6⟩
      have hR6 := small_r_six (u (i+5)) (r (i+5))
        (backCarry u (L+3) (i+6)) hU6 hBUJBound hRBound hUMap
      have hQ6 := small_q_six (q (i+5)) (r (i+5))
        (backCarry r (L+3) (i+6)) hR6.1 hRWindow hRMap
      exact Or.inr (Or.inr (Or.inl
        ⟨h6,hU6,hR6.1,hR6.2,hQ6.1,hQ6.2,hLD6⟩))
    · rcases small_d_nine (u (i+5)) (carry d (i+6))
        (backCarry d (L+3) (i+6))
        (by simpa only [h9] using hDcK)
        (by simpa only [h9] using hDMap) with ⟨hU9,hLD9,hBD9⟩
      rcases small_r_nine (r (i+5)) (backCarry u (L+3) (i+6))
        hBUJBound (by simpa only [hU9] using hUMap) with ⟨hR9,hBU9⟩
      have hQ9 := small_q_nine (q (i+5)) (backCarry r (L+3) (i+6))
        hBRJBound (by simpa only [hR9,Nat.mul_zero,Nat.zero_add] using hRMap)
      exact Or.inr (Or.inr (Or.inr ⟨h9,hU9,hR9,hQ9,hLD9,hBD9,hBU9⟩))
  exact ⟨hKR,⟨hBRK,hDBound,hULower,hUUpper,hRBound,hQBound⟩,
    ⟨hLUJ,hLRJ,hBDJBound,hBUJBound,hBRJBound⟩,
    ⟨hDMap,hUMap,hRMap⟩,hCases,hRows⟩

#print axioms P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenTenNextColumn.three_growing_zero_following_b_sixteen_ten_next_column

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenTenNextColumn
