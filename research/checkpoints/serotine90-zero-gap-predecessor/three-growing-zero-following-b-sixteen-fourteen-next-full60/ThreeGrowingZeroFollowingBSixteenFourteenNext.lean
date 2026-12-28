import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenNext
import P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet

/-! SOURCE_ONLY_UNCOMPILED. Original corrected59 plus Q_(i+3)=14.
The whole parent result is retained. D_H16 forces backD_K0 through the existing
previous-nine growing inlet at E,D,N=L+2,K=i+5. Then U_H<=13,R_H<=8,Q_H<=17,S_H<=13.
No added guard/room, no new ray induction. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenNext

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

private theorem q14_indices (L i : Nat) (h : i+4<L) :
    0<i+4 ∧ 0<i+5 ∧ i+4<L+2 ∧ i+4<L+3 ∧ i+5<L+2 ∧
    i+4-1=i+3 ∧ i+5-1=i+4 := by
  omega

private theorem small_d_high_low (d c n : Nat)
    (hCol : ScalarColumn d 1 c 1 n) (hd : d=14 ∨ d=15 ∨ d=16) :
    c=1 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_nine_zero_low (c b n : Nat)
    (hCol : ScalarColumn 9 0 c b n) : c=0 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_e_nine_back (bT bH : Nat)
    (hB : bH≤1) (hMap : 16+10*bT=15+bH) : bH=1 := by
  omega

private theorem small_bit_not_one (b : Nat) (hb : b≤1) (hn : b≠1) :
    b=0 := by
  omega

private theorem small_u_upper (d u b : Nat)
    (hd : d=14 ∨ d=15 ∨ d=16) (hb : b≤1)
    (hMap : u+20=2*d+1+b) (hSixteen : d=16 → b=0) : u≤13 := by
  rcases hd with h14 | h15 | h16
  · omega
  · omega
  · have hb0 := hSixteen h16
    omega

private theorem small_u_low_one (u c b n : Nat)
    (hCol : ScalarColumn u 1 c b n) (hu : 9≤u) : c=1 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_r_upper (r u b : Nat)
    (hu : u≤13) (hb : b≤1) (hMap : r+20=2*u+1+b) : r≤8 := by
  omega

private theorem small_r_low_zero (r c b n : Nat)
    (hCol : ScalarColumn r 0 c b n) (hr : r≤8) : c=0 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_q_upper (q r b : Nat)
    (hr : r≤8) (hb : b≤1) (hMap : q=2*r+b) : q≤17 := by
  omega

private theorem small_s_upper (q s c b n : Nat)
    (hCol : ScalarColumn q 1 c b n) (hq : q≤17)
    (hMap : s+10*(c+1)=q+15+b) : s≤13 := by
  rcases hCol with ⟨hx,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

theorem three_growing_zero_following_b_sixteen_fourteen_next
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
    (d (i+4)=16 → backCarry d (L+3) (i+5)=0) ∧
    u (i+4)≤13 ∧ r (i+4)≤8 ∧ q (i+4)≤17 ∧ s (i+4)≤13 := by
  have hWhole :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenNext.three_growing_zero_following_b_sixteen_next
      f a e d L i hf ha he hi hRoom hFG
      hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi
      hDi hSmall hZero u r q s hd hu hr hq hDNG
      hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v
      hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSixteen
  have hParent := hWhole
  rcases hParent with ⟨_hB,hHR,hATET,_hFT,_hAH,_hFH,hLow,hRows,hQMapH⟩
  rcases hLow with ⟨_hLAH,hLEH,hLDH,hLUH,hLRH,hLQH,_hLSH⟩
  have hSelected :
      backCarry d (L+3) (i+4)=1 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧
      ((d (i+4)=14 ∧ e (i+4)=8) ∨
       ((d (i+4)=15 ∨ d (i+4)=16) ∧ e (i+4)=9)) ∧
      9≤u (i+4) := by
    rcases hRows with h10 | h11 | h14 | h15
    · exact False.elim ((by decide : (10 : Nat)≠14) (h10.2.2.1.symm.trans hQAtT))
    · exact False.elim ((by decide : (11 : Nat)≠14) (h11.2.2.1.symm.trans hQAtT))
    · rcases h14 with
        ⟨_hUT,_hRT,_hQT,_hST,hBDH,hBUH,hBRH,hDE,hULower,_hUUpper,_hRUpper,_hSLo,_hSUp⟩
      exact ⟨hBDH,hBUH,hBRH,hDE,hULower⟩
    · exact False.elim ((by decide : (15 : Nat)≠14) (h15.2.2.1.symm.trans hQAtT))
  rcases hSelected with ⟨hBDH,hBUH,hBRH,hDE,hULower⟩
  have hDValues : d (i+4)=14 ∨ d (i+4)=15 ∨ d (i+4)=16 := by
    rcases hDE with h14 | hHigh
    · exact Or.inl h14.1
    · exact Or.inr hHigh.1
  rcases q14_indices L i hHR with ⟨hHPos,hKPos,hEHR,hDHR,hEKR,hHPrev,hKPrev⟩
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
  have hQcH : ScalarColumn (q (i+4)) 1 (carry q (i+5))
      (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5)) := by
    simpa only [hLQH,Nat.add_assoc] using
      column_constraints q (L+3) (i+4) hq hDHR
  have hLDK : carry d (i+5)=1 :=
    small_d_high_low (d (i+4)) (carry d (i+5))
      (backCarry d (L+3) (i+5)) hDcH hDValues
  have hDMapH : u (i+4)+20=2*d (i+4)+1+backCarry d (L+3) (i+5) := by
    have h := nongrowing_balance d (L+3) (i+4) hd hDHR hDNG
    rw [hDU (i+4) hDHR] at h
    simpa only [hLDK,hBDH,hLDH,Nat.add_assoc] using h
  have hBDKBound := back_bit d (L+3) (i+5) hd
  have hSixteen : d (i+4)=16 → backCarry d (L+3) (i+5)=0 := by
    intro hDH
    apply small_bit_not_one (backCarry d (L+3) (i+5)) hBDKBound
    intro hBDK
    have hEH : e (i+4)=9 := by
      rcases hDE with h14 | hHigh
      · exact False.elim ((by decide : (14 : Nat)≠16) (h14.1.symm.trans hDH))
      · exact hHigh.2
    have hEcH : ScalarColumn 9 0 (carry e (i+5))
        (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5)) := by
      simpa only [hEH,hLEH,Nat.add_assoc] using
        column_constraints e (L+2) (i+4) he hEHR
    have hLEK : carry e (i+5)=0 :=
      small_nine_zero_low (carry e (i+5))
        (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5)) hEcH
    have hEMapH : 16+10*backCarry e (L+2) (i+3)=
        15+backCarry e (L+2) (i+4) := by
      have h := growing_balance e (L+2) (i+4) he hHPos hEHR hEG
      rw [hED (i+4) hEHR] at h
      simpa only [hHPrev,hDH,hEH,hATET.2,hLEH,hLEK,Nat.add_zero,Nat.zero_add] using h
    have hBEH : backCarry e (L+2) (i+4)=1 :=
      small_e_nine_back (backCarry e (L+2) (i+3)) (backCarry e (L+2) (i+4))
        (back_bit e (L+2) (i+4) he) hEMapH
    have hDAtWidth : Admissible ((L+2)+1) d := by
      simpa only [Nat.add_assoc] using hd
    have hPrevious : e ((i+5)-1)=9 := by
      simpa only [hKPrev] using hEH
    have hBackPrevious : backCarry e (L+2) ((i+5)-1)=1 := by
      simpa only [hKPrev] using hBEH
    have hCurrentBack : backCarry d ((L+2)+1) (i+5)=1 := by
      simpa only [Nat.add_assoc] using hBDK
    exact P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible
      e d (L+2) (i+5) he hDAtWidth hKPos hEKR hEG hED
      hPrevious hBackPrevious hLEK hCurrentBack
  have hUUpper : u (i+4)≤13 :=
    small_u_upper (d (i+4)) (u (i+4)) (backCarry d (L+3) (i+5))
      hDValues hBDKBound hDMapH hSixteen
  have hLUK : carry u (i+5)=1 :=
    small_u_low_one (u (i+4)) (carry u (i+5)) 1
      (backCarry u (L+3) (i+5)) hUcH hULower
  have hUMapH : r (i+4)+20=2*u (i+4)+1+backCarry u (L+3) (i+5) := by
    have h := nongrowing_balance u (L+3) (i+4) hu hDHR hUNG
    rw [hUR (i+4) hDHR] at h
    simpa only [hLUK,hBUH,hLUH,Nat.add_assoc] using h
  have hRUpper : r (i+4)≤8 :=
    small_r_upper (r (i+4)) (u (i+4)) (backCarry u (L+3) (i+5))
      hUUpper (back_bit u (L+3) (i+5) hu) hUMapH
  have hLRK : carry r (i+5)=0 :=
    small_r_low_zero (r (i+4)) (carry r (i+5)) 0
      (backCarry r (L+3) (i+5)) hRcH hRUpper
  have hRMapH : q (i+4)=2*r (i+4)+backCarry r (L+3) (i+5) := by
    have h := nongrowing_balance r (L+3) (i+4) hr hDHR hRNG
    rw [hRQ (i+4) hDHR] at h
    simpa only [hLRK,hBRH,hLRH,Nat.add_zero,Nat.zero_add,Nat.mul_zero,Nat.add_assoc] using h
  have hQUpper : q (i+4)≤17 :=
    small_q_upper (q (i+4)) (r (i+4)) (backCarry r (L+3) (i+5))
      hRUpper (back_bit r (L+3) (i+5) hr) hRMapH
  have hSUpper : s (i+4)≤13 :=
    small_s_upper (q (i+4)) (s (i+4)) (carry q (i+5))
      (backCarry q (L+3) (i+4)) (backCarry q (L+3) (i+5))
      hQcH hQUpper (by simpa only [hQAtT,Nat.add_assoc] using hQMapH)
  exact ⟨hWhole,hSixteen,hUUpper,hRUpper,hQUpper,hSUpper⟩

#print axioms three_growing_zero_following_b_sixteen_fourteen_next

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenNext
