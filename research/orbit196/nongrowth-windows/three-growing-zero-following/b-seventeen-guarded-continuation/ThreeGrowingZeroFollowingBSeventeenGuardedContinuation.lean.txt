import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenNext

/-!
SOURCE_ONLY_UNCOMPILED.
The exact full59 B D_T=17 successor is reused once. This adds only the
named SAME DoubleLowGuard at I=i+5, giving full60. No guard at H=i+4
is assumed or used. The retained F9/F18 histories are not conflated.
The SAME grower maps exclude I=L, then force F_I2/11,A_I6,E_I9,D_I1.
All three surviving R/Q/S rows and their S/V carry profiles remain explicit.
Only the F_I2 arm gains strict I+1<L; the F_I11 boundary is retained.
No actual196 occurrence, global contradiction, native result, or finite search.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenGuardedContinuation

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

private theorem small_large_low_one (x l c : Nat)
    (hX : 10≤x) (hBit : c≤1) (hUpper : x+l≤10*c+9) : c=1 := by
  omega

private theorem small_large_back_one (x b n : Nat)
    (hX : 10≤x) (hBit : b≤1) (hUpper : x+n≤10*b+9) : b=1 := by
  omega

private theorem small_reflected_zero_bound (x b : Nat)
    (hUpper : x+b≤10*0+9) : x≤9 := by
  omega

private theorem small_one_to_small (x y c b : Nat)
    (hy : y≤9) (hc : c≤1) (hb : b≤1)
    (hLow : 10*c≤x+1) (hUpper : x+1≤10*c+9)
    (hMap : y+10*c=2*x+1+b) :
    x≤4 ∨ x=9 := by
  omega

private theorem small_two_input_choices (x y c b : Nat)
    (hx : x≤4 ∨ x=9) (hy : y≤4 ∨ y=9) (hb : b≤1)
    (hLow : 10*c≤x+1) (hUpper : x+1≤10*c+9)
    (hMap : y+10*c=2*x+1+b) :
    x=0 ∨ x=1 ∨ x=4 ∨ x=9 := by
  omega

private theorem small_nine_step (y c b : Nat)
    (hy : y≤9) (hc : c≤1) (hb : b≤1)
    (hUpper : 9+1≤10*c+9)
    (hMap : y+10*c=2*9+1+b) :
    y=9 ∧ c=1 ∧ b=0 := by
  omega

private theorem small_nine_to_eighteen (q c b : Nat)
    (hq : q≤18) (hLow : 10*c≤9+0)
    (hMap : q+10*c=2*9+0+b) :
    q=18 ∧ c=0 ∧ b=0 := by
  omega

private theorem small_equal_offset (c b : Nat) (h : c=c+b) : b=0 := by
  omega

private theorem small_back_below_nine (x b n : Nat)
    (hx : x≤8) (hn : n≤1) (h : 10*b≤x+n) : b=0 := by
  omega

private theorem small_sixteen_to_v (v b : Nat)
    (h : v+10*(1+1)=2*16+1+b) : v=13+b := by
  omega

private theorem small_guard_h_equiv (b c : Nat) :
    _root_.Direct196Nongrowth.DoubleLowGuard 16 (1+b) (1+c) ↔
      2*b+c≤2 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard
  omega

private theorem admissible_last (a : Nat → Nat) (L : Nat)
    (ha : Admissible (L+1) a) : a L=a 0 := by
  have h := ha.2.2.2.1 L (Nat.lt_succ_self L)
  simpa only [Nat.add_sub_cancel,Nat.sub_self] using h

private theorem scalar_i_room (L i : Nat)
    (h : i+4<L) (hne : i+5≠L) : i+5<L := by
  omega

private theorem small_guard_low_one (x b c : Nat)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard x (1+b) c) :
    x%5≠2 ∧ x%5≠3 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  constructor <;> intro hBad <;> omega

private theorem small_v_thirteen_bound (v b : Nat)
    (h : v=13+b) : 10≤v := by
  omega

private theorem scalar_i_indices (L i : Nat) (h : i+4<L) :
    0<i+5 ∧ i+5≤L ∧ i+5<L+1 ∧ i+5<L+2 ∧
    i+5<L+3 ∧ i+5<L+4 ∧ (i+5)-1=i+4 := by
  omega

private theorem scalar_i_boundary_reflection (L i : Nat)
    (h : i+5=L) : L-1-(i+4)=0 := by
  omega

private theorem scalar_j_room (L i : Nat)
    (h : i+5<L) (hne : i+6≠L) : i+6<L := by
  omega

private theorem small_high_to_nine (x y c b : Nat)
    (hx : x=4 ∨ x=9) (hy : y≤9) (hc : c≤1) (hb : b≤1)
    (hLow : 10*c≤x+1) (hUpper : x+1≤10*c+9)
    (hMap : y+10*c=2*x+1+b) : y=9 := by
  omega

private theorem small_zero_or_one (x : Nat)
    (hx : x=0 ∨ x=1 ∨ x=4 ∨ x=9) (hne : ¬(x=4 ∨ x=9)) :
    x=0 ∨ x=1 := by
  omega

private theorem small_q_to_eighteen (s : Nat)
    (h : s+10*(1+1)=18+18+1+1) : s=18 := by
  omega

private theorem small_e_eleven_inverse (e d c b n : Nat)
    (hCol : ScalarColumn e 1 c b n)
    (hd : d=0 ∨ d=1)
    (hMap : d+10*(c+1)=e+11+1+b) :
    d=1 ∧ e=9 ∧ c=1 ∧ b=0 ∧ n=0 := by
  rcases hCol with ⟨he,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_a_twelve_inverse (a c b n : Nat)
    (hCol : ScalarColumn a 1 c b n)
    (hMap : 9+10*(c+1)=a+12+1+b) :
    a=6 ∨ a=15 := by
  rcases hCol with ⟨ha,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_outer_incompatible (f a c : Nat)
    (hf : f=4 ∨ f=13) (ha : a=6 ∨ a=15)
    (hOuter : a+10*c=f+1) : False := by
  omega

private theorem small_f_normalize_four (a c f b : Nat)
    (hMap : a+10*(c+1)=f+13+1+b) :
    a+10*c=f+4+b := by
  omega

private theorem small_f_i_inverse (f a l c b n : Nat)
    (hCol : ScalarColumn f l c b n) (ha : a=6 ∨ a=15)
    (hMap : a+10*c=f+4+b) :
    a=6 ∧ ((f=2 ∧ c=0 ∧ b=0) ∨ (f=11 ∧ c=1 ∧ b=1)) := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_outgoing_zero (x c : Nat)
    (hx : x≤9) (h : 10*c≤x) : c=0 := by
  omega

private theorem small_three_or_four (u b : Nat)
    (hb : b≤1) (hMap : u+10*0=2*1+1+b) : u=3 ∨ u=4 := by
  omega

private theorem small_r_seven_balance (r b : Nat)
    (hMap : r+10*0=2*3+1+b) : r=7+b := by
  omega

private theorem small_r_lower (r b : Nat)
    (h : r=7+b) : 7≤r := by
  omega

private theorem small_q_fourteen_lower (r q b : Nat)
    (hr : 7≤r) (h : q=2*r+b) : 14≤q := by
  omega

private theorem small_qs_equal (q s : Nat)
    (h : s+10*(1+1)=q+18+1+1) : s=q := by
  omega

private theorem small_i_rows (r q s b c : Nat)
    (hb : b≤1) (hc : c≤1)
    (hR : r=7+b) (hQ : q=2*r+c) (hS : s=q) (hResidue : s%5≠2) :
    (r=7 ∧ q=14 ∧ s=14 ∧ b=0 ∧ c=0) ∨
    (r=7 ∧ q=15 ∧ s=15 ∧ b=0 ∧ c=1) ∨
    (r=8 ∧ q=16 ∧ s=16 ∧ b=1 ∧ c=0) := by
  omega

private theorem small_v_at_least_nine (s v b : Nat)
    (hs : 14≤s) (h : v+10*(1+1)=2*s+1+b) : 9≤v := by
  omega

private theorem small_nine_low_one (v c : Nat)
    (hv : 9≤v) (hc : c≤1) (hUpper : v+1≤10*c+9) : c=1 := by
  omega

private theorem small_fourteen_v (v b : Nat)
    (h : v+10*(1+1)=2*14+1+b) : v=9+b := by
  omega

private theorem small_fifteen_v (v b : Nat)
    (h : v+10*(1+1)=2*15+1+b) : v=11+b := by
  omega

private theorem small_bit_cases (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by
  omega

private theorem small_nine_reflected_equal (b n : Nat)
    (hb : b≤1) (hn : n≤1)
    (hLow : 10*b≤9+n) (hUpper : 9+n≤10*b+9) : b=n := by
  omega

private theorem small_v_eleven_lower (v b : Nat)
    (h : v=11+b) : 10≤v := by
  omega

theorem three_growing_zero_following_b_seventeen_guarded_continuation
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
    (hDSeventeen : d (i+3)=17)
    (hGuardI : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
      (carry s (i+5)+backCarry s (L+4) (i+6))
      (carry v (i+5)+backCarry v (L+4) (i+6))) :
    i+5<L ∧ v (i+4)=14 ∧
    (a (i+5)=6 ∧ e (i+5)=9 ∧ d (i+5)=1 ∧ u (i+5)=3) ∧
    ((f (i+4)=4 ∧ carry f (i+5)=0 ∧ backCarry f L (i+4)=0) ∨
     (f (i+4)=13 ∧ carry f (i+5)=1 ∧ backCarry f L (i+4)=1)) ∧
    ((f (i+5)=2 ∧ carry f (i+6)=0 ∧ backCarry f L (i+5)=0 ∧ i+6<L) ∨
     (f (i+5)=11 ∧ carry f (i+6)=1 ∧ backCarry f L (i+5)=1)) ∧
    ((r (i+5)=7 ∧ q (i+5)=14 ∧ s (i+5)=14 ∧
      backCarry u (L+3) (i+6)=0 ∧ backCarry r (L+3) (i+6)=0) ∨
     (r (i+5)=7 ∧ q (i+5)=15 ∧ s (i+5)=15 ∧
      backCarry u (L+3) (i+6)=0 ∧ backCarry r (L+3) (i+6)=1) ∨
     (r (i+5)=8 ∧ q (i+5)=16 ∧ s (i+5)=16 ∧
      backCarry u (L+3) (i+6)=1 ∧ backCarry r (L+3) (i+6)=0)) ∧
    (carry a (i+5)=1 ∧ carry e (i+5)=1 ∧
      carry d (i+5)=1 ∧ carry u (i+5)=1 ∧ carry r (i+5)=0 ∧
      carry q (i+5)=1 ∧ carry s (i+5)=1 ∧ carry v (i+5)=1) ∧
    (backCarry a (L+1) (i+5)=0 ∧ backCarry e (L+2) (i+5)=0 ∧
      backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=0 ∧
      backCarry r (L+3) (i+5)=0 ∧ backCarry q (L+3) (i+5)=1 ∧
      backCarry s (L+4) (i+5)=1) ∧
    (carry a (i+6)=0 ∧ carry e (i+6)=1 ∧
      carry d (i+6)=0 ∧ carry u (i+6)=0 ∧ carry r (i+6)=0 ∧
      carry q (i+6)=1 ∧ carry s (i+6)=1 ∧ carry v (i+6)=1 ∧
      backCarry e (L+2) (i+6)=0 ∧ backCarry d (L+3) (i+6)=0) ∧
    ((s (i+5)=14 ∧
      ((backCarry s (L+4) (i+6)=0 ∧ v (i+5)=9 ∧
        backCarry v (L+4) (i+5)=backCarry v (L+4) (i+6)) ∨
       (backCarry s (L+4) (i+6)=1 ∧ v (i+5)=10 ∧
        backCarry v (L+4) (i+5)=1))) ∨
     (s (i+5)=15 ∧ v (i+5)=11+backCarry s (L+4) (i+6) ∧
        backCarry v (L+4) (i+5)=1) ∨
     (s (i+5)=16 ∧ v (i+5)=13+backCarry s (L+4) (i+6) ∧
        backCarry v (L+4) (i+5)=1 ∧
        2*backCarry s (L+4) (i+6)+backCarry v (L+4) (i+6)≤2)) := by
  have hParent :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenNext.three_growing_zero_following_b_seventeen_next
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
      u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      hQPrev hFutureLow hFutureBack hResidue
      v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue
      hQEleven hFollowingGuard hDSeventeen
  rcases hParent with
    ⟨hHRoom,_hTrow,_hFHistory,hFHCase,hHrow,_hLowH,hBackH,hLowI,_hGuardH⟩
  rcases hHrow with ⟨hAH,hEH,_hDH,_hUH,_hRH,hQH,_hSH,hVH⟩
  rcases hBackH with ⟨hBAH,hBEH,_hBDH,_hBUH,_hBRH,hBQH,_hBSH,_hBVH⟩
  rcases hLowI with ⟨hLAI,hLEI,hLDI,hLUI,hLRI,hLQI,hLSI,hLVI,hBDI,hBUI,hBRI⟩
  rcases scalar_i_indices L i hHRoom with
    ⟨hIPos,_hILe,hAIR,hEIR,hDIR,hSIR,hIPred⟩
  have hAcI := column_constraints a (L+1) (i+5) ha hAIR
  have hEcI := column_constraints e (L+2) (i+5) he hEIR
  have hDcI := column_constraints d (L+3) (i+5) hd hDIR
  have hUcI := column_constraints u (L+3) (i+5) hu hDIR
  have hRcI := column_constraints r (L+3) (i+5) hr hDIR
  have hQcI := column_constraints q (L+3) (i+5) hq hDIR
  have hScI := column_constraints s (L+4) (i+5) hs hSIR
  have hVcI := column_constraints v (L+4) (i+5) hv hSIR
  have hDUpper : d (i+5)≤9 :=
    small_reflected_zero_bound (d (i+5)) (backCarry d (L+3) (i+6))
      (by simpa only [hBDI] using hDcI.2.2.2.2.2.2.2.2)
  have hUUpper : u (i+5)≤9 :=
    small_reflected_zero_bound (u (i+5)) (backCarry u (L+3) (i+6))
      (by simpa only [hBUI] using hUcI.2.2.2.2.2.2.2.2)
  have hRUpper : r (i+5)≤9 :=
    small_reflected_zero_bound (r (i+5)) (backCarry r (L+3) (i+6))
      (by simpa only [hBRI] using hRcI.2.2.2.2.2.2.2.2)
  have hDMapI : u (i+5)+10*carry d (i+6)=
      2*d (i+5)+1+backCarry d (L+3) (i+6) := by
    have h := nongrowing_balance d (L+3) (i+5) hd hDIR hDNG
    rw [hDU (i+5) hDIR] at h
    simpa only [hLDI,hBDI,Nat.add_zero,Nat.add_assoc] using h
  have hUMapI : r (i+5)+10*carry u (i+6)=
      2*u (i+5)+1+backCarry u (L+3) (i+6) := by
    have h := nongrowing_balance u (L+3) (i+5) hu hDIR hUNG
    rw [hUR (i+5) hDIR] at h
    simpa only [hLUI,hBUI,Nat.add_zero,Nat.add_assoc] using h
  have hRMapI : q (i+5)+10*carry r (i+6)=
      2*r (i+5)+0+backCarry r (L+3) (i+6) := by
    have h := nongrowing_balance r (L+3) (i+5) hr hDIR hRNG
    rw [hRQ (i+5) hDIR] at h
    simpa only [hLRI,hBRI,Nat.add_zero,Nat.add_assoc] using h
  have hQMapI : s (i+5)+10*(carry q (i+6)+1)=
      q (i+5)+18+1+backCarry q (L+3) (i+5) := by
    have h := growing_balance q (L+3) (i+5) hq hIPos hDIR hQG
    rw [hQS (i+5) hDIR] at h
    simpa only [hIPred,hQH,hLQI,hBQH,Nat.add_assoc] using h
  have hDChoice : d (i+5)≤4 ∨ d (i+5)=9 :=
    small_one_to_small (d (i+5)) (u (i+5)) (carry d (i+6))
      (backCarry d (L+3) (i+6)) hUUpper hDcI.2.2.1 hDcI.2.2.2.2.1
      (by simpa only [hLDI] using hDcI.2.2.2.2.2.1)
      (by simpa only [hLDI] using hDcI.2.2.2.2.2.2.1) hDMapI
  have hUChoice : u (i+5)≤4 ∨ u (i+5)=9 :=
    small_one_to_small (u (i+5)) (r (i+5)) (carry u (i+6))
      (backCarry u (L+3) (i+6)) hRUpper hUcI.2.2.1 hUcI.2.2.2.2.1
      (by simpa only [hLUI] using hUcI.2.2.2.2.2.1)
      (by simpa only [hLUI] using hUcI.2.2.2.2.2.2.1) hUMapI
  have hDChoices : d (i+5)=0 ∨ d (i+5)=1 ∨ d (i+5)=4 ∨ d (i+5)=9 :=
    small_two_input_choices (d (i+5)) (u (i+5)) (carry d (i+6))
      (backCarry d (L+3) (i+6)) hDChoice hUChoice hDcI.2.2.2.2.1
      (by simpa only [hLDI] using hDcI.2.2.2.2.2.1)
      (by simpa only [hLDI] using hDcI.2.2.2.2.2.2.1) hDMapI
  have hResidueI : s (i+5)%5≠2 ∧ s (i+5)%5≠3 :=
    small_guard_low_one (s (i+5)) (backCarry s (L+4) (i+6))
      (1+backCarry v (L+4) (i+6))
      (by simpa only [hLSI,hLVI] using hGuardI)
  have hRNotNine : r (i+5)=9 → False := by
    intro hRNine
    rcases small_nine_to_eighteen (q (i+5)) (carry r (i+6))
        (backCarry r (L+3) (i+6)) hQcI.1
        (by simpa only [hRNine,hLRI] using hRcI.2.2.2.2.2.1)
        (by simpa only [hRNine] using hRMapI) with ⟨hQEighteen,_hLRJ,_hBRJ⟩
    have hLQJ : carry q (i+6)=1 :=
      small_large_low_one (q (i+5)) (carry q (i+5)) (carry q (i+6))
        (by simpa only [hQEighteen] using (by decide : (10 : Nat)≤18))
        hQcI.2.2.1 hQcI.2.2.2.2.2.2.1
    have hBQI : backCarry q (L+3) (i+5)=1 :=
      small_large_back_one (q (i+5)) (backCarry q (L+3) (i+5))
        (backCarry q (L+3) (i+6))
        (by simpa only [hQEighteen] using (by decide : (10 : Nat)≤18))
        hQcI.2.2.2.1 hQcI.2.2.2.2.2.2.2.2
    have hSEighteen : s (i+5)=18 :=
      small_q_to_eighteen (s (i+5))
        (by simpa only [hQEighteen,hLQJ,hBQI] using hQMapI)
    apply hResidueI.2
    simpa only [hSEighteen] using (by decide : (18 : Nat)%5=3)
  have hUNotHigh : u (i+5)=4 ∨ u (i+5)=9 → False := by
    intro hHigh
    exact hRNotNine (small_high_to_nine (u (i+5)) (r (i+5))
      (carry u (i+6)) (backCarry u (L+3) (i+6))
      hHigh hRUpper hUcI.2.2.1 hUcI.2.2.2.2.1
      (by simpa only [hLUI] using hUcI.2.2.2.2.2.1)
      (by simpa only [hLUI] using hUcI.2.2.2.2.2.2.1) hUMapI)
  have hDNotHigh : ¬(d (i+5)=4 ∨ d (i+5)=9) := by
    intro hHigh
    have hUNine := small_high_to_nine (d (i+5)) (u (i+5))
      (carry d (i+6)) (backCarry d (L+3) (i+6))
      hHigh hUUpper hDcI.2.2.1 hDcI.2.2.2.2.1
      (by simpa only [hLDI] using hDcI.2.2.2.2.2.1)
      (by simpa only [hLDI] using hDcI.2.2.2.2.2.2.1) hDMapI
    exact hUNotHigh (Or.inr hUNine)
  have hDZeroOne : d (i+5)=0 ∨ d (i+5)=1 :=
    small_zero_or_one (d (i+5)) hDChoices hDNotHigh
  have hEMapI : d (i+5)+10*(carry e (i+6)+1)=
      e (i+5)+11+1+backCarry e (L+2) (i+5) := by
    have h := growing_balance e (L+2) (i+5) he hIPos hEIR hEG
    rw [hED (i+5) hEIR] at h
    simpa only [hIPred,hEH,hLEI,hBEH,Nat.add_assoc] using h
  rcases small_e_eleven_inverse (e (i+5)) (d (i+5))
      (carry e (i+6)) (backCarry e (L+2) (i+5)) (backCarry e (L+2) (i+6))
      (by simpa only [hLEI] using hEcI) hDZeroOne hEMapI with
      ⟨hDI,hEI,hLEJ,hBEI,hBEJ⟩
  have hAMapI : e (i+5)+10*(carry a (i+6)+1)=
      a (i+5)+12+1+backCarry a (L+1) (i+5) := by
    have h := growing_balance a (L+1) (i+5) ha hIPos hAIR hAG
    rw [hAE (i+5) hAIR] at h
    simpa only [hIPred,hAH,hLAI,hBAH,Nat.add_assoc] using h
  have hAChoices : a (i+5)=6 ∨ a (i+5)=15 :=
    small_a_twelve_inverse (a (i+5)) (carry a (i+6))
      (backCarry a (L+1) (i+5)) (backCarry a (L+1) (i+6))
      (by simpa only [hLAI] using hAcI)
      (by simpa only [hEI] using hAMapI)
  have hINe : i+5≠L := by
    intro hEq
    have hReflect := hf.2.2.2.1 (i+4) hHRoom
    rw [scalar_i_boundary_reflection L i hEq] at hReflect
    have hFZeroCases : f 0=4 ∨ f 0=13 := by
      rcases hFHCase with hFour | hThirteen
      · exact Or.inl (hReflect.symm.trans hFour.1)
      · exact Or.inr (hReflect.symm.trans hThirteen.1)
    have hALast : a L=a 0 := admissible_last a L ha
    have hAIZero : a (i+5)=a 0 := by simpa only [hEq] using hALast
    have hAZeroCases : a 0=6 ∨ a 0=15 := by
      rcases hAChoices with hSix | hFifteen
      · exact Or.inl (hAIZero.symm.trans hSix)
      · exact Or.inr (hAIZero.symm.trans hFifteen)
    have hAOuter := next_column_overflow_outer f L hf.1 hFG
    rw [hFA 0 hf.1] at hAOuter
    exact small_outer_incompatible (f 0) (a 0) (carry f 1)
      hFZeroCases hAZeroCases hAOuter
  have hIRoom : i+5<L := scalar_i_room L i hHRoom hINe
  have hFcI := column_constraints f L (i+5) hf hIRoom
  have hFHPhase :
      (f (i+4)=4 ∧ carry f (i+5)=0 ∧ backCarry f L (i+4)=0) ∨
      (f (i+4)=13 ∧ carry f (i+5)=1 ∧ backCarry f L (i+4)=1) := by
    rcases hFHCase with hFour | hThirteen
    · exact Or.inl ⟨hFour.1,hFour.2.1,hFour.2.2.1⟩
    · exact Or.inr hThirteen
  have hFMapI : a (i+5)+10*carry f (i+6)=
      f (i+5)+4+backCarry f L (i+5) := by
    have h := growing_balance f L (i+5) hf hIPos hIRoom hFG
    rw [hFA (i+5) hIRoom] at h
    rcases hFHPhase with hFour | hThirteen
    · rcases hFour with ⟨hFH,hLFI,hBFH⟩
      simpa only [hIPred,hFH,hLFI,hBFH,Nat.add_zero,Nat.add_assoc] using h
    · rcases hThirteen with ⟨hFH,hLFI,hBFH⟩
      exact small_f_normalize_four (a (i+5)) (carry f (i+6))
        (f (i+5)) (backCarry f L (i+5))
        (by simpa only [hIPred,hFH,hLFI,hBFH,Nat.add_assoc] using h)
  rcases small_f_i_inverse (f (i+5)) (a (i+5))
      (carry f (i+5)) (carry f (i+6))
      (backCarry f L (i+5)) (backCarry f L (i+6))
      hFcI hAChoices hFMapI with ⟨hAI,hFICases⟩
  have hLAJ : carry a (i+6)=0 :=
    small_outgoing_zero (6+1) (carry a (i+6))
      (by decide)
      (by simpa only [hAI,hLAI] using hAcI.2.2.2.2.2.1)
  have hBAI : backCarry a (L+1) (i+5)=0 :=
    small_back_below_nine (a (i+5)) (backCarry a (L+1) (i+5))
      (backCarry a (L+1) (i+6))
      (by simpa only [hAI] using (by decide : (6 : Nat)≤8))
      hAcI.2.2.2.2.1 hAcI.2.2.2.2.2.2.2.1
  have hLDJ : carry d (i+6)=0 :=
    small_outgoing_zero (1+1) (carry d (i+6))
      (by decide)
      (by simpa only [hDI,hLDI] using hDcI.2.2.2.2.2.1)
  have hUCases : u (i+5)=3 ∨ u (i+5)=4 :=
    small_three_or_four (u (i+5)) (backCarry d (L+3) (i+6))
      hDcI.2.2.2.2.1
      (by simpa only [hDI,hLDJ] using hDMapI)
  have hUI : u (i+5)=3 := by
    rcases hUCases with hThree | hFour
    · exact hThree
    · exact False.elim (hUNotHigh (Or.inl hFour))
  have hBDJ : backCarry d (L+3) (i+6)=0 :=
    small_equal_offset 3 (backCarry d (L+3) (i+6))
      (by simpa only [hUI,hDI,hLDJ,Nat.mul_zero,Nat.add_zero] using hDMapI)
  have hLUJ : carry u (i+6)=0 :=
    small_outgoing_zero (3+1) (carry u (i+6))
      (by decide)
      (by simpa only [hUI,hLUI] using hUcI.2.2.2.2.2.1)
  have hRBalance : r (i+5)=7+backCarry u (L+3) (i+6) :=
    small_r_seven_balance (r (i+5)) (backCarry u (L+3) (i+6))
      (by simpa only [hUI,hLUJ] using hUMapI)
  have hRLower : 7≤r (i+5) :=
    small_r_lower (r (i+5)) (backCarry u (L+3) (i+6)) hRBalance
  have hLRJ : carry r (i+6)=0 :=
    small_outgoing_zero (r (i+5)+0) (carry r (i+6))
      (by simpa only [Nat.add_zero] using hRUpper)
      (by simpa only [hLRI] using hRcI.2.2.2.2.2.1)
  have hQBalance : q (i+5)=2*r (i+5)+backCarry r (L+3) (i+6) := by
    simpa only [hLRJ,Nat.mul_zero,Nat.add_zero] using hRMapI
  have hQLower : 14≤q (i+5) :=
    small_q_fourteen_lower (r (i+5)) (q (i+5))
      (backCarry r (L+3) (i+6)) hRLower hQBalance
  have hQTen : 10≤q (i+5) :=
    Nat.le_trans (by decide : (10 : Nat)≤14) hQLower
  have hLQJ : carry q (i+6)=1 :=
    small_large_low_one (q (i+5)) (carry q (i+5)) (carry q (i+6))
      hQTen hQcI.2.2.1 hQcI.2.2.2.2.2.2.1
  have hBQI : backCarry q (L+3) (i+5)=1 :=
    small_large_back_one (q (i+5)) (backCarry q (L+3) (i+5))
      (backCarry q (L+3) (i+6))
      hQTen hQcI.2.2.2.1 hQcI.2.2.2.2.2.2.2.2
  have hSQ : s (i+5)=q (i+5) :=
    small_qs_equal (q (i+5)) (s (i+5))
      (by simpa only [hLQJ,hBQI] using hQMapI)
  have hRows :=
    small_i_rows (r (i+5)) (q (i+5)) (s (i+5))
      (backCarry u (L+3) (i+6)) (backCarry r (L+3) (i+6))
      hUcI.2.2.2.2.1 hRcI.2.2.2.2.1
      hRBalance hQBalance hSQ hResidueI.1
  have hSLower : 14≤s (i+5) := by
    rw [hSQ]
    exact hQLower
  have hSTen : 10≤s (i+5) :=
    Nat.le_trans (by decide : (10 : Nat)≤14) hSLower
  have hLSJ : carry s (i+6)=1 :=
    small_large_low_one (s (i+5)) (carry s (i+5)) (carry s (i+6))
      hSTen hScI.2.2.1 hScI.2.2.2.2.2.2.1
  have hBSI : backCarry s (L+4) (i+5)=1 :=
    small_large_back_one (s (i+5)) (backCarry s (L+4) (i+5))
      (backCarry s (L+4) (i+6))
      hSTen hScI.2.2.2.1 hScI.2.2.2.2.2.2.2.2
  have hVHFourteen : v (i+4)=14 := by simpa only [hBSI] using hVH
  have hSMapI : v (i+5)+10*(1+1)=
      2*s (i+5)+1+backCarry s (L+4) (i+6) := by
    have h := nongrowing_balance s (L+4) (i+5) hs hSIR hSNG
    rw [hSV (i+5) hSIR] at h
    simpa only [hLSJ,hBSI,hLSI] using h
  have hVLower : 9≤v (i+5) :=
    small_v_at_least_nine (s (i+5)) (v (i+5))
      (backCarry s (L+4) (i+6)) hSLower hSMapI
  have hLVJ : carry v (i+6)=1 :=
    small_nine_low_one (v (i+5)) (carry v (i+6)) hVLower hVcI.2.2.1
      (by simpa only [hLVI] using hVcI.2.2.2.2.2.2.1)
  have hSVProfile :
      (s (i+5)=14 ∧
        ((backCarry s (L+4) (i+6)=0 ∧ v (i+5)=9 ∧
          backCarry v (L+4) (i+5)=backCarry v (L+4) (i+6)) ∨
         (backCarry s (L+4) (i+6)=1 ∧ v (i+5)=10 ∧
          backCarry v (L+4) (i+5)=1))) ∨
      (s (i+5)=15 ∧ v (i+5)=11+backCarry s (L+4) (i+6) ∧
          backCarry v (L+4) (i+5)=1) ∨
      (s (i+5)=16 ∧ v (i+5)=13+backCarry s (L+4) (i+6) ∧
          backCarry v (L+4) (i+5)=1 ∧
          2*backCarry s (L+4) (i+6)+backCarry v (L+4) (i+6)≤2) := by
    rcases hRows with hFourteen | hFifteen | hSixteen
    · have hSFourteen : s (i+5)=14 := hFourteen.2.2.1
      have hVFormula : v (i+5)=9+backCarry s (L+4) (i+6) :=
        small_fourteen_v (v (i+5)) (backCarry s (L+4) (i+6))
          (by simpa only [hSFourteen] using hSMapI)
      refine Or.inl ⟨hSFourteen,?_⟩
      rcases small_bit_cases (backCarry s (L+4) (i+6)) hScI.2.2.2.2.1 with hZero | hOne
      · have hVNine : v (i+5)=9 := by simpa only [hZero,Nat.add_zero] using hVFormula
        have hEqual : backCarry v (L+4) (i+5)=backCarry v (L+4) (i+6) :=
          small_nine_reflected_equal (backCarry v (L+4) (i+5))
            (backCarry v (L+4) (i+6)) hVcI.2.2.2.1 hVcI.2.2.2.2.1
            (by simpa only [hVNine] using hVcI.2.2.2.2.2.2.2.1)
            (by simpa only [hVNine] using hVcI.2.2.2.2.2.2.2.2)
        exact Or.inl ⟨hZero,hVNine,hEqual⟩
      · have hVTen : v (i+5)=10 := by simpa only [hOne] using hVFormula
        have hBVI : backCarry v (L+4) (i+5)=1 :=
          small_large_back_one (v (i+5)) (backCarry v (L+4) (i+5))
            (backCarry v (L+4) (i+6))
            (by simpa only [hVTen] using (Nat.le_refl 10))
            hVcI.2.2.2.1 hVcI.2.2.2.2.2.2.2.2
        exact Or.inr ⟨hOne,hVTen,hBVI⟩
    · have hSFifteen : s (i+5)=15 := hFifteen.2.2.1
      have hVFormula : v (i+5)=11+backCarry s (L+4) (i+6) :=
        small_fifteen_v (v (i+5)) (backCarry s (L+4) (i+6))
          (by simpa only [hSFifteen] using hSMapI)
      have hBVI : backCarry v (L+4) (i+5)=1 :=
        small_large_back_one (v (i+5)) (backCarry v (L+4) (i+5))
          (backCarry v (L+4) (i+6))
          (small_v_eleven_lower (v (i+5)) (backCarry s (L+4) (i+6)) hVFormula)
          hVcI.2.2.2.1 hVcI.2.2.2.2.2.2.2.2
      exact Or.inr (Or.inl ⟨hSFifteen,hVFormula,hBVI⟩)
    · have hSSixteen : s (i+5)=16 := hSixteen.2.2.1
      have hVFormula : v (i+5)=13+backCarry s (L+4) (i+6) :=
        small_sixteen_to_v (v (i+5)) (backCarry s (L+4) (i+6))
          (by simpa only [hSSixteen] using hSMapI)
      have hBVI : backCarry v (L+4) (i+5)=1 :=
        small_large_back_one (v (i+5)) (backCarry v (L+4) (i+5))
          (backCarry v (L+4) (i+6))
          (small_v_thirteen_bound (v (i+5)) (backCarry s (L+4) (i+6)) hVFormula)
          hVcI.2.2.2.1 hVcI.2.2.2.2.2.2.2.2
      have hGuardBits : 2*backCarry s (L+4) (i+6)+backCarry v (L+4) (i+6)≤2 :=
        (small_guard_h_equiv (backCarry s (L+4) (i+6)) (backCarry v (L+4) (i+6))).mp
          (by simpa only [hSSixteen,hLSI,hLVI] using hGuardI)
      exact Or.inr (Or.inr ⟨hSSixteen,hVFormula,hBVI,hGuardBits⟩)
  have hFIOutput :
      (f (i+5)=2 ∧ carry f (i+6)=0 ∧ backCarry f L (i+5)=0 ∧ i+6<L) ∨
      (f (i+5)=11 ∧ carry f (i+6)=1 ∧ backCarry f L (i+5)=1) := by
    rcases hFICases with hTwo | hEleven
    · have hJNe : i+6≠L := by
        intro hEq
        have hEndZero : carry f L=0 := by simpa only [hEq] using hTwo.2.1
        exact Nat.one_ne_zero (hFG.symm.trans hEndZero)
      exact Or.inl ⟨hTwo.1,hTwo.2.1,hTwo.2.2,scalar_j_room L i hIRoom hJNe⟩
    · exact Or.inr hEleven
  exact ⟨hIRoom,hVHFourteen,
    ⟨hAI,hEI,hDI,hUI⟩,hFHPhase,hFIOutput,hRows,
    ⟨hLAI,hLEI,hLDI,hLUI,hLRI,hLQI,hLSI,hLVI⟩,
    ⟨hBAI,hBEI,hBDI,hBUI,hBRI,hBQI,hBSI⟩,
    ⟨hLAJ,hLEJ,hLDJ,hLUJ,hLRJ,hLQJ,hLSJ,hLVJ,hBEJ,hBDJ⟩,
    hSVProfile⟩

#print axioms three_growing_zero_following_b_seventeen_guarded_continuation

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenGuardedContinuation
