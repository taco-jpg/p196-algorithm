import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBGuardedCorrelation

/-!
SOURCE_ONLY_UNCOMPILED.
The literal B full58 frame plus D_T=17, T=i+3. The SAME grower maps
force strict H=i+4 room even in the retained F18 branch, then one
correlated H row. No guard at H is assumed. Its exact bit condition is
returned as an equivalence, not supplied as a new premise.
All arithmetic solvers are confined to small scalar declarations.
No native execution, finite search, old gate, or physical occurrence is claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenNext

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

private theorem scalar_h_indices (L i : Nat) (h : i+2<L) :
    0<i+3 ∧ 0<i+4 ∧ i+3≤L ∧ i+3<L+1 ∧ i+3<L+2 ∧
    i+4<L+2 ∧ i+4<L+3 ∧ i+4<L+4 ∧
    (i+3)-1=i+2 ∧ (i+4)-1=i+3 := by
  omega

private theorem scalar_t_room (L i : Nat)
    (h : i+3≤L) (hne : i+3≠L) : i+3<L := by
  omega

private theorem scalar_a_h_room (L i : Nat)
    (h : i+3<L) : i+4<L+1 := by
  omega

private theorem scalar_h_room (L i : Nat)
    (h : i+3<L) (hne : i+4≠L) : i+4<L := by
  omega

private theorem scalar_i_room (L i : Nat)
    (h : i+4<L) (hne : i+5≠L) : i+5<L := by
  omega

private theorem scalar_boundary_reflection (L i : Nat)
    (h : i+4=L) : L-1-(i+3)=0 := by
  omega

private theorem small_outer_bound (a c x o : Nat)
    (ho : o≤9) (hOuter : a+10*c=x+1) (hColumn : o+10*c=x) :
    a≤10 := by
  omega

private theorem small_outer_seventeen (a c : Nat)
    (ha : a≤10) (h : a+10*c=18) : a=8 := by
  omega

private theorem small_not_seventeen (a : Nat)
    (ha : a≤10) (h : a=17) : False := by
  omega

private theorem small_three_of_bound (a : Nat)
    (h : a=3 ∨ a=12) (ha : a≤10) : a=3 := by
  omega

private theorem small_add_ten (e : Nat) (h : e+10=17) : e=7 := by
  omega

private theorem small_equal_offset (c b : Nat) (h : c=c+b) : b=0 := by
  omega

private theorem small_q_low (c : Nat) (h : 16+9*c=16+9) : c=1 := by
  omega

private theorem small_back_below_nine (x b n : Nat)
    (hx : x≤8) (hn : n≤1) (h : 10*b≤x+n) : b=0 := by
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

private theorem small_e_seven_inverse (e x c b n : Nat)
    (hCol : ScalarColumn e 0 c b n)
    (hx : x=0 ∨ x=1 ∨ x=4 ∨ x=9)
    (hMap : x+10*c=e+7+b) :
    x=9 ∧ (e=2 ∨ e=11) := by
  rcases hCol with ⟨he,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_a_seventeen_inverse (a e c b n : Nat)
    (hCol : ScalarColumn a 1 c b n)
    (he : e=2 ∨ e=11)
    (hMap : e+10*(c+1)=a+17+1+b) :
    e=11 ∧ (a=3 ∨ a=12) := by
  rcases hCol with ⟨ha,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_eight (x : Nat) (h : 17=x+9) : x=8 := by
  omega

private theorem small_f_eighteen_predecessor (x c b n : Nat)
    (hCol : ScalarColumn x 1 c b n)
    (hMap : 17+10*(c+1)=x+18+1+b) :
    (x=8 ∧ c=0 ∧ b=0) ∨ (x=17 ∧ c=1 ∧ b=1) := by
  rcases hCol with ⟨hx,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_normalize (a c x b : Nat)
    (h : a+10*(c+1)=x+17+1+b) :
    a+10*c=x+8+b := by
  omega

private theorem small_f_h_inverse (f a l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (ha : a=3 ∨ a=12)
    (hMap : a+10*c=f+8+b) :
    a=12 ∧ ((f=4 ∧ c=0 ∧ b=0) ∨ (f=13 ∧ c=1 ∧ b=1)) := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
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

private theorem small_q_to_sixteen (s : Nat)
    (h : s+10*(1+1)=18+16+1+1) : s=16 := by
  omega

private theorem small_sixteen_to_v (v b : Nat)
    (h : v+10*(1+1)=2*16+1+b) : v=13+b := by
  omega

private theorem small_v_thirteen_bound (v b : Nat)
    (h : v=13+b) : 10≤v := by
  omega

private theorem small_v_fourteen (v : Nat)
    (h : v+10*(1+1)=2*16+1+1) : v=14 := by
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

theorem three_growing_zero_following_b_seventeen_next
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
    (hDSeventeen : d (i+3)=17) :
    i+4<L ∧
    (a (i+3)=17 ∧ e (i+3)=7 ∧ u (i+3)=14 ∧ r (i+3)=8 ∧
      q (i+3)=16 ∧ s (i+3)=16 ∧ v (i+3)=14) ∧
    ((f (i+2)=9 ∧ f (i+3)=8 ∧ carry f (i+3)=0 ∧
      backCarry f L (i+2)=0 ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
     (f (i+2)=18 ∧ carry f (i+3)=1 ∧ backCarry f L (i+2)=1 ∧
      ((f (i+3)=8 ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
       (f (i+3)=17 ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1)))) ∧
    ((f (i+4)=4 ∧ carry f (i+5)=0 ∧ backCarry f L (i+4)=0 ∧ i+5<L) ∨
     (f (i+4)=13 ∧ carry f (i+5)=1 ∧ backCarry f L (i+4)=1)) ∧
    (a (i+4)=12 ∧ e (i+4)=11 ∧ d (i+4)=9 ∧ u (i+4)=9 ∧
      r (i+4)=9 ∧ q (i+4)=18 ∧ s (i+4)=16 ∧
      v (i+4)=13+backCarry s (L+4) (i+5)) ∧
    (carry a (i+4)=1 ∧ carry e (i+4)=0 ∧
      carry d (i+4)=1 ∧ carry u (i+4)=1 ∧ carry r (i+4)=0 ∧
      carry q (i+4)=1 ∧ carry s (i+4)=1 ∧ carry v (i+4)=1) ∧
    (backCarry a (L+1) (i+4)=1 ∧ backCarry e (L+2) (i+4)=1 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=0 ∧
      backCarry r (L+3) (i+4)=0 ∧ backCarry q (L+3) (i+4)=1 ∧
      backCarry s (L+4) (i+4)=1 ∧ backCarry v (L+4) (i+4)=1) ∧
    (carry a (i+5)=1 ∧ carry e (i+5)=1 ∧
      carry d (i+5)=1 ∧ carry u (i+5)=1 ∧ carry r (i+5)=0 ∧
      carry q (i+5)=1 ∧ carry s (i+5)=1 ∧ carry v (i+5)=1 ∧
      backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=0 ∧
      backCarry r (L+3) (i+5)=0) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) ↔
      2*backCarry s (L+4) (i+5)+backCarry v (L+4) (i+5)≤2) := by
  have hParent :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBGuardedCorrelation.three_growing_zero_following_b_guarded_correlation
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
      u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      hQPrev hFutureLow hFutureBack hResidue
      v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue
      hQEleven hFollowingGuard
  rcases hParent with ⟨hAD,hFBridge,hSVIn,hIn,hMaps,hRows,hSVOut⟩
  have hTarget : u (i+3)=14 ∧ r (i+3)=8 ∧ q (i+3)=16 ∧ s (i+3)=16 := by
    rcases hRows with h15a | h15b | h16a | h16b | h17
    · exact False.elim ((by decide : (17 : Nat)≠15) (hDSeventeen.symm.trans h15a.1))
    · exact False.elim ((by decide : (17 : Nat)≠15) (hDSeventeen.symm.trans h15b.1))
    · exact False.elim ((by decide : (17 : Nat)≠16) (hDSeventeen.symm.trans h16a.1))
    · exact False.elim ((by decide : (17 : Nat)≠16) (hDSeventeen.symm.trans h16b.1))
    · exact h17.2
  rcases hTarget with ⟨hUT,hRT,hQT,hST⟩
  have hAT : a (i+3)=17 := hAD.trans hDSeventeen
  have hInverse :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingSuccessorInverse.three_growing_zero_following_successor_inverse_ports
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
      u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      hQPrev hFutureLow hFutureBack hResidue
  have hGrowT : e (i+3)=7 ∧ carry a (i+4)=1 ∧ carry e (i+4)=0 := by
    rcases hInverse.2.2 with hNine | hLarge
    · exact False.elim ((by decide : (17 : Nat)≠9)
        (hDSeventeen.symm.trans hNine.2.2.1))
    · exact ⟨small_add_ten (e (i+3))
        (by simpa only [hAT] using hLarge.2.2.1),
        hLarge.2.2.2.2.1,hLarge.2.2.2.2.2⟩
  rcases hGrowT with ⟨hET,hLAH,hLEH⟩
  have hRoomK : i+2<L :=
    (P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRoom.three_growing_nine_small_following_low_carries_and_room
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall).2.2
  rcases scalar_h_indices L i hRoomK with
    ⟨hTPos,hHPos,hTLe,hATRoom,hETRoom,hEHRoom,hDHR,hSHR,hTPred,hHPred⟩
  have hAcT := column_constraints a (L+1) (i+3) ha hATRoom
  have hEcT := column_constraints e (L+2) (i+3) he hETRoom
  have hBAT : backCarry a (L+1) (i+3)=1 :=
    small_large_back_one (a (i+3)) (backCarry a (L+1) (i+3))
      (backCarry a (L+1) (i+4))
      (by simpa only [hAT] using (by decide : (10 : Nat)≤17))
      hAcT.2.2.2.1 hAcT.2.2.2.2.2.2.2.2
  have hBET : backCarry e (L+2) (i+3)=0 :=
    small_back_below_nine (e (i+3)) (backCarry e (L+2) (i+3))
      (backCarry e (L+2) (i+4))
      (by simpa only [hET] using (by decide : (7 : Nat)≤8))
      hEcT.2.2.2.2.1 hEcT.2.2.2.2.2.2.2.1
  rcases hSVIn with
    ⟨_hLSK,_hLST,_hBSJ,_hBSK,_hVK,_hVKLo,_hVKHi,
      _hLVK,_hLVT,_hBVJ,_hBVK⟩
  rcases hIn with
    ⟨_hLDT,_hLUT,_hLRT,hLQT,_hBDT,_hBUT,_hBRT,_hBQK⟩
  rcases hMaps with
    ⟨_hDRange,hLDH,hLUH,hLRH,hDUt,hURt,hRQt,hBQt,hQSt,_hNineQt⟩
  rcases hSVOut with ⟨hLSH,hSVt,hSVcases⟩
  have hSixteen : backCarry s (L+4) (i+3)=1 ∧
      carry v (i+4)=1 ∧ backCarry v (L+4) (i+3)=1 := by
    rcases hSVcases with h9a | h9b | h1011 | h14 | h1516
    · exact False.elim ((by decide : (16 : Nat)≠9) (hST.symm.trans h9a.1))
    · exact False.elim ((by decide : (16 : Nat)≠9) (hST.symm.trans h9b.1))
    · rcases h1011.1 with h10 | h11
      · exact False.elim ((by decide : (16 : Nat)≠10) (hST.symm.trans h10))
      · exact False.elim ((by decide : (16 : Nat)≠11) (hST.symm.trans h11))
    · exact False.elim ((by decide : (16 : Nat)≠14) (hST.symm.trans h14.1))
    · rcases h1516 with ⟨_hCase,hBST,_hVLower,_hVUpper,hLVH,hBVT⟩
      exact ⟨hBST,hLVH,hBVT⟩
  rcases hSixteen with ⟨hBST,hLVH,_hBVT⟩
  have hBDH : backCarry d (L+3) (i+4)=0 :=
    small_equal_offset 34 (backCarry d (L+3) (i+4))
      (by simpa only [hUT,hDSeventeen] using hDUt)
  have hBUH : backCarry u (L+3) (i+4)=0 :=
    small_equal_offset 28 (backCarry u (L+3) (i+4))
      (by simpa only [hRT,hUT] using hURt)
  have hBRH : backCarry r (L+3) (i+4)=0 :=
    small_equal_offset 16 (backCarry r (L+3) (i+4))
      (by simpa only [hQT,hRT] using hRQt)
  have hLQH : carry q (i+4)=1 :=
    small_q_low (carry q (i+4)) (by simpa only [hST,hQT] using hQSt)
  have hBQT : backCarry q (L+3) (i+3)=1 := hBQt.trans hLQH
  have hDcH := column_constraints d (L+3) (i+4) hd hDHR
  have hUcH := column_constraints u (L+3) (i+4) hu hDHR
  have hRcH := column_constraints r (L+3) (i+4) hr hDHR
  have hQcH := column_constraints q (L+3) (i+4) hq hDHR
  have hScH := column_constraints s (L+4) (i+4) hs hSHR
  have hVcH := column_constraints v (L+4) (i+4) hv hSHR
  have hEcH := column_constraints e (L+2) (i+4) he hEHRoom
  have hDUpper : d (i+4)≤9 :=
    small_reflected_zero_bound (d (i+4)) (backCarry d (L+3) (i+5))
      (by simpa only [hBDH] using hDcH.2.2.2.2.2.2.2.2)
  have hUUpper : u (i+4)≤9 :=
    small_reflected_zero_bound (u (i+4)) (backCarry u (L+3) (i+5))
      (by simpa only [hBUH] using hUcH.2.2.2.2.2.2.2.2)
  have hRUpper : r (i+4)≤9 :=
    small_reflected_zero_bound (r (i+4)) (backCarry r (L+3) (i+5))
      (by simpa only [hBRH] using hRcH.2.2.2.2.2.2.2.2)
  have hDMapH : u (i+4)+10*carry d (i+5)=
      2*d (i+4)+1+backCarry d (L+3) (i+5) := by
    have h := nongrowing_balance d (L+3) (i+4) hd hDHR hDNG
    rw [hDU (i+4) hDHR] at h
    simpa only [hLDH,hBDH,Nat.add_zero,Nat.add_assoc] using h
  have hUMapH : r (i+4)+10*carry u (i+5)=
      2*u (i+4)+1+backCarry u (L+3) (i+5) := by
    have h := nongrowing_balance u (L+3) (i+4) hu hDHR hUNG
    rw [hUR (i+4) hDHR] at h
    simpa only [hLUH,hBUH,Nat.add_zero,Nat.add_assoc] using h
  have hDChoice : d (i+4)≤4 ∨ d (i+4)=9 :=
    small_one_to_small (d (i+4)) (u (i+4)) (carry d (i+5))
      (backCarry d (L+3) (i+5)) hUUpper hDcH.2.2.1 hDcH.2.2.2.2.1
      (by simpa only [hLDH] using hDcH.2.2.2.2.2.1)
      (by simpa only [hLDH] using hDcH.2.2.2.2.2.2.1) hDMapH
  have hUChoice : u (i+4)≤4 ∨ u (i+4)=9 :=
    small_one_to_small (u (i+4)) (r (i+4)) (carry u (i+5))
      (backCarry u (L+3) (i+5)) hRUpper hUcH.2.2.1 hUcH.2.2.2.2.1
      (by simpa only [hLUH] using hUcH.2.2.2.2.2.1)
      (by simpa only [hLUH] using hUcH.2.2.2.2.2.2.1) hUMapH
  have hDChoices : d (i+4)=0 ∨ d (i+4)=1 ∨ d (i+4)=4 ∨ d (i+4)=9 :=
    small_two_input_choices (d (i+4)) (u (i+4)) (carry d (i+5))
      (backCarry d (L+3) (i+5)) hDChoice hUChoice hDcH.2.2.2.2.1
      (by simpa only [hLDH] using hDcH.2.2.2.2.2.1)
      (by simpa only [hLDH] using hDcH.2.2.2.2.2.2.1) hDMapH
  have hEMapH : d (i+4)+10*carry e (i+5)=
      e (i+4)+7+backCarry e (L+2) (i+4) := by
    have h := growing_balance e (L+2) (i+4) he hHPos hEHRoom hEG
    rw [hED (i+4) hEHRoom] at h
    simpa only [hHPred,hET,hLEH,hBET,Nat.add_zero,Nat.add_assoc] using h
  have hEInverse := small_e_seven_inverse (e (i+4)) (d (i+4))
      (carry e (i+5)) (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
      (by simpa only [hLEH] using hEcH) hDChoices hEMapH
  rcases hEInverse with ⟨hDH,hEChoices⟩
  have hAOuter : a 0+10*carry f 1=f 0+1 := by
    have h := next_column_overflow_outer f L hf.1 hFG
    rw [hFA 0 hf.1] at h
    exact h
  have hFZero : carry f 0=0 := rfl
  have hAZeroBound : a 0≤10 :=
    small_outer_bound (a 0) (carry f 1) (f 0) (output f 0)
      (output_bounded f 0) hAOuter
      (by simpa only [hFZero,Nat.add_zero] using (column_equation f 0))
  have hALast : a L=a 0 := admissible_last a L ha
  have hTNe : i+3≠L := by
    intro hEq
    have hALastSeventeen : a L=17 := by simpa only [hEq] using hAT
    exact small_not_seventeen (a 0) hAZeroBound (hALast.symm.trans hALastSeventeen)
  have hTRoom : i+3<L := scalar_t_room L i hTLe hTNe
  have hAHR : i+4<L+1 := scalar_a_h_room L i hTRoom
  have hAcH := column_constraints a (L+1) (i+4) ha hAHR
  have hAmapH : e (i+4)+10*(carry a (i+5)+1)=
      a (i+4)+17+1+backCarry a (L+1) (i+4) := by
    have h := growing_balance a (L+1) (i+4) ha hHPos hAHR hAG
    rw [hAE (i+4) hAHR] at h
    simpa only [hHPred,hAT,hLAH,hBAT,Nat.add_assoc] using h
  rcases small_a_seventeen_inverse (a (i+4)) (e (i+4))
      (carry a (i+5)) (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
      (by simpa only [hLAH] using hAcH) hEChoices hAmapH with ⟨hEH,hAChoices⟩
  have hFcT := column_constraints f L (i+3) hf hTRoom
  have hFMapT := growing_balance f L (i+3) hf hTPos hTRoom hFG
  rw [hFA (i+3) hTRoom] at hFMapT
  have hFRefined :
      (f (i+2)=9 ∧ f (i+3)=8 ∧ carry f (i+3)=0 ∧
        backCarry f L (i+2)=0 ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
      (f (i+2)=18 ∧ carry f (i+3)=1 ∧ backCarry f L (i+2)=1 ∧
        ((f (i+3)=8 ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
         (f (i+3)=17 ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1))) := by
    rcases hFBridge with hNine | hEighteen
    · rcases hNine with ⟨hFK,hBFK,hLFT,_hRoomT,hFPlus,_hFCases,hLFH,_hRoomH⟩
      have hFT : f (i+3)=8 :=
        small_f_eight (f (i+3)) (by simpa only [hDSeventeen] using hFPlus)
      have hBFT : backCarry f L (i+3)=0 :=
        small_back_below_nine (f (i+3)) (backCarry f L (i+3))
          (backCarry f L (i+4))
          (by simpa only [hFT] using (Nat.le_refl 8))
          hFcT.2.2.2.2.1 hFcT.2.2.2.2.2.2.2.1
      exact Or.inl ⟨hFK,hFT,hLFT,hBFK,hLFH,hBFT⟩
    · rcases hEighteen with ⟨hFK,hBFK,hLFT⟩
      have hPhase := small_f_eighteen_predecessor (f (i+3))
        (carry f (i+4)) (backCarry f L (i+3)) (backCarry f L (i+4))
        (by simpa only [hLFT] using hFcT)
        (by simpa only [hTPred,hAT,hFK,hBFK,hLFT,Nat.add_assoc] using hFMapT)
      exact Or.inr ⟨hFK,hLFT,hBFK,hPhase⟩
  have hFPhases :
      (f (i+3)=8 ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
      (f (i+3)=17 ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1) := by
    rcases hFRefined with hNine | hEighteen
    · rcases hNine with ⟨_hFK,hFT,_hLFT,_hBFK,hLFH,hBFT⟩
      exact Or.inl ⟨hFT,hLFH,hBFT⟩
    · exact hEighteen.2.2.2
  have hHNe : i+4≠L := by
    intro hEq
    have hAHZero : a (i+4)=a 0 := by simpa only [hEq] using hALast
    have hAHBound : a (i+4)≤10 := by
      rw [hAHZero]
      exact hAZeroBound
    have hAHThree : a (i+4)=3 :=
      small_three_of_bound (a (i+4)) hAChoices hAHBound
    have hFTSeventeen : f (i+3)=17 := by
      rcases hFPhases with hEight | hSeventeen
      · have hEndZero : carry f L=0 := by simpa only [hEq] using hEight.2.1
        exact False.elim (Nat.one_ne_zero (hFG.symm.trans hEndZero))
      · exact hSeventeen.1
    have hReflect := hf.2.2.2.1 (i+3) hTRoom
    rw [scalar_boundary_reflection L i hEq] at hReflect
    have hFZeroSeventeen : f 0=17 := hReflect.symm.trans hFTSeventeen
    have hAZeroEight : a 0=8 :=
      small_outer_seventeen (a 0) (carry f 1) hAZeroBound
        (by simpa only [hFZeroSeventeen] using hAOuter)
    exact (by decide : (3 : Nat)≠8)
      (hAHThree.symm.trans (hAHZero.trans hAZeroEight))
  have hHRoom : i+4<L := scalar_h_room L i hTRoom hHNe
  have hFcH := column_constraints f L (i+4) hf hHRoom
  have hFMapH : a (i+4)+10*carry f (i+5)=
      f (i+4)+8+backCarry f L (i+4) := by
    have h := growing_balance f L (i+4) hf hHPos hHRoom hFG
    rw [hFA (i+4) hHRoom] at h
    rcases hFPhases with hEight | hSeventeen
    · rcases hEight with ⟨hFT,hLFH,hBFT⟩
      simpa only [hHPred,hFT,hLFH,hBFT,Nat.add_zero,Nat.add_assoc] using h
    · rcases hSeventeen with ⟨hFT,hLFH,hBFT⟩
      exact small_f_normalize (a (i+4)) (carry f (i+5))
        (f (i+4)) (backCarry f L (i+4))
        (by simpa only [hHPred,hFT,hLFH,hBFT,Nat.add_assoc] using h)
  rcases small_f_h_inverse (f (i+4)) (a (i+4))
      (carry f (i+4)) (carry f (i+5))
      (backCarry f L (i+4)) (backCarry f L (i+5))
      hFcH hAChoices hFMapH with ⟨hAH,hFHCases⟩
  have hLAI : carry a (i+5)=1 :=
    small_large_low_one (a (i+4)) (carry a (i+4)) (carry a (i+5))
      (by simpa only [hAH] using (by decide : (10 : Nat)≤12))
      hAcH.2.2.1 hAcH.2.2.2.2.2.2.1
  have hBAH : backCarry a (L+1) (i+4)=1 :=
    small_large_back_one (a (i+4)) (backCarry a (L+1) (i+4))
      (backCarry a (L+1) (i+5))
      (by simpa only [hAH] using (by decide : (10 : Nat)≤12))
      hAcH.2.2.2.1 hAcH.2.2.2.2.2.2.2.2
  have hLEI : carry e (i+5)=1 :=
    small_large_low_one (e (i+4)) (carry e (i+4)) (carry e (i+5))
      (by simpa only [hEH] using (by decide : (10 : Nat)≤11))
      hEcH.2.2.1 hEcH.2.2.2.2.2.2.1
  have hBEH : backCarry e (L+2) (i+4)=1 :=
    small_large_back_one (e (i+4)) (backCarry e (L+2) (i+4))
      (backCarry e (L+2) (i+5))
      (by simpa only [hEH] using (by decide : (10 : Nat)≤11))
      hEcH.2.2.2.1 hEcH.2.2.2.2.2.2.2.2
  rcases small_nine_step (u (i+4)) (carry d (i+5))
      (backCarry d (L+3) (i+5)) hUUpper hDcH.2.2.1 hDcH.2.2.2.2.1
      (by simpa only [hDH,hLDH] using hDcH.2.2.2.2.2.2.1)
      (by simpa only [hDH] using hDMapH) with ⟨hUH,hLDI,hBDI⟩
  rcases small_nine_step (r (i+4)) (carry u (i+5))
      (backCarry u (L+3) (i+5)) hRUpper hUcH.2.2.1 hUcH.2.2.2.2.1
      (by simpa only [hUH,hLUH] using hUcH.2.2.2.2.2.2.1)
      (by simpa only [hUH] using hUMapH) with ⟨hRH,hLUI,hBUI⟩
  have hRMapH := nongrowing_balance r (L+3) (i+4) hr hDHR hRNG
  rw [hRQ (i+4) hDHR] at hRMapH
  rcases small_nine_to_eighteen (q (i+4)) (carry r (i+5))
      (backCarry r (L+3) (i+5)) hQcH.1
      (by simpa only [hRH,hLRH] using hRcH.2.2.2.2.2.1)
      (by simpa only [hRH,hLRH,hBRH,Nat.add_zero,Nat.add_assoc] using hRMapH)
      with ⟨hQH,hLRI,hBRI⟩
  have hLQI : carry q (i+5)=1 :=
    small_large_low_one (q (i+4)) (carry q (i+4)) (carry q (i+5))
      (by simpa only [hQH] using (by decide : (10 : Nat)≤18))
      hQcH.2.2.1 hQcH.2.2.2.2.2.2.1
  have hBQH : backCarry q (L+3) (i+4)=1 :=
    small_large_back_one (q (i+4)) (backCarry q (L+3) (i+4))
      (backCarry q (L+3) (i+5))
      (by simpa only [hQH] using (by decide : (10 : Nat)≤18))
      hQcH.2.2.2.1 hQcH.2.2.2.2.2.2.2.2
  have hQMapH := growing_balance q (L+3) (i+4) hq hHPos hDHR hQG
  rw [hQS (i+4) hDHR] at hQMapH
  have hSH : s (i+4)=16 :=
    small_q_to_sixteen (s (i+4))
      (by simpa only [hHPred,hLQI,hBQT,hQH,hQT,hLQH,hBQH,Nat.add_assoc] using hQMapH)
  have hLSI : carry s (i+5)=1 :=
    small_large_low_one (s (i+4)) (carry s (i+4)) (carry s (i+5))
      (by simpa only [hSH] using (by decide : (10 : Nat)≤16))
      hScH.2.2.1 hScH.2.2.2.2.2.2.1
  have hBSH : backCarry s (L+4) (i+4)=1 :=
    small_large_back_one (s (i+4)) (backCarry s (L+4) (i+4))
      (backCarry s (L+4) (i+5))
      (by simpa only [hSH] using (by decide : (10 : Nat)≤16))
      hScH.2.2.2.1 hScH.2.2.2.2.2.2.2.2
  have hSMapH := nongrowing_balance s (L+4) (i+4) hs hSHR hSNG
  rw [hSV (i+4) hSHR] at hSMapH
  have hVH : v (i+4)=13+backCarry s (L+4) (i+5) :=
    small_sixteen_to_v (v (i+4)) (backCarry s (L+4) (i+5))
      (by simpa only [hLSI,hBSH,hSH,hLSH,Nat.add_assoc] using hSMapH)
  have hVLower : 10≤v (i+4) :=
    small_v_thirteen_bound (v (i+4)) (backCarry s (L+4) (i+5)) hVH
  have hLVI : carry v (i+5)=1 :=
    small_large_low_one (v (i+4)) (carry v (i+4)) (carry v (i+5))
      hVLower hVcH.2.2.1 hVcH.2.2.2.2.2.2.1
  have hBVH : backCarry v (L+4) (i+4)=1 :=
    small_large_back_one (v (i+4)) (backCarry v (L+4) (i+4))
      (backCarry v (L+4) (i+5))
      hVLower hVcH.2.2.2.1 hVcH.2.2.2.2.2.2.2.2
  have hVT : v (i+3)=14 :=
    small_v_fourteen (v (i+3))
      (by simpa only [hBST,hST,hBSH] using hSVt)
  have hFOutput :
      (f (i+4)=4 ∧ carry f (i+5)=0 ∧ backCarry f L (i+4)=0 ∧ i+5<L) ∨
      (f (i+4)=13 ∧ carry f (i+5)=1 ∧ backCarry f L (i+4)=1) := by
    rcases hFHCases with hFour | hThirteen
    · have hINe : i+5≠L := by
        intro hEq
        have hEndZero : carry f L=0 := by simpa only [hEq] using hFour.2.1
        exact Nat.one_ne_zero (hFG.symm.trans hEndZero)
      exact Or.inl ⟨hFour.1,hFour.2.1,hFour.2.2,scalar_i_room L i hHRoom hINe⟩
    · exact Or.inr hThirteen
  have hGuardH :
      _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
        (carry s (i+4)+backCarry s (L+4) (i+5))
        (carry v (i+4)+backCarry v (L+4) (i+5)) ↔
      2*backCarry s (L+4) (i+5)+backCarry v (L+4) (i+5)≤2 := by
    simpa only [hSH,hLSH,hLVH] using
      small_guard_h_equiv (backCarry s (L+4) (i+5)) (backCarry v (L+4) (i+5))
  exact ⟨hHRoom,
    ⟨hAT,hET,hUT,hRT,hQT,hST,hVT⟩,
    hFRefined,hFOutput,
    ⟨hAH,hEH,hDH,hUH,hRH,hQH,hSH,hVH⟩,
    ⟨hLAH,hLEH,hLDH,hLUH,hLRH,hLQH,hLSH,hLVH⟩,
    ⟨hBAH,hBEH,hBDH,hBUH,hBRH,hBQH,hBSH,hBVH⟩,
    ⟨hLAI,hLEI,hLDI,hLUI,hLRI,hLQI,hLSI,hLVI,hBDI,hBUI,hBRI⟩,
    hGuardH⟩

#print axioms three_growing_zero_following_b_seventeen_next

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenNext
