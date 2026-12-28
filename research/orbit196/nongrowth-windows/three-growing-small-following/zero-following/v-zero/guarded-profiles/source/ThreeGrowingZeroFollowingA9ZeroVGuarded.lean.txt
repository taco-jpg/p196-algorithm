import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9ZeroVPorts
import P196.Direct196Nongrowth.Double

/-!
SOURCE_ONLY_UNCOMPILED.
Original full57 plus the SAME following DoubleLowGuard, kept explicit.
The exact next S/V profiles are conditional necessary consequences.
The separate actual caller must supply this guard from its same palindrome.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9ZeroVGuarded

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


private theorem scalar_guarded_next_room (L i : Nat)
    (hRoom : i+1<L) : i+3<L+4 := by
  omega

private theorem small_guard_low_one (x b c : Nat)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard x (1+b) c) :
    x%5≠2 ∧ x%5≠3 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  constructor <;> intro hBad <;> omega

private theorem small_allowed_six (x : Nat)
    (hLower : 9≤x) (hUpper : x≤18)
    (hTwo : x%5≠2) (hThree : x%5≠3) :
    x≤16 ∧ (x=9 ∨ (x=10 ∨ x=11) ∨ x=14 ∨ (x=15 ∨ x=16)) := by
  omega

private theorem small_s_low_one (x c : Nat)
    (hLower : 9≤x) (hUpper : x≤16)
    (hLow : 10*c≤x+1) (hHigh : x+1≤10*c+9) : c=1 := by
  omega

private theorem small_ng_relation (x y b : Nat)
    (hMap : y+10*(1+1)=2*x+1+b) : y+19=2*x+b := by
  omega

private theorem small_nine_profile (y b : Nat)
    (hB : b≤1) (hMap : y+19=2*9+b) : y=0 ∧ b=1 := by
  omega

private theorem small_small_profile (x y b : Nat)
    (hX : x=10 ∨ x=11) (hB : b≤1) (hMap : y+19=2*x+b) :
    1≤y ∧ y≤4 := by
  omega

private theorem small_large_profile (x y b : Nat)
    (hX : x=15 ∨ x=16) (hB : b≤1) (hMap : y+19=2*x+b) :
    11≤y ∧ y≤14 := by
  omega


private theorem small_v_low_zero (y c : Nat)
    (hY : y≤4) (hLow : 10*c≤y+0) : c=0 := by
  omega

private theorem small_v_back_zero (y b c : Nat)
    (hY : y≤4) (hC : c≤1) (hLow : 10*b≤y+c) : b=0 := by
  omega

private theorem small_v_low_one (y c : Nat)
    (hLower : 11≤y) (hUpper : y≤14)
    (hLow : 10*c≤y+0) (hHigh : y+0≤10*c+9) : c=1 := by
  omega

private theorem small_v_back_one (y b c : Nat)
    (hY : 11≤y) (hB : b≤1) (hHigh : y+c≤10*b+9) : b=1 := by
  omega

private theorem small_fourteen_profile (y b : Nat)
    (hB : b≤1) (hMap : y+19=2*14+b) :
    y=9+b ∧ (y=9 ∨ y=10) := by
  constructor <;> omega

private theorem small_fourteen_low (b c : Nat)
    (hB : b≤1) (hLow : 10*c≤9+b+0) (hHigh : 9+b+0≤10*c+9) :
    c=b := by
  omega

private theorem small_guard_fourteen (b c : Nat)
    (hC : c≤1)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard 14 (1+b) (0+c)) :
    b=0 → c=1 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  intro hZero
  omega

private theorem small_fourteen_back (b c r : Nat)
    (hCase : b=0 → c=1) (hR : r≤1)
    (hHigh : 9+b+c≤10*r+9) : r=1 := by
  by_cases hZero : b=0
  · have hC := hCase hZero
    omega
  · omega


theorem three_growing_zero_following_a9_zero_v_guarded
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
    (hVZero : v (i+1)=0)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4))) :
    carry s (i+4)=1 ∧
    v (i+3)+19=2*s (i+3)+backCarry s (L+4) (i+4) ∧
    ((s (i+3)=9 ∧ v (i+3)=0 ∧ backCarry s (L+4) (i+4)=1 ∧
      carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=0) ∨
     ((s (i+3)=10 ∨ s (i+3)=11) ∧ 1≤v (i+3) ∧ v (i+3)≤4 ∧
      carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=0) ∨
     (s (i+3)=14 ∧ (v (i+3)=9 ∨ v (i+3)=10) ∧
      carry v (i+4)=backCarry s (L+4) (i+4) ∧
      backCarry v (L+4) (i+3)=1 ∧
      (backCarry s (L+4) (i+4)=0 → backCarry v (L+4) (i+4)=1)) ∨
     ((s (i+3)=15 ∨ s (i+3)=16) ∧ 11≤v (i+3) ∧ v (i+3)≤14 ∧
      carry v (i+4)=1 ∧ backCarry v (L+4) (i+3)=1)) := by
  rcases P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9ZeroVPorts.three_growing_zero_following_a9_zero_v_ports
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVZero with
    ⟨_hSJ,_hSK,_hSLowK,hSLowT,_hSBJ,_hSBK,hSBackT,_hVK,
      _hVLowK,hVLowT,_hVBJ,_hVBK,_hGExact,hSLower⟩
  have hTRoom := scalar_guarded_next_room L i hRoom
  have hSC := column_constraints s (L+4) (i+3) hs hTRoom
  have hVC := column_constraints v (L+4) (i+3) hv hTRoom
  have hResidues :=
    small_guard_low_one (s (i+3)) (backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4))
      (by simpa only [hSLowT] using hFollowingGuard)
  rcases small_allowed_six (s (i+3)) hSLower hSC.1 hResidues.1 hResidues.2 with
    ⟨hSUpper,hCases⟩
  have hSOut : carry s (i+4)=1 :=
    small_s_low_one (s (i+3)) (carry s (i+4)) hSLower hSUpper
      (by simpa only [hSLowT] using hSC.2.2.2.2.2.1)
      (by simpa only [hSLowT] using hSC.2.2.2.2.2.2.1)
  have hSMap := nongrowing_balance s (L+4) (i+3) hs hTRoom hSNG
  rw [hSV (i+3) hTRoom] at hSMap
  have hMap : v (i+3)+19=2*s (i+3)+backCarry s (L+4) (i+4) :=
    small_ng_relation (s (i+3)) (v (i+3)) (backCarry s (L+4) (i+4))
      (by simpa only [hSOut,hSBackT,hSLowT] using hSMap)
  have hVLowBound : 10*carry v (i+4)≤v (i+3)+0 := by
    simpa only [hVLowT] using hVC.2.2.2.2.2.1
  have hVHighBound : v (i+3)+0≤10*carry v (i+4)+9 := by
    simpa only [hVLowT] using hVC.2.2.2.2.2.2.1
  refine ⟨hSOut,hMap,?_⟩
  rcases hCases with hNine | hSmall | hFourteen | hLarge
  · rcases small_nine_profile (v (i+3)) (backCarry s (L+4) (i+4))
        hSC.2.2.2.2.1 (by simpa only [hNine] using hMap) with
      ⟨hVZeroT,hSBackNext⟩
    have hVSmall : v (i+3)≤4 := by
      simpa only [hVZeroT] using (show (0:Nat)≤4 from by decide)
    have hVOut : carry v (i+4)=0 :=
      small_v_low_zero (v (i+3)) (carry v (i+4)) hVSmall hVLowBound
    have hVBack : backCarry v (L+4) (i+3)=0 :=
      small_v_back_zero (v (i+3)) (backCarry v (L+4) (i+3))
        (backCarry v (L+4) (i+4)) hVSmall hVC.2.2.2.2.1 hVC.2.2.2.2.2.2.2.1
    exact Or.inl ⟨hNine,hVZeroT,hSBackNext,hVOut,hVBack⟩
  · have hVBounds := small_small_profile (s (i+3)) (v (i+3))
      (backCarry s (L+4) (i+4)) hSmall hSC.2.2.2.2.1 hMap
    have hVOut : carry v (i+4)=0 :=
      small_v_low_zero (v (i+3)) (carry v (i+4)) hVBounds.2 hVLowBound
    have hVBack : backCarry v (L+4) (i+3)=0 :=
      small_v_back_zero (v (i+3)) (backCarry v (L+4) (i+3))
        (backCarry v (L+4) (i+4)) hVBounds.2 hVC.2.2.2.2.1 hVC.2.2.2.2.2.2.2.1
    exact Or.inr (Or.inl ⟨hSmall,hVBounds.1,hVBounds.2,hVOut,hVBack⟩)
  · rcases small_fourteen_profile (v (i+3)) (backCarry s (L+4) (i+4))
        hSC.2.2.2.2.1 (by simpa only [hFourteen] using hMap) with
      ⟨hVFormula,hVCases⟩
    have hVOut : carry v (i+4)=backCarry s (L+4) (i+4) :=
      small_fourteen_low (backCarry s (L+4) (i+4)) (carry v (i+4))
        hSC.2.2.2.2.1
        (by simpa only [hVFormula] using hVLowBound)
        (by simpa only [hVFormula] using hVHighBound)
    have hNextCase : backCarry s (L+4) (i+4)=0 →
        backCarry v (L+4) (i+4)=1 :=
      small_guard_fourteen (backCarry s (L+4) (i+4))
        (backCarry v (L+4) (i+4)) hVC.2.2.2.2.1
        (by simpa only [hFourteen,hSLowT,hVLowT] using hFollowingGuard)
    have hVBack : backCarry v (L+4) (i+3)=1 :=
      small_fourteen_back (backCarry s (L+4) (i+4))
        (backCarry v (L+4) (i+4)) (backCarry v (L+4) (i+3))
        hNextCase hVC.2.2.2.1
        (by simpa only [hVFormula] using hVC.2.2.2.2.2.2.2.2)
    exact Or.inr (Or.inr (Or.inl ⟨hFourteen,hVCases,hVOut,hVBack,hNextCase⟩))
  · have hVBounds := small_large_profile (s (i+3)) (v (i+3))
      (backCarry s (L+4) (i+4)) hLarge hSC.2.2.2.2.1 hMap
    have hVOut : carry v (i+4)=1 :=
      small_v_low_one (v (i+3)) (carry v (i+4))
        hVBounds.1 hVBounds.2 hVLowBound hVHighBound
    have hVBack : backCarry v (L+4) (i+3)=1 :=
      small_v_back_one (v (i+3)) (backCarry v (L+4) (i+3))
        (backCarry v (L+4) (i+4)) hVBounds.1 hVC.2.2.2.1
        hVC.2.2.2.2.2.2.2.2
    exact Or.inr (Or.inr (Or.inr ⟨hLarge,hVBounds.1,hVBounds.2,hVOut,hVBack⟩))

#print axioms three_growing_zero_following_a9_zero_v_guarded
end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9ZeroVGuarded
