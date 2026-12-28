import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingF9Refinement
import P196.Direct196Nongrowth.Double

/-!
SOURCE_ONLY_UNCOMPILED.
Original56 plus explicit V_(i+1)=9 and SAME following DoubleLowGuard.
The closed V9 supplier is reused for D/F narrowing. This theorem adds the
S/V carry-state propagation and following guarded profiles, conditionally.
It asserts no actual occurrence and adds no implicit guard.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineGuarded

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


private theorem small_nine_two_false (x : Nat)
    (_h9 : x=9) (_h2 : x=2) : False := by
  omega

private theorem small_ten_low_one (c : Nat)
    (_hBit : c≤1) (_hUpper : 9+1≤10*c+9) : c=1 := by
  omega

private theorem small_s_v_nine_back (b c : Nat)
    (_hC : c≤1) (_hMap : 9+10*(1+b)=2*9+1+c) :
    b=0 ∧ c=0 := by
  omega

private theorem small_back_nine_zero (b : Nat)
    (_hUpper : 9+b≤10*0+9) : b=0 := by
  omega

private theorem small_reflected_zero_bound (x b : Nat)
    (_hUpper : x+b≤10*0+9) : x≤9 := by
  omega

private theorem small_guard_low_one (x b c : Nat)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard x (1+b) c) :
    x%5≠2 ∧ x%5≠3 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
  constructor <;> intro hBad <;> omega

private theorem small_v_back_zero (y b c : Nat)
    (hY : y≤4) (hC : c≤1) (hLow : 10*b≤y+c) : b=0 := by
  omega

private theorem small_v_back_one (y b c : Nat)
    (hY : 11≤y) (hB : b≤1) (hHigh : y+c≤10*b+9) : b=1 := by
  omega


private theorem scalar_v_nine_rooms (L i : Nat) (_hRoom : i+1<L) :
    i+1<L+4 ∧ i+2<L+4 ∧ i+3<L+4 := by
  omega

private theorem small_next_v_nine (y : Nat)
    (_hMap : y+10*(1+0)=2*9+1+0) : y=9 := by
  omega

private theorem small_allowed_six (x : Nat)
    (_hBound : x≤9) (_hTwo : x%5≠2) (_hThree : x%5≠3) :
    (x=0 ∨ x=1) ∨ x=4 ∨ (x=5 ∨ x=6) ∨ x=9 := by
  omega

private theorem small_s_low_zero (x c : Nat)
    (_hBound : x≤6) (_hLow : 10*c≤x+1) : c=0 := by
  omega

private theorem small_tiny_bound (x : Nat) (_hCase : x=0 ∨ x=1) :
    x≤6 := by
  omega

private theorem small_middle_bound (x : Nat) (_hCase : x=5 ∨ x=6) :
    x≤6 := by
  omega

private theorem small_tiny_v (x y b : Nat)
    (_hCase : x=0 ∨ x=1) (_hBit : b≤1)
    (_hMap : y+10*0=2*x+1+b) : 1≤y ∧ y≤4 := by
  omega

private theorem small_four_v (y b : Nat) (_hBit : b≤1)
    (_hMap : y+10*0=2*4+1+b) : y=9+b ∧ (y=9 ∨ y=10) := by
  omega

private theorem small_middle_v (x y b : Nat)
    (_hCase : x=5 ∨ x=6) (_hBit : b≤1)
    (_hMap : y+10*0=2*x+1+b) : 11≤y ∧ y≤14 := by
  omega

private theorem small_v_low_zero_one (y c : Nat)
    (_hBound : y≤4) (_hLow : 10*c≤y+1) : c=0 := by
  omega

private theorem small_v_low_one_nine (y c : Nat)
    (_hLower : 9≤y) (_hBit : c≤1) (_hUpper : y+1≤10*c+9) :
    c=1 := by
  omega

private theorem small_nine_v (y : Nat)
    (_hMap : y+10*1=2*9+1+0) : y=9 := by
  omega

private theorem small_back_four_profile (b c r : Nat)
    (_hB : b≤1) (_hC : c≤1)
    (_hLow : 10*r≤9+b+c) (_hUpper : 9+b+c≤10*r+9) :
    (b=0 ∧ r=c) ∨ (b=1 ∧ r=1) := by
  omega

private theorem small_back_nine_equal (b c : Nat)
    (_hC : c≤1) (_hLow : 10*b≤9+c) (_hUpper : 9+c≤10*b+9) :
    b=c := by
  omega

private theorem small_guard_residue_one (x b c : Nat)
    (_hGuard : _root_.Direct196Nongrowth.DoubleLowGuard x (1+b) (1+c))
    (_hResidue : x%5=1) (_hB : b=1) : c=0 := by
  unfold _root_.Direct196Nongrowth.DoubleLowGuard at _hGuard
  omega

private theorem small_four_lower (y b : Nat) (_hMap : y=9+b) :
    9≤y := by
  omega

theorem three_growing_zero_following_a9_v_nine_guarded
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
      (carry v (i+3)+backCarry v (L+4) (i+4))) :
    (d (i+3)=12 ∨ d (i+3)=13) ∧
    (f (i+2)=9 → f (i+3)=3 ∨ f (i+3)=4) ∧
    s (i+1)=9 ∧ s (i+2)=9 ∧
    carry s (i+2)=1 ∧ carry s (i+3)=1 ∧
    backCarry s (L+4) (i+1)=0 ∧ backCarry s (L+4) (i+2)=0 ∧
    backCarry s (L+4) (i+3)=0 ∧ v (i+2)=9 ∧
    carry v (i+2)=1 ∧ carry v (i+3)=1 ∧ s (i+3)≤9 ∧
    v (i+3)+10*carry s (i+4)=
      2*s (i+3)+1+backCarry s (L+4) (i+4) ∧
    ((s (i+3)%5=1 ∧ backCarry s (L+4) (i+4)=1) →
      backCarry v (L+4) (i+4)=0) ∧
    (((s (i+3)=0 ∨ s (i+3)=1) ∧
      1≤v (i+3) ∧ v (i+3)≤4 ∧
      carry s (i+4)=0 ∧ carry v (i+4)=0 ∧
      backCarry v (L+4) (i+3)=0) ∨
     (s (i+3)=4 ∧ (v (i+3)=9 ∨ v (i+3)=10) ∧
      carry s (i+4)=0 ∧ carry v (i+4)=1 ∧
      ((backCarry s (L+4) (i+4)=0 ∧
        backCarry v (L+4) (i+3)=backCarry v (L+4) (i+4)) ∨
       (backCarry s (L+4) (i+4)=1 ∧ backCarry v (L+4) (i+3)=1))) ∨
     ((s (i+3)=5 ∨ s (i+3)=6) ∧
      11≤v (i+3) ∧ v (i+3)≤14 ∧
      carry s (i+4)=0 ∧ carry v (i+4)=1 ∧
      backCarry v (L+4) (i+3)=1) ∨
     (s (i+3)=9 ∧ v (i+3)=9 ∧
      carry s (i+4)=1 ∧ carry v (i+4)=1 ∧
      backCarry s (L+4) (i+4)=0 ∧
      backCarry v (L+4) (i+3)=backCarry v (L+4) (i+4))) := by
  have hDRef :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingF9Refinement.three_growing_zero_following_a9_v_nine
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine
  rcases P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation.three_growing_zero_following_joint_continuation
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue with
    ⟨_hDNine,hVLowJ,_hCurrentGuard,_hAD,_hFBridge,hRows⟩
  rcases hRows with hA9 | hB
  · rcases hA9 with
      ⟨_hRJ,_hQJ,hSJNine,_hRK,_hQK,hSKNine,_hVCase,
        _hUBT,_hRBT,_hDRange,_hFRange⟩
    rcases scalar_v_nine_rooms L i hRoom with ⟨hJS,hKS,hTS⟩
    have hSJ := column_constraints s (L+4) (i+1) hs hJS
    have hSK := column_constraints s (L+4) (i+2) hs hKS
    have hST := column_constraints s (L+4) (i+3) hs hTS
    have hVJ := column_constraints v (L+4) (i+1) hv hJS
    have hVKColumn := column_constraints v (L+4) (i+2) hv hKS
    have hVT := column_constraints v (L+4) (i+3) hv hTS
    have hSLowK : carry s (i+2)=1 :=
      small_ten_low_one (carry s (i+2)) hSJ.2.2.1
        (by simpa only [hSJNine,hExtraLow.1] using hSJ.2.2.2.2.2.2.1)
    have hSLowT : carry s (i+3)=1 :=
      small_ten_low_one (carry s (i+3)) hSK.2.2.1
        (by simpa only [hSKNine,hSLowK] using hSK.2.2.2.2.2.2.1)
    have hSJMap := nongrowing_balance s (L+4) (i+1) hs hJS hSNG
    rw [hSV (i+1) hJS] at hSJMap
    rcases small_s_v_nine_back (backCarry s (L+4) (i+1))
        (backCarry s (L+4) (i+2)) hSJ.2.2.2.2.1
        (by simpa only [hVNine,hSJNine,hSLowK,hExtraLow.1] using hSJMap) with
      ⟨hSBackJ,hSBackK⟩
    have hSBackT : backCarry s (L+4) (i+3)=0 :=
      small_back_nine_zero (backCarry s (L+4) (i+3))
        (by simpa only [hSKNine,hSBackK] using hSK.2.2.2.2.2.2.2.2)
    have hSKMap := nongrowing_balance s (L+4) (i+2) hs hKS hSNG
    rw [hSV (i+2) hKS] at hSKMap
    have hVKNine : v (i+2)=9 :=
      small_next_v_nine (v (i+2))
        (by simpa only [hSLowT,hSBackK,hSKNine,hSLowK,hSBackT] using hSKMap)
    have hVLowK : carry v (i+2)=1 :=
      small_ten_low_one (carry v (i+2)) hVJ.2.2.1
        (by simpa only [hVNine,hVLowJ] using hVJ.2.2.2.2.2.2.1)
    have hVLowT : carry v (i+3)=1 :=
      small_ten_low_one (carry v (i+3)) hVKColumn.2.2.1
        (by simpa only [hVKNine,hVLowK] using hVKColumn.2.2.2.2.2.2.1)
    have hSSmall : s (i+3)≤9 :=
      small_reflected_zero_bound (s (i+3)) (backCarry s (L+4) (i+4))
        (by simpa only [hSBackT] using hST.2.2.2.2.2.2.2.2)
    have hSTMap := nongrowing_balance s (L+4) (i+3) hs hTS hSNG
    rw [hSV (i+3) hTS] at hSTMap
    have hMap : v (i+3)+10*carry s (i+4)=
        2*s (i+3)+1+backCarry s (L+4) (i+4) := by
      simpa only [hSBackT,hSLowT,Nat.add_zero] using hSTMap
    have hReducedGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
        (1+backCarry s (L+4) (i+4))
        (1+backCarry v (L+4) (i+4)) := by
      simpa only [hSLowT,hVLowT] using hFollowingGuard
    have hResidues :=
      small_guard_low_one (s (i+3)) (backCarry s (L+4) (i+4))
        (1+backCarry v (L+4) (i+4)) hReducedGuard
    have hCases :=
      small_allowed_six (s (i+3)) hSSmall hResidues.1 hResidues.2
    have hOneCase : (s (i+3)%5=1 ∧ backCarry s (L+4) (i+4)=1) →
        backCarry v (L+4) (i+4)=0 := by
      intro h
      exact small_guard_residue_one (s (i+3)) (backCarry s (L+4) (i+4))
        (backCarry v (L+4) (i+4)) hReducedGuard h.1 h.2
    have hSLowBound : 10*carry s (i+4)≤s (i+3)+1 := by
      simpa only [hSLowT] using hST.2.2.2.2.2.1
    have hSHighBound : s (i+3)+1≤10*carry s (i+4)+9 := by
      simpa only [hSLowT] using hST.2.2.2.2.2.2.1
    have hVLowBound : 10*carry v (i+4)≤v (i+3)+1 := by
      simpa only [hVLowT] using hVT.2.2.2.2.2.1
    have hVHighBound : v (i+3)+1≤10*carry v (i+4)+9 := by
      simpa only [hVLowT] using hVT.2.2.2.2.2.2.1
    refine ⟨hDRef.1,hDRef.2,hSJNine,hSKNine,hSLowK,hSLowT,
      hSBackJ,hSBackK,hSBackT,hVKNine,hVLowK,hVLowT,hSSmall,hMap,hOneCase,?_⟩
    rcases hCases with hTiny | hFour | hMiddle | hNine
    · have hSOut : carry s (i+4)=0 :=
        small_s_low_zero (s (i+3)) (carry s (i+4))
          (small_tiny_bound (s (i+3)) hTiny) hSLowBound
      have hVRange := small_tiny_v (s (i+3)) (v (i+3))
        (backCarry s (L+4) (i+4)) hTiny hST.2.2.2.2.1
        (by simpa only [hSOut] using hMap)
      have hVOut : carry v (i+4)=0 :=
        small_v_low_zero_one (v (i+3)) (carry v (i+4)) hVRange.2 hVLowBound
      have hVBack : backCarry v (L+4) (i+3)=0 :=
        small_v_back_zero (v (i+3)) (backCarry v (L+4) (i+3))
          (backCarry v (L+4) (i+4)) hVRange.2 hVT.2.2.2.2.1
          hVT.2.2.2.2.2.2.2.1
      exact Or.inl ⟨hTiny,hVRange.1,hVRange.2,hSOut,hVOut,hVBack⟩
    · have hSOut : carry s (i+4)=0 :=
        small_s_low_zero (s (i+3)) (carry s (i+4))
          (by simpa only [hFour] using (show (4:Nat)≤6 from by decide)) hSLowBound
      rcases small_four_v (v (i+3)) (backCarry s (L+4) (i+4))
          hST.2.2.2.2.1 (by simpa only [hFour,hSOut] using hMap) with
        ⟨hVFormula,hVRange⟩
      have hVOut : carry v (i+4)=1 :=
        small_v_low_one_nine (v (i+3)) (carry v (i+4))
          (small_four_lower (v (i+3)) (backCarry s (L+4) (i+4)) hVFormula)
          hVT.2.2.1 hVHighBound
      have hVBack :
          (backCarry s (L+4) (i+4)=0 ∧
            backCarry v (L+4) (i+3)=backCarry v (L+4) (i+4)) ∨
          (backCarry s (L+4) (i+4)=1 ∧ backCarry v (L+4) (i+3)=1) :=
        small_back_four_profile (backCarry s (L+4) (i+4))
          (backCarry v (L+4) (i+4)) (backCarry v (L+4) (i+3))
          hST.2.2.2.2.1 hVT.2.2.2.2.1
          (by simpa only [hVFormula] using hVT.2.2.2.2.2.2.2.1)
          (by simpa only [hVFormula] using hVT.2.2.2.2.2.2.2.2)
      exact Or.inr (Or.inl ⟨hFour,hVRange,hSOut,hVOut,hVBack⟩)
    · have hSOut : carry s (i+4)=0 :=
        small_s_low_zero (s (i+3)) (carry s (i+4))
          (small_middle_bound (s (i+3)) hMiddle) hSLowBound
      have hVRange := small_middle_v (s (i+3)) (v (i+3))
        (backCarry s (L+4) (i+4)) hMiddle hST.2.2.2.2.1
        (by simpa only [hSOut] using hMap)
      have hVOut : carry v (i+4)=1 :=
        small_v_low_one_nine (v (i+3)) (carry v (i+4))
          (Nat.le_trans (by decide : 9≤11) hVRange.1) hVT.2.2.1 hVHighBound
      have hVBack : backCarry v (L+4) (i+3)=1 :=
        small_v_back_one (v (i+3)) (backCarry v (L+4) (i+3))
          (backCarry v (L+4) (i+4)) hVRange.1 hVT.2.2.2.1
          hVT.2.2.2.2.2.2.2.2
      exact Or.inr (Or.inr (Or.inl ⟨hMiddle,hVRange.1,hVRange.2,hSOut,hVOut,hVBack⟩))
    · have hSOut : carry s (i+4)=1 :=
        small_ten_low_one (carry s (i+4)) hST.2.2.1
          (by simpa only [hNine] using hSHighBound)
      have hSBackNext : backCarry s (L+4) (i+4)=0 :=
        small_back_nine_zero (backCarry s (L+4) (i+4))
          (by simpa only [hNine,hSBackT] using hST.2.2.2.2.2.2.2.2)
      have hVNineT : v (i+3)=9 :=
        small_nine_v (v (i+3))
          (by simpa only [hNine,hSOut,hSBackNext] using hMap)
      have hVOut : carry v (i+4)=1 :=
        small_ten_low_one (carry v (i+4)) hVT.2.2.1
          (by simpa only [hVNineT] using hVHighBound)
      have hVBack : backCarry v (L+4) (i+3)=backCarry v (L+4) (i+4) :=
        small_back_nine_equal (backCarry v (L+4) (i+3))
          (backCarry v (L+4) (i+4)) hVT.2.2.2.2.1
          (by simpa only [hVNineT] using hVT.2.2.2.2.2.2.2.1)
          (by simpa only [hVNineT] using hVT.2.2.2.2.2.2.2.2)
      exact Or.inr (Or.inr (Or.inr ⟨hNine,hVNineT,hSOut,hVOut,hSBackNext,hVBack⟩))
  · rcases hB with
      ⟨_hRJ,_hQJ,_hSJ,_hRK,_hQK,_hSK,hVTwo,
        _hUBT,_hRBT,_hDRange,_hFRange⟩
    exact (small_nine_two_false (v (i+1)) hVNine hVTwo).elim

#print axioms three_growing_zero_following_a9_v_nine_guarded

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineGuarded
