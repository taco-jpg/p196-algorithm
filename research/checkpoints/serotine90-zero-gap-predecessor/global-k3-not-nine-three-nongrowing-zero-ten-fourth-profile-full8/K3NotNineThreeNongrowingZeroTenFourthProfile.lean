import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroSecondCoefficients
import P196.Direct196Nongrowth.IncomingOneSevenTenFourthUpper

/-!
SOURCE_ONLY_UNCOMPILED. Retain the complete original8 second-coefficient
parent. Only G2=10 is a returned selection over the SAME earlier witness;
U2=10 is derived from the retained parent alternatives. The incoming bound is attached through the canonical
t-7 predecessor and exact nextWidth agreement; no width or guard is assumed.
The incoming core and the selected parent retain their recorded source-only status.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFourthProfile

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroSecondCoefficients
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
open P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn
open P196.Direct196Nongrowth.IncomingOneSevenTenFourthUpper

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_support_zero (a b c h k j : Nat)
    (hs : Support a b c 0 h k j) :
    a=7 ∧ b=15 ∧ c=10 ∧ h=1 ∧ k=0 ∧ j=0 := by
  rcases hs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals rcases hc with ⟨ha,hb,hc,hz,hh,hk,hj⟩
  all_goals omega

private theorem index_one_lt (N : Nat) (hN : 3≤N) : 1<N := by
  omega

private theorem index_two_lt (N : Nat) (hN : 3≤N) : 2<N := by
  omega

private theorem second_ten_first (y h : Nat)
    (hh : h≤1) (he : y=10%10+(10+h)%10) :
    y=h ∧ y≤3 := by
  omega

private theorem second_middle_linear (y v k : Nat)
    (hy : y≤3) (hk : k≤1)
    (he : v=(y+1)%10+(y+k)%10) :
    v=2*y+1+k ∧ v≤8 := by
  omega

private theorem second_last_linear (v w j : Nat)
    (hv : v≤8) (hj : j≤1)
    (he : w=(v+1)%10+(v+j)%10) : w=2*v+1+j := by
  omega

private theorem scalar_carry_one_lower (x c : Nat)
    (hc : c≤1) (he : (x+c)/10=1) :
    9≤x := by
  omega

private theorem fourth_select_u_ten (x g : Nat)
    (hX : x=10 ∨ x=11)
    (hLarge : x=11 → g=11 ∨ g=13 ∨ g=14 ∨ g=15 ∨ g=16)
    (hTen : g=10) : x=10 := by
  rcases hX with hSmall | hEleven
  · exact hSmall
  · have hValues := hLarge hEleven
    omega

private theorem fourth_final_ten (v j : Nat)
    (hj : j≤1) (he : 10=2*v+1+j) : v=4 ∧ j=1 := by
  omega

private theorem fourth_middle_one (y h k : Nat)
    (_hh : h≤1) (hk : k≤1) (hy : y=h)
    (he : 4=2*y+1+k) : y=1 ∧ h=1 ∧ k=1 := by
  omega

private theorem fourth_third_forced (y v h k j : Nat)
    (hd : ThirdData 7 15 10 1 0 0 10 y v 10 h k j) :
    y=1 ∧ v=4 ∧ h=1 ∧ k=1 ∧ j=1 := by
  rcases hd with ⟨_hx,_hy,_hv,hh,hk,hj,_hcU,hU,_hcT,hT,_hcR,hR⟩
  change y=10%10+(10+h)%10 at hU
  change v=(y+1)%10+(y+k)%10 at hT
  change 10=(v+1)%10+(v+j)%10 at hR
  have hFirst := second_ten_first y h hh hU
  have hMiddle := second_middle_linear y v k hFirst.2 hk hT
  have hLast := second_last_linear v 10 j hMiddle.2 hj hR
  have hFinal := fourth_final_ten v j hj hLast
  have hMiddleOne := fourth_middle_one y h k hh hk hFirst.1
    (by simpa only [hFinal.1] using hMiddle.1)
  exact ⟨hMiddleOne.1,hFinal.1,hMiddleOne.2.1,hMiddleOne.2.2,hFinal.2⟩

private theorem fourth_first_upper (x y h : Nat)
    (hx : x≤14) (hh : h≤1) (hWindow : (x+h)/10=1)
    (he : y=(x+1)%10+(x+h)%10) : y≤10 := by
  omega

private theorem fourth_middle_nine (y v k : Nat)
    (hy : y≤10) (hk : k≤1) (hWindow : (y+k)/10=1)
    (he : v=y%10+(y+k)%10) (hv : 9≤v) :
    y=9 ∧ v=9 ∧ k=1 := by
  omega

private theorem fourth_first_fourteen (x h : Nat)
    (hx : x≤14) (hh : h≤1) (hWindow : (x+h)/10=1)
    (he : 9=(x+1)%10+(x+h)%10) : x=14 ∧ h=0 := by
  omega

private theorem fourth_last_nine (w j : Nat)
    (hj : j≤1) (hWindow : (9+j)/10=1)
    (he : w=9%10+(9+j)%10) : w=9 ∧ j=1 := by
  omega

/-- All three reflected windows and literal nongrowing emissions are
explicit. The imported incoming bound is used only as x≤14. -/
private theorem fourth_following_profile (x y v w h k j : Nat)
    (hx : x≤14) (hh : h≤1) (hk : k≤1) (hj : j≤1)
    (hUWindow : (x+h)/10=1)
    (hTWindow : (y+k)/10=1)
    (hRWindow : (v+j)/10=1)
    (hU : y=(x+1)%10+(x+h)%10)
    (hT : v=y%10+(y+k)%10)
    (hR : w=v%10+(v+j)%10) :
    x=14 ∧ y=9 ∧ v=9 ∧ w=9 ∧ h=0 ∧ k=1 ∧ j=1 := by
  have hVLower := scalar_carry_one_lower v j hj hRWindow
  have hYUpper := fourth_first_upper x y h hx hh hUWindow hU
  have hMiddle := fourth_middle_nine y v k hYUpper hk hTWindow hT hVLower
  have hFirst := fourth_first_fourteen x h hx hh hUWindow
    (by simpa only [hMiddle.1] using hU)
  have hLast := fourth_last_nine w j hj
    (by simpa only [hMiddle.2.1] using hRWindow)
    (by simpa only [hMiddle.2.1] using hR)
  exact ⟨hFirst.1,hMiddle.1,hMiddle.2.1,hLast.1,
    hFirst.2,hMiddle.2.2,hLast.2⟩

private theorem fourth_index_three (N : Nat) (hN : 4≤N) : 3<N := by
  omega

private theorem fourth_index_back (N : Nat) : N-1-3=N-4 := by
  omega

private theorem fourth_incoming_width (t N : Nat)
    (ht : 110≤t) (hWidth : t-7+11≤4*N) : 4≤N := by
  omega

private theorem fourth_predecessor_clock (t : Nat)
    (ht : 110≤t) : t-7+1=t-6 := by
  omega

/-- The G1zero/G2ten branch has the exact fourth profile and all following
low/reflected carry ports on the SAME three nongrowing rows. -/
theorem global_not_nine_three_nongrowing_zero_ten_fourth_profile
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (((ExistingHeadRefinement t ell W d e g ∧
      ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2≠9 ∧
        (columnSum p L 2=10 ∨ columnSum p L 2=11)) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      (columnSum p L 2=10 → columnSum g W 2=4 ∨ columnSum g W 2=5 ∨
        columnSum g W 2=6 ∨ columnSum g W 2=7 ∨ columnSum g W 2=10) ∧
      (columnSum p L 2=11 → columnSum g W 2=11 ∨ columnSum g W 2=13 ∨
        columnSum g W 2=14 ∨ columnSum g W 2=15 ∨ columnSum g W 2=16) ∧
      (columnSum e ell 2=1 ∨ columnSum e ell 2=2 ∨
        columnSum e ell 2=4 ∨ columnSum e ell 2=5 ∨
        columnSum e ell 2=6 ∨ columnSum e ell 2=7)) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      columnSum p L 2=10 ∧
      T (columnSum p L) L 2=1 ∧ R (columnSum p L) L 2=4 ∧
      columnSum g W 2=10 ∧
      carry (columnSum p L) (L-3)=1 ∧
      carry (T (columnSum p L) L) (L-3)=1 ∧
      carry (R (columnSum p L) L) (L-3)=1 ∧
      carry (columnSum p L) 3=1 ∧
      carry (T (columnSum p L) L) 3=0 ∧
      carry (R (columnSum p L) L) 3=0 ∧
      columnSum p L 3=14 ∧
      T (columnSum p L) L 3=9 ∧ R (columnSum p L) L 3=9 ∧
      columnSum g W 3=9 ∧
      carry (columnSum p L) (L-4)=0 ∧
      carry (T (columnSum p L) L) (L-4)=1 ∧
      carry (R (columnSum p L) L) (L-4)=1 ∧
      carry (columnSum p L) 4=1 ∧
      carry (T (columnSum p L) L) 4=0 ∧
      carry (R (columnSum p L) L) 4=0 := by
  have hParent := global_not_nine_three_nongrowing_zero_second_coefficients
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero hGTen
  have hPrior := hParent.1.2 p L hHistory hEleven hcU hcT hcR hZero
  have hSets := hParent.2 p L hHistory hEleven hcU hcT hcR hZero
  have hUTen : columnSum p L 2=10 := fourth_select_u_ten
    (columnSum p L 2) (columnSum g W 2) hPrior.2 hSets.2.1 hGTen
  let u := columnSum p L
  change u 2=10 at hUTen
  rcases hHistory with ⟨hp,hL,hWidth,hMap,_hFive,_hFour,_hOuter,_hFuture⟩
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hp
  have hT : Admissible L (T u L) := by
    simpa only [T,nextWidth,hcU,if_true] using
      NormalizationBridge.admissible_next u L hu
  have hR : Admissible L (R u L) := by
    simpa only [R,nextWidth,hcT,if_true] using
      NormalizationBridge.admissible_next (T u L) L hT
  have hCT : carry (nextColumns u L) L=0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L=0 := hcR
  have hWidthZero : (iterPairs u L 3).1=L := by
    simp only [iterPairs,nextWidth,hcU,hCT,hCR,if_true]
  have hWL : W=L := hWidth.symm.trans hWidthZero
  have hL3 : 3≤L := Nat.le_trans (by decide : 3≤29) hL
  have hL4 : 4≤L := Nat.le_trans (by decide : 4≤29) hL
  have hI3 : 3<L := fourth_index_three L hL4
  have hQMap : ∀ i, i<L → Q u L i=columnSum g W i := by
    intro i hi
    have hm := hMap i (by simpa only [hWL] using hi)
    simpa only [iterPairs,nextWidth,hcU,hCT,hCR,if_true,Q,R,T] using hm
  have hQEleven : Q u L 0=11 := (hQMap 0 hu.1).trans hEleven
  have hQZero : Q u L 1=0 := (hQMap 1 (index_one_lt L hL3)).trans hZero
  have hQTen : Q u L 2=10 := (hQMap 2 (index_two_lt L hL3)).trans hGTen
  have hAllowed : Allowed (Q u L 1) := by
    simp [Allowed,hQZero]
  have hData : ScalarData (u 1) (T u L 1) (R u L 1) (Q u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) := by
    rcases second_column_data u L hu hL3 hcU hcT hcR hQEleven with
      ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg⟩
    exact ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg,hAllowed⟩
  have hSupport := (scalar_support_iff _ _ _ _ _ _ _).mp hData
  rw [hQZero] at hSupport
  obtain ⟨hU1,hT1,hR1,hUBack,hTBack,hRBack⟩ := scalar_support_zero
    (u 1) (T u L 1) (R u L 1)
    (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) hSupport
  have hThird : ThirdData (u 1) (T u L 1) (R u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2))
      (u 2) (T u L 2) (R u L 2) (Q u L 2)
      (carry u (L-3)) (carry (T u L) (L-3)) (carry (R u L) (L-3)) :=
    third_column_data u L hu hL3 hcU hcT hcR hQEleven
  rw [hU1,hT1,hR1,hUBack,hTBack,hRBack,hUTen,hQTen] at hThird
  obtain ⟨hT2,hR2,hUBack3,hTBack3,hRBack3⟩ := fourth_third_forced
    (T u L 2) (R u L 2) (carry u (L-3))
    (carry (T u L) (L-3)) (carry (R u L) (L-3)) hThird
  obtain ⟨hU0,_hT0,_hR0,hULow1,hTLow1,hRLow1,_hUB1,_hTB1,_hRB1⟩ :=
    outer_chain u L hu hL3 hcU hcT hcR hQEleven
  have hULow2 : carry u 2=0 := by
    change (u 1+carry u 1)/10=0
    rw [hU1,hULow1]
    rfl
  have hTLow2 : carry (T u L) 2=1 := by
    change (T u L 1+carry (T u L) 1)/10=1
    rw [hT1,hTLow1]
    rfl
  have hRLow2 : carry (R u L) 2=1 := by
    change (R u L 1+carry (R u L) 1)/10=1
    rw [hR1,hRLow1]
    rfl
  have hULow3 : carry u 3=1 := by
    change (u 2+carry u 2)/10=1
    rw [hUTen,hULow2]
    rfl
  have hTLow3 : carry (T u L) 3=0 := by
    change (T u L 2+carry (T u L) 2)/10=0
    rw [hT2,hTLow2]
    rfl
  have hRLow3 : carry (R u L) 3=0 := by
    change (R u L 2+carry (R u L) 2)/10=0
    rw [hR2,hRLow2]
    rfl
  obtain ⟨a,N,ha,hLower,_hUpperWidth⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-7)
  have ht : 110≤t := hCommon.1
  have hN4 : 4≤N := fourth_incoming_width t N ht hLower
  let A := columnSum a N
  have hA : Admissible N A :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-7)) a N ha
  have hpStep : Canonical (step (orbit 196 (t-7))) p L := by
    change Canonical (orbit 196 (t-7+1)) p L
    rw [fourth_predecessor_clock t ht]
    exact hp
  obtain ⟨b,hb,hRep⟩ := representation_next
    (orbit 196 (t-7)) a A N ha (fun _ _ => rfl)
  obtain ⟨hNL,hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit 196 (t-7))) b p (nextWidth A N) L hb hpStep
  have hActualMap : ∀ i, i<L → nextColumns A N i=u i := by
    intro i hi
    have hiNext : i<nextWidth A N := by
      rw [hNL]
      exact hi
    exact (hRep i hiNext).symm.trans (hSame i hiNext)
  have hUpper := incoming_one_seven_ten_fourth_upper A N hA hN4
    ((hActualMap 0 hu.1).trans hU0)
    ((hActualMap 1 (index_one_lt L hL3)).trans hU1)
    ((hActualMap 2 (index_two_lt L hL3)).trans hUTen)
  rw [hActualMap 3 hI3] at hUpper
  have hUWindow := (folded_carry_transition u L 3 hI3 hu.2.2.2.1).2
  have hTWindow := (folded_carry_transition (T u L) L 3 hI3 hT.2.2.2.1).2
  have hRWindow := (folded_carry_transition (R u L) L 3 hI3 hR.2.2.2.1).2
  rw [fourth_index_back L,hUBack3] at hUWindow
  rw [fourth_index_back L,hTBack3] at hTWindow
  rw [fourth_index_back L,hRBack3] at hRWindow
  have hUEmit := folded_emission_no_overflow u L 3 hI3 hu.2.2.2.1 hcU
  have hTEmit := folded_emission_no_overflow (T u L) L 3 hI3 hT.2.2.2.1 hcT
  have hREmit := folded_emission_no_overflow (R u L) L 3 hI3 hR.2.2.2.1 hcR
  simp only [fourth_index_back L,hULow3] at hUEmit
  simp only [fourth_index_back L,hTLow3,Nat.add_zero] at hTEmit
  simp only [fourth_index_back L,hRLow3,Nat.add_zero] at hREmit
  change T u L 3=(u 3+1)%10+(u 3+carry u (L-4))%10 at hUEmit
  change R u L 3=T u L 3%10+(T u L 3+carry (T u L) (L-4))%10 at hTEmit
  change Q u L 3=R u L 3%10+(R u L 3+carry (R u L) (L-4))%10 at hREmit
  have hUBound := carry_bounded u L hu.2.2.1 (L-4) (Nat.sub_le L 4)
  have hTBound := carry_bounded (T u L) L hT.2.2.1 (L-4) (Nat.sub_le L 4)
  have hRBound := carry_bounded (R u L) L hR.2.2.1 (L-4) (Nat.sub_le L 4)
  obtain ⟨hU3,hT3,hR3,hQ3,hUBack4,hTBack4,hRBack4⟩ :=
    fourth_following_profile (u 3) (T u L 3) (R u L 3) (Q u L 3)
      (carry u (L-4)) (carry (T u L) (L-4)) (carry (R u L) (L-4))
      hUpper hUBound hTBound hRBound hUWindow.symm hTWindow.symm hRWindow.symm
      hUEmit hTEmit hREmit
  have hG3 : columnSum g W 3=9 := (hQMap 3 hI3).symm.trans hQ3
  have hULow4 : carry u 4=1 := by
    change (u 3+carry u 3)/10=1
    rw [hU3,hULow3]
    rfl
  have hTLow4 : carry (T u L) 4=0 := by
    change (T u L 3+carry (T u L) 3)/10=0
    rw [hT3,hTLow3]
    rfl
  have hRLow4 : carry (R u L) 4=0 := by
    change (R u L 3+carry (R u L) 3)/10=0
    rw [hR3,hRLow3]
    rfl
  exact ⟨hUTen,hT2,hR2,hGTen,hUBack3,hTBack3,hRBack3,
    hULow3,hTLow3,hRLow3,hU3,hT3,hR3,hG3,
    hUBack4,hTBack4,hRBack4,hULow4,hTLow4,hRLow4⟩

#print axioms global_not_nine_three_nongrowing_zero_ten_fourth_profile
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFourthProfile
