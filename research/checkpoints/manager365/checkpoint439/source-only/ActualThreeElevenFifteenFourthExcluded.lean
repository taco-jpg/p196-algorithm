import P196.Direct196Nongrowth.ActualThreeFourThirdModes

/- SOURCE_ONLY_UNCOMPILED.
Connected actual3/11/15 fourth6/8 exclusion through the SAME actual3/4 row.
The exact original17 attachment below excludes the beta0/second7 arm.
Whole parent result remains first; beta0/second16, beta1, Q9 and P196 stay open.
-/
namespace Direct196Nongrowth.ActualThreeElevenFifteenFourthExcluded

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor
open Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven
open Direct196Nongrowth.TwoEntry1191ZeroEightAncestor
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
open Direct196Nongrowth.TwoEntry1191ZeroNinePredecessor
open Direct196Nongrowth.TwoEntry1191ZeroTenOrigins
open Direct196Nongrowth.TwoEntry1191ZeroTenFourth
open Direct196Nongrowth.TwoEntry1191ZeroTenReturn
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196History100
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
open Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatSeven
open Direct196Nongrowth.TwoEntry1191ZeroTenLate
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

open Direct196Nongrowth.ActualThreeElevenThirdBound

open Direct196Nongrowth.ActualThreeTwoExcluded

open Direct196Nongrowth.ActualThreeFourThirdModes

theorem actual_six_eight_high_third_predecessor
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 4≤K) (head : columnSum v K 0=6)
    (second : columnSum v K 1=8) (thirdHigh : 13≤columnSum v K 2) :
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (s-1)) w K ∧ SameIncomingDigits w v K K ∧
      carry (columnSum w K) K=0 ∧ columnSum w K 0=3 ∧
      columnSum w K 1=4 ∧ carry (columnSum w K) 1=0 ∧
      carry (columnSum w K) (K-1)=0 ∧ carry (columnSum w K) 2=0 ∧
      carry (columnSum w K) (K-2)=0 := by
  obtain ⟨w,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    change orbit 196 (s-1+1)=orbit 196 s
    rw [show s-1+1=s by omega]
  have edge := canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w v before canonical stepEquation
  rcases edge.digits with ⟨flat,width,_digits⟩ | ⟨growing,width,digits⟩
  · subst J
    let q := columnSum w K
    have ad : Admissible K q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have initial : carry q 0=0 := rfl
    have headCell := folded_carry_transition q K 0 (by omega) ad.2.2.2.1
    have headOrdinary := headCell.1
    have headReflected := headCell.2
    simp only [Nat.sub_zero] at headReflected
    rw [flat] at headReflected
    have headBit := edge.carry_bounds (K-1) (by omega)
    have headMap : nextColumns q K 0=6 :=
      (edge.columns 0 (by omega)).trans head
    have headEmission := next_column_no_overflow q K 0 (by omega) ad.2.2.2.1 flat
    simp only [Nat.sub_zero] at headEmission
    rw [headMap,flat,initial] at headEmission
    have one : q 0=3 := by omega
    have lowOne : carry q 1=0 := by omega
    have farOne : carry q (K-1)=0 := by omega
    have secondBit := edge.carry_bounds (K-2) (by omega)
    have secondCells := folded_carry_transition q K 1 (by omega) ad.2.2.2.1
    have secondOrdinary := secondCells.1
    have secondReflected := secondCells.2
    rw [lowOne] at secondOrdinary
    rw [show K-1-1=K-2 by omega,farOne] at secondReflected
    have secondMap : nextColumns q K 1=8 :=
      (edge.columns 1 (by omega)).trans second
    have emission := next_column_no_overflow q K 1 (by omega) ad.2.2.2.1 flat
    rw [show K-1-1=K-2 by omega,secondMap,farOne,lowOne] at emission
    have four : q 1=4 := by omega
    have lowTwo : carry q 2=0 := by omega
    have farTwo : carry q (K-2)=0 := by omega
    exact ⟨w,before,edge,flat,one,four,lowOne,farOne,lowTwo,farTwo⟩
  · subst K
    let q := columnSum w J
    have ad : Admissible J q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have positive : 0<J := before.1
    have secondRoom : 1<J := by omega
    have units := digits 0 (by omega)
    have leading := digits J (by omega)
    have actualOne : extended q J J=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rw [actualOne] at leading
    have unitsOutput : output q 0=v 0 := by
      simpa only [extended,positive,if_true] using units
    change (q 0+0)%10=v 0 at unitsOutput
    have targetHead : v 0+v J=6 := by
      simpa only [columnSum,reflected,Nat.add_sub_cancel,Nat.sub_zero] using head
    have headBound := ad.2.2.1 0 positive
    have farOne := edge.carry_bounds (J-1) (by omega)
    have headReflected := (folded_carry_transition q J 0 positive ad.2.2.2.1).2
    simp only [Nat.sub_zero] at headReflected
    rw [growing] at headReflected
    have fifteen : q 0=15 := by omega
    have lowOne : carry q 1=1 := by
      change (q 0+0)/10=1
      rw [fifteen]
      decide
    have secondBound := ad.2.2.1 1 secondRoom
    have farTwo := edge.carry_bounds (J-2) (by omega)
    have secondCells := folded_carry_transition q J 1 secondRoom ad.2.2.2.1
    have secondOrdinary := secondCells.1
    have secondReflected := secondCells.2
    rw [lowOne] at secondOrdinary
    rw [show J-1-1=J-2 by omega] at secondReflected
    have delayOne := folded_delay_update q J 0 positive ad.2.2.2.1
    change extended q J (J-1)=(q 0+carry q (J-1))%10 at delayOne
    rw [fifteen] at delayOne
    have secondMap : nextColumns q J 1=8 :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := folded_emission_overflow q J 1 secondRoom growing
    rw [secondMap,lowOne,delayOne] at secondEmission
    have secondModes : q 1=2 ∨ q 1=11 := by omega
    have delayTwo := folded_delay_update q J 1 secondRoom ad.2.2.2.1
    rw [show J-1-1=J-2 by omega] at delayTwo
    have exactDelayTwo : extended q J (J-2)=(q 1+carry q (J-2))%10 := by
      simpa only [show 1+1=2 by decide] using delayTwo
    have thirdMap : nextColumns q J 2=columnSum v (J+1) 2 :=
      edge.columns 2 (by omega)
    have thirdEmission := folded_emission_overflow q J 2 (by omega) growing
    rw [thirdMap,exactDelayTwo] at thirdEmission
    rcases secondModes with two | eleven <;> omega

theorem actual_three_eleven_fifteen_fourth_excluded
    (s K : Nat) (v : Nat → Nat) (time : 10≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 4≤K) (head : columnSum v K 0=3)
    (second : columnSum v K 1=11) (third : columnSum v K 2=15)
    (fourth : columnSum v K 3=6 ∨ columnSum v K 3=8) :
    False := by
  obtain ⟨w,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    change orbit 196 (s-1+1)=orbit 196 s
    rw [show s-1+1=s by omega]
  have edge := canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w v before canonical stepEquation
  rcases edge.digits with ⟨flat,width,_digits⟩ | ⟨growing,width,digits⟩
  · subst J
    let q := columnSum w K
    have ad : Admissible K q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have initial : carry q 0=0 := rfl
    have headCell := folded_carry_transition q K 0 (by omega) ad.2.2.2.1
    have headOrdinary := headCell.1
    have headReflected := headCell.2
    simp only [Nat.sub_zero] at headReflected
    rw [flat] at headReflected
    have headBit := edge.carry_bounds (K-1) (by omega)
    have headMap : nextColumns q K 0=3 :=
      (edge.columns 0 (by omega)).trans head
    have headEmission := next_column_no_overflow q K 0 (by omega) ad.2.2.2.1 flat
    simp only [Nat.sub_zero] at headEmission
    rw [headMap,flat,initial] at headEmission
    have one : q 0=1 := by omega
    have lowOne : carry q 1=0 := by omega
    have farOne : carry q (K-1)=1 := by omega
    have actualBound :=
      P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
        (s-1) w K before one
    have secondBound : q 1≤10 := actualBound.1
    have secondBit := edge.carry_bounds (K-2) (by omega)
    have ordinary := (folded_carry_transition q K 1 (by omega) ad.2.2.2.1).1
    rw [lowOne] at ordinary
    have secondMap : nextColumns q K 1=11 :=
      (edge.columns 1 (by omega)).trans second
    have emission := next_column_no_overflow q K 1 (by omega) ad.2.2.2.1 flat
    rw [show K-1-1=K-2 by omega,secondMap,farOne,lowOne] at emission
    omega
  · subst K
    let q := columnSum w J
    have ad : Admissible J q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have positive : 0<J := before.1
    have sourceRoom : 3≤J := by omega
    have units := digits 0 (by omega)
    have leading := digits J (by omega)
    have actualOne : extended q J J=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rw [actualOne] at leading
    have unitsOutput : output q 0=v 0 := by
      simpa only [extended,positive,if_true] using units
    change (q 0+0)%10=v 0 at unitsOutput
    have targetHead : v 0+v J=3 := by
      simpa only [columnSum,reflected,Nat.add_sub_cancel,Nat.sub_zero] using head
    have headBound := ad.2.2.1 0 positive
    have farOne := edge.carry_bounds (J-1) (by omega)
    have headReflected := (folded_carry_transition q J 0 positive ad.2.2.2.1).2
    simp only [Nat.sub_zero] at headReflected
    rw [growing] at headReflected
    have twelve : q 0=12 := by omega
    have lowOne : carry q 1=1 := by
      change (q 0+0)/10=1
      rw [twelve]
      decide
    have secondBound := ad.2.2.1 1 (by omega)
    have farTwo := edge.carry_bounds (J-2) (by omega)
    have secondCells := folded_carry_transition q J 1 (by omega) ad.2.2.2.1
    have secondOrdinary := secondCells.1
    have secondReflected := secondCells.2
    rw [lowOne] at secondOrdinary
    rw [show J-1-1=J-2 by omega] at secondReflected
    have delayOne := folded_delay_update q J 0 positive ad.2.2.2.1
    change extended q J (J-1)=(q 0+carry q (J-1))%10 at delayOne
    rw [twelve] at delayOne
    have secondMap : nextColumns q J 1=11 :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := folded_emission_overflow q J 1 (by omega) growing
    rw [secondMap,lowOne,delayOne] at secondEmission
    have choices :
        (q 1=8 ∧ carry q 2=0) ∨ (q 1=17 ∧ carry q 2=1) := by omega
    rcases choices with ⟨eight,_lowTwo⟩ | ⟨seventeen,lowTwo⟩
    · exact False.elim (actual_twelve_second_ne_eight (s-1) J w
        (by omega) before sourceRoom twelve eight)
    · have thirdBound := actual_twelve_seventeen_third_le_seventeen
        (s-1) J w (by omega) before sourceRoom twelve seventeen
      have farThree := edge.carry_bounds (J-3) (by omega)
      have thirdReflected := (folded_carry_transition q J 2 (by omega)
        ad.2.2.2.1).2
      rw [show J-1-2=J-3 by omega] at thirdReflected
      have delayTwo := folded_delay_update q J 1 (by omega) ad.2.2.2.1
      rw [show J-1-1=J-2 by omega,seventeen] at delayTwo
      have thirdMap : nextColumns q J 2=columnSum v (J+1) 2 :=
        edge.columns 2 (by omega)
      have thirdEmission := folded_emission_overflow q J 2 (by omega) growing
      rw [thirdMap,lowTwo,delayTwo] at thirdEmission
      rw [third] at thirdEmission
      have thirdCases :
          (q 2=7 ∧ carry q (J-2)=0) ∨
          (q 2=16 ∧ carry q (J-2)=1) := by omega
      have sourceFourthRoom : 4≤J := by
        by_contra small
        have three : J=3 := by omega
        have symmetry := ad.2.2.2.1 2 (by omega)
        rw [show J-1-2=0 by omega,twelve] at symmetry
        rcases thirdCases with ⟨seven,_cut⟩ | ⟨sixteen,_cut⟩ <;> omega
      obtain ⟨z,zCan,zEdge,zFlat,zHead,zLowOne,zRefOne,zLowTwo,zEquation⟩ :=
        actual_three_six_half_predecessor (s-1) J 6 17 w (by omega)
          before sourceRoom twelve seventeen (Or.inr rfl)
          (by intro impossible; omega)
      let b := columnSum z J
      have zCanonical : Canonical (orbit 196 (s-2)) z J := by
        simpa only [show s-1-1=s-2 by omega] using zCan
      have zSecondBit := zEdge.carry_bounds (J-2) (by omega)
      have zSecond : b 1=8 := by omega
      have zRefTwo : carry b (J-2)=1 := by omega
      have zAd : Admissible J b :=
        NormalizationBridge.canonical_admissible _ _ _ zCan
      have zThirdBound := zAd.2.2.1 2 (by omega)
      have zThirdBit := zEdge.carry_bounds (J-3) (by omega)
      have zThirdReflected := (folded_carry_transition b J 2 (by omega)
        zAd.2.2.2.1).2
      rw [show J-1-2=J-3 by omega,zRefTwo] at zThirdReflected
      have zThirdMap : nextColumns b J 2=q 2 := zEdge.columns 2 (by omega)
      have zThirdEmission := folded_emission_no_overflow b J 2 (by omega)
        zAd.2.2.2.1 zFlat
      rw [show J-1-2=J-3 by omega,zThirdMap,zLowTwo] at zThirdEmission
      have zHigh : 13≤b 2 := by
        rcases thirdCases with ⟨seven,_cut⟩ | ⟨sixteen,_cut⟩ <;> omega
      obtain ⟨u,uCan,uEdge,uFlat,uHead,uSecond,uLowOne,uRefOne,uLowTwo,uRefTwo⟩ :=
        actual_six_eight_high_third_predecessor (s-2) J z (by omega)
          zCanonical sourceFourthRoom zHead zSecond zHigh
      let p := columnSum u J
      have uCanonical : Canonical (orbit 196 (s-3)) u J := by
        simpa only [show s-2-1=s-3 by omega] using uCan
      have uData : (p 2=8 ∨ p 2=9 ∨ p 2=10) ∧ (p 2=9 → 7≤p 3) :=
        actual_three_four_third_modes_and_nine_fourth (s-3) J u (by omega)
          uCanonical sourceFourthRoom uHead uSecond
      have uAd : Admissible J p :=
        NormalizationBridge.canonical_admissible _ _ _ uCan
      have uThirdBit := uEdge.carry_bounds (J-3) (by omega)
      have uThirdReflected := (folded_carry_transition p J 2 (by omega)
        uAd.2.2.2.1).2
      rw [show J-1-2=J-3 by omega,uRefTwo] at uThirdReflected
      have uThirdMap : nextColumns p J 2=b 2 := uEdge.columns 2 (by omega)
      have uThirdEmission := folded_emission_no_overflow p J 2 (by omega)
        uAd.2.2.2.1 uFlat
      rw [show J-1-2=J-3 by omega,uThirdMap,uLowTwo] at uThirdEmission
      have selected :
          p 2=9 ∧ b 2=18 ∧ q 2=16 ∧
          carry p (J-3)=0 ∧ carry b (J-3)=0 := by
        rcases uData.1 with eight | nine | ten
        · rcases thirdCases with ⟨seven,_cut⟩ | ⟨sixteen,_cut⟩ <;> omega
        · rcases thirdCases with ⟨seven,_cut⟩ | ⟨sixteen,_cut⟩ <;> omega
        · rcases thirdCases with ⟨seven,_cut⟩ | ⟨sixteen,_cut⟩ <;> omega
      rcases selected with ⟨uThird,zThird,wThird,uRefThree,zRefThree⟩
      have uLowThree : carry p 3=0 := by
        change (p 2+carry p 2)/10=0
        rw [uThird,uLowTwo]
        decide
      have zLowThree : carry b 3=1 := by
        change (b 2+carry b 2)/10=1
        rw [zThird,zLowTwo]
        decide
      have wLowThree : carry q 3=1 := by
        change (q 2+carry q 2)/10=1
        rw [wThird,lowTwo]
        decide
      have uFourthBit := uEdge.carry_bounds (J-4) (by omega)
      have zFourthBit := zEdge.carry_bounds (J-4) (by omega)
      have wFourthBit := edge.carry_bounds (J-4) (by omega)
      have wFourthBound := ad.2.2.1 3 (by omega)
      have uFourthReflected := (folded_carry_transition p J 3 (by omega)
        uAd.2.2.2.1).2
      rw [show J-1-3=J-4 by omega,uRefThree] at uFourthReflected
      have zFourthReflected := (folded_carry_transition b J 3 (by omega)
        zAd.2.2.2.1).2
      rw [show J-1-3=J-4 by omega,zRefThree] at zFourthReflected
      have wFourthReflected := (folded_carry_transition q J 3 (by omega)
        ad.2.2.2.1).2
      rw [show J-1-3=J-4 by omega] at wFourthReflected
      have uFourthMap : nextColumns p J 3=b 3 := uEdge.columns 3 (by omega)
      have uFourthEmission := folded_emission_no_overflow p J 3 (by omega)
        uAd.2.2.2.1 uFlat
      rw [show J-1-3=J-4 by omega,uFourthMap,uLowThree] at uFourthEmission
      have zFourthMap : nextColumns b J 3=q 3 := zEdge.columns 3 (by omega)
      have zFourthEmission := folded_emission_no_overflow b J 3 (by omega)
        zAd.2.2.2.1 zFlat
      rw [show J-1-3=J-4 by omega,zFourthMap,zLowThree] at zFourthEmission
      have delayThree := folded_delay_update q J 2 (by omega) ad.2.2.2.1
      rw [show J-1-2=J-3 by omega,wThird] at delayThree
      have exactDelayThree : extended q J (J-3)=(16+carry q (J-3))%10 := by
        simpa only [show 2+1=3 by decide] using delayThree
      have fourthMap : nextColumns q J 3=columnSum v (J+1) 3 :=
        edge.columns 3 (by omega)
      have fourthEmission := folded_emission_overflow q J 3 (by omega) growing
      rw [fourthMap,wLowThree,exactDelayThree] at fourthEmission
      have uLower : 7≤p 3 := uData.2 uThird
      rcases fourth with six | eight <;> omega

theorem actual_fourteen_seven_three_fourth_excluded
    (s K : Nat) (v : Nat → Nat) (time : 12≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 4≤K) (head : columnSum v K 0=14)
    (second : columnSum v K 1=7) (third : columnSum v K 2=3)
    (fourth : columnSum v K 3=8 ∨ columnSum v K 3=9 ∨
      columnSum v K 3=17 ∨ columnSum v K 3=18) :
    False := by
  obtain ⟨w,u,wCan,wEdge,wFlat,wHead,wSecond,uCan,uEdge,_modes,uFlat,uHead,uSecond⟩ :=
    actual_fourteen_seven_two_flat s K v (by omega) canonical room head second
  let q := columnSum w K
  let p := columnSum u K
  have wAd : Admissible K q :=
    NormalizationBridge.canonical_admissible _ _ _ wCan
  have uAd : Admissible K p :=
    NormalizationBridge.canonical_admissible _ _ _ uCan
  have wLowOne : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [wHead]
    decide
  have wLowTwo : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [wSecond,wLowOne]
    decide
  have wSecondBit := wEdge.carry_bounds (K-2) (by omega)
  have wSecondMap : nextColumns q K 1=7 :=
    (wEdge.columns 1 (by omega)).trans second
  have wSecondEmission := folded_emission_no_overflow q K 1 (by omega)
    wAd.2.2.2.1 wFlat
  rw [show K-1-1=K-2 by omega,wSecondMap,wSecond,wLowOne] at wSecondEmission
  have wRefTwo : carry q (K-2)=1 := by omega
  have uLowOne : carry p 1=0 := by
    change (p 0+0)/10=0
    rw [uHead]
    decide
  have uLowTwo : carry p 2=1 := by
    change (p 1+carry p 1)/10=1
    rw [uSecond,uLowOne]
    decide
  have uSecondBit := uEdge.carry_bounds (K-2) (by omega)
  have uSecondMap : nextColumns p K 1=3 :=
    (uEdge.columns 1 (by omega)).trans wSecond
  have uSecondEmission := folded_emission_no_overflow p K 1 (by omega)
    uAd.2.2.2.1 uFlat
  rw [show K-1-1=K-2 by omega,uSecondMap,uSecond,uLowOne] at uSecondEmission
  have uRefTwo : carry p (K-2)=1 := by omega
  have uThirdUpper := actual_three_eleven_third_le_sixteen (s-2) K u
    (by omega) uCan room uHead uSecond
  have uThirdBit := uEdge.carry_bounds (K-3) (by omega)
  have uThirdReflected := (folded_carry_transition p K 2 (by omega)
    uAd.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,uRefTwo] at uThirdReflected
  have uThirdMap : nextColumns p K 2=q 2 := uEdge.columns 2 (by omega)
  have uThirdEmission := folded_emission_no_overflow p K 2 (by omega)
    uAd.2.2.2.1 uFlat
  rw [show K-1-2=K-3 by omega,uThirdMap,uLowTwo] at uThirdEmission
  have wThirdUpper : q 2≤14 := by omega
  have wThirdBit := wEdge.carry_bounds (K-3) (by omega)
  have wThirdReflected := (folded_carry_transition q K 2 (by omega)
    wAd.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,wRefTwo] at wThirdReflected
  have wThirdMap : nextColumns q K 2=columnSum v K 2 :=
    wEdge.columns 2 (by omega)
  have wThirdEmission := folded_emission_no_overflow q K 2 (by omega)
    wAd.2.2.2.1 wFlat
  rw [show K-1-2=K-3 by omega,wThirdMap,wLowTwo] at wThirdEmission
  rw [third] at wThirdEmission
  have selected :
      p 2=15 ∧ q 2=11 ∧ carry p (K-3)=0 ∧ carry q (K-3)=1 := by omega
  rcases selected with ⟨uThird,wThird,uRefThree,wRefThree⟩
  have uLowThree : carry p 3=1 := by
    change (p 2+carry p 2)/10=1
    rw [uThird,uLowTwo]
    decide
  have wLowThree : carry q 3=1 := by
    change (q 2+carry q 2)/10=1
    rw [wThird,wLowTwo]
    decide
  have uFourthBit := uEdge.carry_bounds (K-4) (by omega)
  have wFourthBit := wEdge.carry_bounds (K-4) (by omega)
  have wFourthBound := wAd.2.2.1 3 (by omega)
  have uFourthReflected := (folded_carry_transition p K 3 (by omega)
    uAd.2.2.2.1).2
  rw [show K-1-3=K-4 by omega,uRefThree] at uFourthReflected
  have wFourthReflected := (folded_carry_transition q K 3 (by omega)
    wAd.2.2.2.1).2
  rw [show K-1-3=K-4 by omega,wRefThree] at wFourthReflected
  have uFourthMap : nextColumns p K 3=q 3 := uEdge.columns 3 (by omega)
  have uFourthEmission := folded_emission_no_overflow p K 3 (by omega)
    uAd.2.2.2.1 uFlat
  rw [show K-1-3=K-4 by omega,uFourthMap,uLowThree] at uFourthEmission
  have wFourthMap : nextColumns q K 3=columnSum v K 3 :=
    wEdge.columns 3 (by omega)
  have wFourthEmission := folded_emission_no_overflow q K 3 (by omega)
    wAd.2.2.2.1 wFlat
  rw [show K-1-3=K-4 by omega,wFourthMap,wLowThree] at wFourthEmission
  have uFourth : p 3=6 ∨ p 3=8 := by
    rcases fourth with eight | nine | seventeen | eighteen <;> omega
  exact actual_three_eleven_fifteen_fourth_excluded (s-2) K u (by omega)
    uCan room uHead uSecond uThird uFourth

def BetaZeroSevenExcludedAt (r : Nat) : Prop :=
  BetaZeroSevenRestrictionAt r ∧
  (carry (ActualColumns (r-1)) (ActualWidth (r-1)-2)=0 →
    ActualColumns (r-3) 1≠7)

theorem same_beta_zero_seven_excluded
    (r : Nat) (time : 15≤r) (held : BetaZeroSevenRestrictionAt r) :
    BetaZeroSevenExcludedAt r := by
  refine ⟨held,?_⟩
  intro zero seven
  have restricted := held.2 zero seven
  have base := held.1
  let S := ActualColumns (r-1)
  let T := ActualColumns (r-2)
  let A := ActualColumns (r-3)
  let N := ActualWidth (r-1)
  let K := ActualWidth (r-3)
  let beta := carry S (N-2)
  let delta := carry A (K-2)
  let zeta := carry A (K-3)
  let kappa := carry A (K-4)
  change beta=0 at zero
  change A 1=7 at seven
  have deltaZero : delta=0 := restricted.1
  have aThird : A 2=3 := restricted.2
  have data := base.2.1
  dsimp only [ElevenFiveFourteenPortsAt] at data
  have tIndex : (r-1)-1=r-2 := by omega
  have aIndex : (r-1)-2=r-3 := by omega
  rw [tIndex,aIndex] at data
  obtain ⟨_pRoom,_tWidth,aRoom,_aWidth,_tAd,_tFlat,_tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,_tRefThree,aAd,_aGrow,_aMap,aHead,_aOrdOne,
    _epsilonBound,_deltaBound,zetaBound,kappaBound,_xiBound,
    _aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,_oldAThird,_aOrdThree,
    aDelayThree,_tFourth,_tOrdFour,_tRefFour,aFourth,_aOrdFour,
    aRefFour,_aDelayFour⟩ := data
  change 4≤K at aRoom
  change Admissible K A at aAd
  change A 0=14 at aHead
  change zeta≤1 at zetaBound
  change kappa≤1 at kappaBound
  change extended A K (K-3)+delta=3+5*beta+zeta at aDelayThree
  change T 3=(A 3+delta)%10+extended A K (K-3) at aFourth
  change zeta=(A 3+kappa)/10 at aRefFour
  rw [zero,deltaZero] at aDelayThree
  rw [deltaZero] at aFourth
  have fourthData := base.2.2.1
  dsimp only [GrowingFourteenFourthAt] at fourthData
  have tBounds : 11≤T 3 ∧ T 3≤13 := fourthData.2.2.2.1 zero
  have aBound := aAd.2.2.1 3 (by omega)
  have aModes : A 3=8 ∨ A 3=9 ∨ A 3=17 ∨ A 3=18 := by omega
  have ancestry := base.2.2.2
  obtain ⟨v,vCan,columns,_sevenHistory,_sixteenHistory⟩ := ancestry
  have sourceHead : columnSum v K 0=14 :=
    (columns 0 (by omega)).trans aHead
  have sourceSecond : columnSum v K 1=7 :=
    (columns 1 (by omega)).trans seven
  have sourceThird : columnSum v K 2=3 :=
    (columns 2 (by omega)).trans aThird
  have sourceFourth :
      columnSum v K 3=8 ∨ columnSum v K 3=9 ∨
      columnSum v K 3=17 ∨ columnSum v K 3=18 := by
    rw [columns 3 (by omega)]
    exact aModes
  exact actual_fourteen_seven_three_fourth_excluded (r-3) K v (by omega)
    vCan aRoom sourceHead sourceSecond sourceThird sourceFourth

def FourteenBetaZeroSevenExcludedAt (u : Nat) : Prop :=
  FourteenBetaZeroSevenAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    ActualColumns (u-16) 1=14 → BetaZeroSevenExcludedAt (u-17))

theorem same_growing_beta_zero_seven_excluded
    (u : Nat) (time : 32≤u) (held : FourteenBetaZeroSevenAt u) :
    FourteenBetaZeroSevenExcludedAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied epsilonZero alphaFourteen
  exact same_beta_zero_seven_excluded (u-17) (by omega)
    (held.2 secondOne supplied epsilonZero alphaFourteen)

def SuppliedBetaZeroSevenExcludedAt (t : Nat) : Prop :=
  SuppliedBetaZeroSevenAt t ∧
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenBetaZeroSevenExcludedAt (b-3))

theorem same_supplied_beta_zero_seven_excluded
    (t : Nat) (time : 110≤t) (previous : SuppliedBetaZeroSevenAt t) :
    SuppliedBetaZeroSevenExcludedAt t := by
  refine ⟨previous,?_⟩
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 32≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_beta_zero_seven_excluded (b-3) earlierRoom
    (joined.2.2 growing)

theorem same_supplied_k2_1191_beta_zero_seven_excluded
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u, u≤t → ¬ Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1)))
    (W : Nat) (e g : Nat → Nat)
    (flat : carry (columnSum d L) L=0)
    (low : ∀ i, i<L → columnSum d L i≤9)
    (incoming : Canonical (orbit 196 (t-2)) g W)
    (growing : carry (columnSum g W) W=1)
    (later : ∀ u, t-2<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K=0)
    (profile : IncomingEntryProfiledRun t L 2 W d e g)
    (prefix1191 : columnSum g W 0=11 ∧ columnSum g W 1=9 ∧
      columnSum g W 2=1) :
    ((((((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
    6≤W ∧ W+1=L ∧ SourceGuard (columnSum g W) W ∧
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (t-3)) w W ∧
      SameIncomingDigits w g W W ∧ carry (columnSum w W) W=0 ∧
      Predecessor1191Ports (columnSum w W) W ∧
      (∀ i, 3≤i → i<W →
        AlternatingBefore (columnSum g W) i →
        columnSum g W i≠(if i%2=0 then 1 else 8) →
        DeviationPorts (columnSum w W) (columnSum g W) W i) ∧
      (columnSum g W 3=0 →
        columnSum w W 1=9 ∧ columnSum w W 3=9 ∧
        carry (columnSum w W) 4=1 ∧
        carry (columnSum w W) (W-4)=1 ∧
        carry (columnSum w W) (W-3)=1) ∧
      (∀ c, W=2*c →
        (∀ j, 2≤j → 2*j<W →
          columnSum g W j=(if j%2=0 then 1 else 8)) →
        EvenCenterPorts (columnSum w W) (columnSum g W) W c ∧
        columnSum e L c=2 ∧ columnSum d L c=6) ∧
      (columnSum g W 3=0 → ActualEarlierFiveNineTenNineAt t W w) ∧
      (columnSum g W 3=0 → ActualEarlierFlatReturnAt t W w g) ∧
      (columnSum g W 3=0 → ActualEarlierFlatNoFourAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenLateAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenReturnAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenNoPositiveAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenOriginsAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierNinePredecessorAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFiveStepAt t W w g)
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t) ∧ SuppliedEightZeroFourFiveAt t) ∧ SuppliedEightZeroFourFourteenAt t) ∧ SuppliedBetaZeroSevenAt t) ∧ SuppliedBetaZeroSevenExcludedAt t := by
  have whole := same_supplied_k2_1191_beta_zero_seven
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_beta_zero_seven_excluded t time whole.2⟩

end Direct196Nongrowth.ActualThreeElevenFifteenFourthExcluded
