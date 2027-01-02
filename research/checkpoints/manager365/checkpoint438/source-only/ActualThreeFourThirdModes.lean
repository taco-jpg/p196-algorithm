import P196.Direct196Nongrowth.ActualThreeTwoExcluded

/- SOURCE_ONLY_UNCOMPILED.
Shared actual3/4 third modes and true fourth bound for the third9 case.
This consumes the actual3/2 exclusion and provides a connected prerequisite
for the disjoint beta0 and beta1 original-196 continuations.
No raw original caller is changed; those consumers are separate obligations.
-/
namespace Direct196Nongrowth.ActualThreeFourThirdModes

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

theorem actual_three_zero_third_ge_nine
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=3)
    (second : columnSum v K 1=0) :
    9≤columnSum v K 2 := by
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
    have secondCells := folded_carry_transition q K 1 (by omega) ad.2.2.2.1
    have secondOrdinary := secondCells.1
    have secondReflected := secondCells.2
    rw [lowOne] at secondOrdinary
    rw [show K-1-1=K-2 by omega,farOne] at secondReflected
    have secondMap : nextColumns q K 1=0 :=
      (edge.columns 1 (by omega)).trans second
    have emission := next_column_no_overflow q K 1 (by omega) ad.2.2.2.1 flat
    rw [show K-1-1=K-2 by omega,secondMap,farOne,lowOne] at emission
    have ten : q 1=10 ∧ carry q 2=1 ∧ carry q (K-2)=0 := by omega
    have tail := actualBound.2.2.2 (by omega)
    have sourceThirdLower : 8≤q 2 := by omega
    have thirdReflected := (folded_carry_transition q K 2 (by omega)
      ad.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,ten.2.2] at thirdReflected
    have thirdMap : nextColumns q K 2=columnSum v K 2 :=
      edge.columns 2 (by omega)
    have thirdEmission := folded_emission_no_overflow q K 2 (by omega)
      ad.2.2.2.1 flat
    rw [show K-1-2=K-3 by omega,thirdMap,ten.2.1] at thirdEmission
    omega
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
    have secondBound := ad.2.2.1 1 secondRoom
    have farTwo := edge.carry_bounds (J-2) (by omega)
    have secondCells := folded_carry_transition q J 1 secondRoom ad.2.2.2.1
    have secondOrdinary := secondCells.1
    have secondReflected := secondCells.2
    rw [lowOne] at secondOrdinary
    rw [show J-1-1=J-2 by omega] at secondReflected
    have delayOne := folded_delay_update q J 0 positive ad.2.2.2.1
    change extended q J (J-1)=(q 0+carry q (J-1))%10 at delayOne
    rw [twelve] at delayOne
    have secondMap : nextColumns q J 1=0 :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := folded_emission_overflow q J 1 secondRoom growing
    rw [secondMap,lowOne,delayOne] at secondEmission
    omega

theorem actual_six_five_third_ge_nine
    (s K : Nat) (v : Nat → Nat) (time : 5≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=6)
    (second : columnSum v K 1=5) :
    9≤columnSum v K 2 := by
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
    have secondMap : nextColumns q K 1=5 :=
      (edge.columns 1 (by omega)).trans second
    have emission := next_column_no_overflow q K 1 (by omega) ad.2.2.2.1 flat
    rw [show K-1-1=K-2 by omega,secondMap,farOne,lowOne] at emission
    have two : q 1=2 := by omega
    exact False.elim (actual_three_two_excluded (s-1) K w (by omega)
      before room one two)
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
    have secondMap : nextColumns q J 1=5 :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := folded_emission_overflow q J 1 secondRoom growing
    rw [secondMap,lowOne,delayOne] at secondEmission
    have nine : q 1=9 ∧ carry q 2=1 ∧ carry q (J-2)=0 := by omega
    have sourceRoom : 3≤J := by
      by_contra small
      have two : J=2 := by omega
      have symmetry := ad.2.2.2.1 1 secondRoom
      rw [show J-1-1=0 by omega,nine.1,fifteen] at symmetry
      omega
    have delayTwo := folded_delay_update q J 1 secondRoom ad.2.2.2.1
    rw [show J-1-1=J-2 by omega,nine.1,nine.2.2] at delayTwo
    have exactDelay : extended q J (J-2)=9 := by
      simpa only [show 1+1=2 by decide,Nat.add_zero] using delayTwo
    have thirdMap : nextColumns q J 2=columnSum v (J+1) 2 :=
      edge.columns 2 (by omega)
    have thirdEmission := folded_emission_overflow q J 2 (by omega) growing
    rw [thirdMap,exactDelay] at thirdEmission
    omega

theorem actual_twelve_one_third_modes
    (s K : Nat) (v : Nat → Nat) (time : 3≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=12)
    (second : columnSum v K 1=1) :
    columnSum v K 2=16 ∨ columnSum v K 2=17 := by
  obtain ⟨w,wCan,wEdge,wFlat,wHead,wLowOne,wRefOne,wLowTwo,wEquation⟩ :=
    actual_three_six_half_predecessor s K 6 1 v (by omega)
      canonical room head second (Or.inr rfl) (by intro impossible; omega)
  let q := columnSum w K
  have wSecondBit := wEdge.carry_bounds (K-2) (by omega)
  have wSecond : q 1=0 := by omega
  have wRefTwo : carry q (K-2)=1 := by omega
  obtain ⟨u,uCan,uEdge,uFlat,uHead,uLowOne,uRefOne,uLowTwo,uEquation⟩ :=
    actual_three_six_half_predecessor (s-1) K 3 0 w (by omega)
      wCan room wHead wSecond (Or.inl rfl) (by intro _; decide)
  let p := columnSum u K
  have uSecondBit := uEdge.carry_bounds (K-2) (by omega)
  have uSecond : p 1=0 := by omega
  have uRefTwo : carry p (K-2)=0 := by omega
  have uThirdLower := actual_three_zero_third_ge_nine (s-2) K u (by omega)
    (by simpa only [show s-1-1=s-2 by omega] using uCan)
    room uHead uSecond
  have uAd : Admissible K p :=
    NormalizationBridge.canonical_admissible _ _ _ uCan
  have wAd : Admissible K q :=
    NormalizationBridge.canonical_admissible _ _ _ wCan
  have uReflected := (folded_carry_transition p K 2 (by omega) uAd.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,uRefTwo] at uReflected
  have uThird : p 2=9 := by omega
  have uRefThree : carry p (K-3)=0 := by omega
  have uMap : nextColumns p K 2=q 2 := uEdge.columns 2 (by omega)
  have uEmission := folded_emission_no_overflow p K 2 (by omega) uAd.2.2.2.1 uFlat
  rw [show K-1-2=K-3 by omega,uMap,uLowTwo,uThird,uRefThree] at uEmission
  have wThird : q 2=18 := by omega
  have wRefThreeBound := wEdge.carry_bounds (K-3) (by omega)
  have wMap : nextColumns q K 2=columnSum v K 2 := wEdge.columns 2 (by omega)
  have wEmission := folded_emission_no_overflow q K 2 (by omega) wAd.2.2.2.1 wFlat
  rw [show K-1-2=K-3 by omega,wMap,wLowTwo,wThird] at wEmission
  omega

theorem actual_twelve_ten_third_eq_eighteen
    (s K : Nat) (v : Nat → Nat) (time : 6≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=12)
    (second : columnSum v K 1=10) :
    columnSum v K 2=18 := by
  obtain ⟨w,wCan,wEdge,wFlat,wHead,wLowOne,wRefOne,wLowTwo,wEquation⟩ :=
    actual_three_six_half_predecessor s K 6 10 v (by omega)
      canonical room head second (Or.inr rfl) (by intro impossible; omega)
  let q := columnSum w K
  have wSecondBit := wEdge.carry_bounds (K-2) (by omega)
  have wSecond : q 1=5 := by omega
  have wRefTwo : carry q (K-2)=0 := by omega
  have wThirdLower := actual_six_five_third_ge_nine (s-1) K w (by omega)
    wCan room wHead wSecond
  have ad : Admissible K q :=
    NormalizationBridge.canonical_admissible _ _ _ wCan
  have reflectedThird := (folded_carry_transition q K 2 (by omega)
    ad.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,wRefTwo] at reflectedThird
  have wThird : q 2=9 := by omega
  have wRefThree : carry q (K-3)=0 := by omega
  have thirdMap : nextColumns q K 2=columnSum v K 2 := wEdge.columns 2 (by omega)
  have emission := folded_emission_no_overflow q K 2 (by omega) ad.2.2.2.1 wFlat
  rw [show K-1-2=K-3 by omega,thirdMap,wLowTwo,wThird,wRefThree] at emission
  omega

theorem actual_three_four_third_modes_and_nine_fourth
    (s K : Nat) (v : Nat → Nat) (time : 7≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 4≤K) (head : columnSum v K 0=3)
    (second : columnSum v K 1=4) :
    (columnSum v K 2=8 ∨ columnSum v K 2=9 ∨ columnSum v K 2=10) ∧
      (columnSum v K 2=9 → 7≤columnSum v K 3) := by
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
    have secondCells := folded_carry_transition q K 1 (by omega) ad.2.2.2.1
    have secondOrdinary := secondCells.1
    have secondReflected := secondCells.2
    rw [lowOne] at secondOrdinary
    rw [show K-1-1=K-2 by omega,farOne] at secondReflected
    have secondMap : nextColumns q K 1=4 :=
      (edge.columns 1 (by omega)).trans second
    have emission := next_column_no_overflow q K 1 (by omega) ad.2.2.2.1 flat
    rw [show K-1-1=K-2 by omega,secondMap,farOne,lowOne] at emission
    omega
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
    have secondBound := ad.2.2.1 1 secondRoom
    have farTwo := edge.carry_bounds (J-2) (by omega)
    have secondCells := folded_carry_transition q J 1 secondRoom ad.2.2.2.1
    have secondOrdinary := secondCells.1
    have secondReflected := secondCells.2
    rw [lowOne] at secondOrdinary
    rw [show J-1-1=J-2 by omega] at secondReflected
    have delayOne := folded_delay_update q J 0 positive ad.2.2.2.1
    change extended q J (J-1)=(q 0+carry q (J-1))%10 at delayOne
    rw [twelve] at delayOne
    have secondMap : nextColumns q J 1=4 :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := folded_emission_overflow q J 1 secondRoom growing
    rw [secondMap,lowOne,delayOne] at secondEmission
    have secondModes :
        (q 1=1 ∧ carry q 2=0) ∨ (q 1=10 ∧ carry q 2=1) := by omega
    have sourceCases :
        (q 1=1 ∧ carry q 2=0 ∧ (q 2=16 ∨ q 2=17)) ∨
        (q 1=10 ∧ carry q 2=1 ∧ q 2=18) := by
      rcases secondModes with ⟨one,low⟩ | ⟨ten,low⟩
      · have third := actual_twelve_one_third_modes (s-1) J w (by omega)
          before (by omega) twelve one
        exact Or.inl ⟨one,low,third⟩
      · have third := actual_twelve_ten_third_eq_eighteen (s-1) J w (by omega)
          before (by omega) twelve ten
        exact Or.inr ⟨ten,low,third⟩
    have thirdRange : 16≤q 2 ∧ q 2≤18 := by
      rcases sourceCases with ⟨_one,_low,modes⟩ | ⟨_ten,_low,eighteen⟩
      · rcases modes with sixteen | seventeen <;> omega
      · omega
    have farThreeBound := edge.carry_bounds (J-3) (by omega)
    have reflectedThird := (folded_carry_transition q J 2 (by omega)
      ad.2.2.2.1).2
    rw [show J-1-2=J-3 by omega] at reflectedThird
    have refTwo : carry q (J-2)=1 := by omega
    have delayTwo := folded_delay_update q J 1 secondRoom ad.2.2.2.1
    rw [show J-1-1=J-2 by omega,refTwo] at delayTwo
    have exactDelayTwo : extended q J (J-2)=(q 1+1)%10 := by
      simpa only [show 1+1=2 by decide] using delayTwo
    have thirdMap : nextColumns q J 2=columnSum v (J+1) 2 :=
      edge.columns 2 (by omega)
    have thirdEmission := folded_emission_overflow q J 2 (by omega) growing
    rw [thirdMap,exactDelayTwo] at thirdEmission
    constructor
    · rcases sourceCases with ⟨_one,_low,modes⟩ | ⟨_ten,_low,eighteen⟩
      · rcases modes with sixteen | seventeen <;> omega
      · omega
    · intro targetNine
      have sourceThird : q 2=17 := by
        rcases sourceCases with ⟨_one,_low,modes⟩ | ⟨_ten,_low,eighteen⟩
        · rcases modes with sixteen | seventeen <;> omega
        · omega
      have sourceFourthRoom : 4≤J := by
        by_contra small
        have three : J=3 := by omega
        have symmetry := ad.2.2.2.1 2 (by omega)
        rw [show J-1-2=0 by omega,sourceThird,twelve] at symmetry
        omega
      have delayThree := folded_delay_update q J 2 (by omega) ad.2.2.2.1
      rw [show J-1-2=J-3 by omega,sourceThird] at delayThree
      have exactDelayThree : extended q J (J-3)=(17+carry q (J-3))%10 := by
        simpa only [show 2+1=3 by decide] using delayThree
      have fourthMap : nextColumns q J 3=columnSum v (J+1) 3 :=
        edge.columns 3 (by omega)
      have fourthEmission := folded_emission_overflow q J 3 (by omega) growing
      rw [fourthMap,exactDelayThree] at fourthEmission
      omega

end Direct196Nongrowth.ActualThreeFourThirdModes
