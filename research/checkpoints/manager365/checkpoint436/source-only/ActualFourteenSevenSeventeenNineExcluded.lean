import P196.Direct196Nongrowth.ActualFourteenSevenSixteenAncestry

/- SOURCE_ONLY_UNCOMPILED.
Connected consumer for the beta1 actual head14/second7 route.
Both true width modes and coefficient9 carry aliases are retained until
the original equations exclude them. The14/16 and beta0 routes remain.
No original17 premise, canonical witness, or whole caller is replaced.
-/
namespace Direct196Nongrowth.ActualFourteenSevenSeventeenNineExcluded

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem actual_three_eleven_eighteen_fourth_le_nine
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 4≤K) (head : columnSum v K 0=3)
    (second : columnSum v K 1=11) (third : columnSum v K 2=18) :
    columnSum v K 3≤9 := by
  have five : 5≤K := by
    by_contra small
    have four : K=4 := by omega
    have symmetry := columnSum_symmetric v K 2 (by omega)
    rw [show K-1-2=1 by omega,third,second] at symmetry
    omega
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
    have ordinary := (folded_carry_transition q K 1 (by omega)
      ad.2.2.2.1).1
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
    have sourceRoom : 4≤J := by omega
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
    have delayOne := folded_delay_update q J 0 (by omega) ad.2.2.2.1
    change extended q J (J-1)=(q 0+carry q (J-1))%10 at delayOne
    rw [twelve] at delayOne
    have secondMap : nextColumns q J 1=11 :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := folded_emission_overflow q J 1 (by omega) growing
    rw [secondMap,lowOne,delayOne] at secondEmission
    have choices :
        (q 1=8 ∧ carry q 2=0) ∨ (q 1=17 ∧ carry q 2=1) := by omega
    have thirdBound := ad.2.2.1 2 (by omega)
    have farThree := edge.carry_bounds (J-3) (by omega)
    have delayTwo := folded_delay_update q J 1 (by omega) ad.2.2.2.1
    rw [show J-1-1=J-2 by omega] at delayTwo
    have thirdMap : nextColumns q J 2=18 :=
      (edge.columns 2 (by omega)).trans third
    have thirdEmission := folded_emission_overflow q J 2 (by omega) growing
    rcases choices with ⟨eight,lowTwo⟩ | ⟨seventeen,lowTwo⟩
    · rw [eight] at delayTwo
      rw [thirdMap,lowTwo,delayTwo] at thirdEmission
      have thirdNine : q 2=9 := by omega
      have reflectedTwo : carry q (J-2)=1 := by omega
      have thirdCells := folded_carry_transition q J 2 (by omega) ad.2.2.2.1
      have thirdOrdinary := thirdCells.1
      have thirdReflected := thirdCells.2
      rw [show J-1-2=J-3 by omega,reflectedTwo,thirdNine] at thirdReflected
      have reflectedThree : carry q (J-3)=1 := by omega
      rw [thirdNine,lowTwo] at thirdOrdinary
      have lowThree : carry q 3=0 := by omega
      have delayThree := folded_delay_update q J 2 (by omega) ad.2.2.2.1
      rw [show J-1-2=J-3 by omega,thirdNine,reflectedThree] at delayThree
      have zeroDelay : extended q J (J-3)=0 := by
        simpa only [show 2+1=3 by decide] using delayThree
      have fourthMap : nextColumns q J 3=columnSum v (J+1) 3 :=
        edge.columns 3 (by omega)
      have fourthEmission := folded_emission_overflow q J 3 (by omega) growing
      rw [fourthMap,lowThree,zeroDelay] at fourthEmission
      omega
    · rw [seventeen] at delayTwo
      rw [thirdMap,lowTwo,delayTwo] at thirdEmission
      omega

private theorem flat_high_third
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (flat : carry q K=0) (reflectedTwo : carry q (K-2)=1)
    (mode : (carry q 2=0 ∧ nextColumns q K 2=17) ∨
      (carry q 2=1 ∧ nextColumns q K 2=18)) :
    q 2=18 ∧ carry q 3=1 ∧ carry q (K-3)=1 := by
  have bound := ad.2.2.1 2 (by omega)
  have bit := carry_bounded q K ad.2.2.1 (K-3) (by omega)
  have cells := folded_carry_transition q K 2 (by omega) ad.2.2.2.1
  have ordinary := cells.1
  have reflected := cells.2
  rw [show K-1-2=K-3 by omega,reflectedTwo] at reflected
  have emission := next_column_no_overflow q K 2 (by omega) ad.2.2.2.1 flat
  rw [show K-1-2=K-3 by omega,reflectedTwo] at emission
  rcases mode with ⟨low,image⟩ | ⟨low,image⟩
  · rw [low] at ordinary
    rw [low,image] at emission
    omega
  · rw [low] at ordinary
    rw [low,image] at emission
    omega

private theorem flat_fourth_from_high_cuts
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (flat : carry q K=0) (ordinaryThree : carry q 3=1)
    (reflectedThree : carry q (K-3)=1) :
    (nextColumns q K 3=9 → q 3=14) ∧
    (nextColumns q K 3=14 → q 3=16) := by
  have bound := ad.2.2.1 3 (by omega)
  have bit := carry_bounded q K ad.2.2.1 (K-4) (by omega)
  have cells := folded_carry_transition q K 3 (by omega) ad.2.2.2.1
  have ordinary := cells.1
  have reflected := cells.2
  rw [show K-1-3=K-4 by omega,reflectedThree] at reflected
  rw [ordinaryThree] at ordinary
  have emission := next_column_no_overflow q K 3 (by omega) ad.2.2.2.1 flat
  rw [show K-1-3=K-4 by omega,ordinaryThree,reflectedThree] at emission
  constructor
  · intro nine
    rw [nine] at emission
    omega
  · intro fourteen
    rw [fourteen] at emission
    omega

theorem actual_fourteen_seven_seventeen_nine_excluded
    (s K : Nat) (v : Nat → Nat) (time : 3≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 4≤K)
    (head : columnSum v K 0=14) (second : columnSum v K 1=7)
    (third : columnSum v K 2=17) (fourth : columnSum v K 3=9) : False := by
  obtain ⟨w,u,wCan,wEdge,wFlat,wHead,wSecond,uCan,uEdge,_modes,uFlat,uHead,uSecond⟩ :=
    actual_fourteen_seven_two_flat s K v (by omega) canonical room head second
  let q := columnSum w K
  have wAd : Admissible K q :=
    NormalizationBridge.canonical_admissible _ _ _ wCan
  have wLowOne : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [wHead]
    decide
  have wLowTwo : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [wSecond,wLowOne]
    decide
  have wSecondBit := wEdge.carry_bounds (K-2) (by omega)
  have wSecondImage : nextColumns q K 1=7 :=
    (wEdge.columns 1 (by omega)).trans second
  have wSecondEmission := folded_emission_no_overflow q K 1 (by omega)
    wAd.2.2.2.1 wFlat
  rw [show K-1-1=K-2 by omega,wSecondImage,wSecond,wLowOne] at wSecondEmission
  have wReflectedTwo : carry q (K-2)=1 := by omega
  have wThirdImage : nextColumns q K 2=17 :=
    (wEdge.columns 2 (by omega)).trans third
  have wThird := flat_high_third q K wAd room wFlat wReflectedTwo
    (Or.inl ⟨wLowTwo,wThirdImage⟩)
  have wFourthImage : nextColumns q K 3=9 :=
    (wEdge.columns 3 (by omega)).trans fourth
  have wFourteen : q 3=14 :=
    (flat_fourth_from_high_cuts q K wAd room wFlat wThird.2.1 wThird.2.2).1
      wFourthImage
  let p := columnSum u K
  have uAd : Admissible K p :=
    NormalizationBridge.canonical_admissible _ _ _ uCan
  have uLowOne : carry p 1=0 := by
    change (p 0+0)/10=0
    rw [uHead]
    decide
  have uLowTwo : carry p 2=1 := by
    change (p 1+carry p 1)/10=1
    rw [uSecond,uLowOne]
    decide
  have uSecondBit := uEdge.carry_bounds (K-2) (by omega)
  have uSecondImage : nextColumns p K 1=3 :=
    (uEdge.columns 1 (by omega)).trans wSecond
  have uSecondEmission := folded_emission_no_overflow p K 1 (by omega)
    uAd.2.2.2.1 uFlat
  rw [show K-1-1=K-2 by omega,uSecondImage,uSecond,uLowOne] at uSecondEmission
  have uReflectedTwo : carry p (K-2)=1 := by omega
  have uThirdImage : nextColumns p K 2=18 :=
    (uEdge.columns 2 (by omega)).trans wThird.1
  have uThird := flat_high_third p K uAd room uFlat uReflectedTwo
    (Or.inr ⟨uLowTwo,uThirdImage⟩)
  have uFourthImage : nextColumns p K 3=14 :=
    (uEdge.columns 3 (by omega)).trans wFourteen
  have uSixteen : p 3=16 :=
    (flat_fourth_from_high_cuts p K uAd room uFlat uThird.2.1 uThird.2.2).2
      uFourthImage
  have cap := actual_three_eleven_eighteen_fourth_le_nine (s-2) K u
    (by omega) uCan room uHead uSecond uThird.1
  omega

#print axioms actual_three_eleven_eighteen_fourth_le_nine
#print axioms actual_fourteen_seven_seventeen_nine_excluded

end Direct196Nongrowth.ActualFourteenSevenSeventeenNineExcluded
