import P196.Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen

/- SOURCE_ONLY_UNCOMPILED.
Connected beta0 restriction at the original SAME A. Actual12/8 is excluded;
actual3/11 has third at most16, hence actual14/7 has third at most9.
The whole original17 statement remains the first conjunct. Beta0 Asecond16,
delta0 fourth continuations, beta1, Q9 and other siblings remain open.
-/
namespace Direct196Nongrowth.ActualThreeElevenThirdBound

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

private theorem actual_three_six_half_predecessor
    (s K n b : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=2*n)
    (second : columnSum v K 1=b)
    (modes : n=3 ∨ n=6) (small : n=3 → b<5) :
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (s-1)) w K ∧ SameIncomingDigits w v K K ∧
      carry (columnSum w K) K=0 ∧ columnSum w K 0=n ∧
      carry (columnSum w K) 1=0 ∧ carry (columnSum w K) (K-1)=0 ∧
      carry (columnSum w K) 2=0 ∧
      b=2*columnSum w K 1+carry (columnSum w K) (K-2) := by
  obtain ⟨w,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    calc
      step (orbit 196 (s-1))=orbit 196 (s-1+1) := rfl
      _=orbit 196 s := by rw [show s-1+1=s by omega]
  have edge := canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w v before canonical stepEquation
  rcases edge.digits with ⟨flat,sameWidth,_digits⟩ |
    ⟨growing,grownWidth,digits⟩
  · subst J
    let q := columnSum w K
    have admissible : Admissible K q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have lowZero : carry q 0=0 := rfl
    have headCell := folded_carry_transition q K 0 (by omega)
      admissible.2.2.2.1
    have headOrdinary := headCell.1
    change carry q 1=q 0/10 at headOrdinary
    have headReflected := headCell.2
    simp only [Nat.sub_zero] at headReflected
    rw [flat] at headReflected
    have headBit := edge.carry_bounds (K-1) (by omega)
    have headMap : nextColumns q K 0=2*n :=
      (edge.columns 0 (by omega)).trans head
    have headEmission := next_column_no_overflow q K 0 (by omega)
      admissible.2.2.2.1 flat
    simp only [Nat.sub_zero] at headEmission
    rw [headMap,flat,lowZero] at headEmission
    have headHalf : q 0=n := by omega
    have lowOne : carry q 1=0 := by omega
    have highOne : carry q (K-1)=0 := by omega
    have secondCell := folded_carry_transition q K 1 (by omega)
      admissible.2.2.2.1
    have secondOrdinary := secondCell.1
    have secondReflected := secondCell.2
    rw [show K-1-1=K-2 by omega,highOne] at secondReflected
    have lowTwo : carry q 2=0 := by
      rw [lowOne] at secondOrdinary
      omega
    have secondMap : nextColumns q K 1=b :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := next_column_no_overflow q K 1 (by omega)
      admissible.2.2.2.1 flat
    rw [show K-1-1=K-2 by omega,secondMap,highOne,lowOne,lowTwo]
      at secondEmission
    exact ⟨w,before,edge,flat,headHalf,lowOne,highOne,lowTwo,by omega⟩
  · subst K
    let q := columnSum w J
    have admissible : Admissible J q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have positive : 0<J := before.1
    have firstRoom : 1<J := by omega
    have lastRoom : J-1<J := by omega
    have units := digits 0 (by omega)
    have leading := digits J (by omega)
    have actualOne : extended q J J=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rw [actualOne] at leading
    have unitsOutput : output q 0=v 0 := by
      simpa only [extended,positive,if_true] using units
    change (q 0+0)%10=v 0 at unitsOutput
    have targetHead : v 0+v J=2*n := by
      simpa only [columnSum,reflected,Nat.add_sub_cancel,Nat.sub_zero] using head
    have headBound := admissible.2.2.1 0 positive
    have farBit := edge.carry_bounds (J-1) (by omega)
    have headReflected := (folded_carry_transition q J 0 positive
      admissible.2.2.2.1).2
    simp only [Nat.sub_zero] at headReflected
    rw [growing] at headReflected
    have smallHead : q 0=9+2*n ∧ n=3 := by
      rcases modes with three | six <;> omega
    have smallBound : b<5 := small smallHead.2
    have symmetry : q (J-1)=q 0 := by
      simpa only [show J-1-(J-1)=0 by omega] using
        admissible.2.2.2.1 (J-1) lastRoom
    have secondMap : nextColumns q J 1=b :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := folded_emission_overflow q J 1 firstRoom growing
    simp only [extended,if_pos lastRoom,output] at secondEmission
    rw [secondMap,symmetry,smallHead.1] at secondEmission
    omega

theorem actual_three_two_third_ge_nine
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=3)
    (second : columnSum v K 1=2) :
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
    have secondMap : nextColumns q K 1=2 :=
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
    have secondMap : nextColumns q J 1=2 :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := folded_emission_overflow q J 1 secondRoom growing
    rw [secondMap,lowOne,delayOne] at secondEmission
    have nine : q 1=9 ∧ carry q 2=1 ∧ carry q (J-2)=0 := by omega
    have sourceRoom : 3≤J := by
      by_contra small
      have two : J=2 := by omega
      have symmetry := ad.2.2.2.1 1 secondRoom
      rw [show J-1-1=0 by omega,nine.1,twelve] at symmetry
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

theorem actual_twelve_second_ne_eight
    (s K : Nat) (v : Nat → Nat) (time : 3≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=12) :
    columnSum v K 1≠8 := by
  intro second
  obtain ⟨w,wCan,wEdge,wFlat,wHead,wLowOne,wRefOne,wLowTwo,wEquation⟩ :=
    actual_three_six_half_predecessor s K 6 8 v (by omega)
      canonical room head second (Or.inr rfl) (by intro impossible; omega)
  let q := columnSum w K
  have wSecondBit := wEdge.carry_bounds (K-2) (by omega)
  have wSecond : q 1=4 := by omega
  have wRefTwo : carry q (K-2)=0 := by omega
  obtain ⟨u,uCan,uEdge,uFlat,uHead,uLowOne,uRefOne,uLowTwo,uEquation⟩ :=
    actual_three_six_half_predecessor (s-1) K 3 4 w (by omega)
      wCan room wHead wSecond (Or.inl rfl) (by intro _; decide)
  let p := columnSum u K
  have uSecondBit := uEdge.carry_bounds (K-2) (by omega)
  have uSecond : p 1=2 := by omega
  have uRefTwo : carry p (K-2)=0 := by omega
  have uThirdLower := actual_three_two_third_ge_nine (s-2) K u (by omega)
    (by simpa only [show s-1-1=s-2 by omega] using uCan)
    room uHead uSecond
  have wAd : Admissible K q :=
    NormalizationBridge.canonical_admissible _ _ _ wCan
  have uAd : Admissible K p :=
    NormalizationBridge.canonical_admissible _ _ _ uCan
  have wReflected := (folded_carry_transition q K 2 (by omega) wAd.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,wRefTwo] at wReflected
  have wThirdUpper : q 2≤9 := by omega
  have uReflected := (folded_carry_transition p K 2 (by omega) uAd.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,uRefTwo] at uReflected
  have thirdMap : nextColumns p K 2=q 2 := uEdge.columns 2 (by omega)
  have emission := folded_emission_no_overflow p K 2 (by omega) uAd.2.2.2.1 uFlat
  rw [show K-1-2=K-3 by omega,thirdMap,uLowTwo] at emission
  omega

theorem actual_twelve_seventeen_third_le_seventeen
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=12)
    (second : columnSum v K 1=17) :
    columnSum v K 2≤17 := by
  obtain ⟨w,wCan,wEdge,wFlat,_wHead,_wLowOne,_wRefOne,wLowTwo,equation⟩ :=
    actual_three_six_half_predecessor s K 6 17 v time
      canonical room head second (Or.inr rfl) (by intro impossible; omega)
  let q := columnSum w K
  have ad : Admissible K q :=
    NormalizationBridge.canonical_admissible _ _ _ wCan
  have secondBit := wEdge.carry_bounds (K-2) (by omega)
  have reflectedTwo : carry q (K-2)=1 := by omega
  have thirdBound := ad.2.2.1 2 (by omega)
  have thirdBit := wEdge.carry_bounds (K-3) (by omega)
  have reflected := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,reflectedTwo] at reflected
  have thirdMap : nextColumns q K 2=columnSum v K 2 :=
    wEdge.columns 2 (by omega)
  have emission := folded_emission_no_overflow q K 2 (by omega) ad.2.2.2.1 wFlat
  rw [show K-1-2=K-3 by omega,thirdMap,wLowTwo] at emission
  omega

theorem actual_three_eleven_third_le_sixteen
    (s K : Nat) (v : Nat → Nat) (time : 4≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 4≤K) (head : columnSum v K 0=3)
    (second : columnSum v K 1=11) :
    columnSum v K 2≤16 := by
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
      omega

theorem actual_fourteen_seven_third_le_nine
    (s K : Nat) (v : Nat → Nat) (time : 6≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 4≤K) (head : columnSum v K 0=14)
    (second : columnSum v K 1=7) :
    columnSum v K 2≤9 := by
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
  omega

def BetaZeroSevenRestrictionAt (r : Nat) : Prop :=
  TwoSevenSevenFourteenAt r ∧
  (carry (ActualColumns (r-1)) (ActualWidth (r-1)-2)=0 →
    ActualColumns (r-3) 1=7 →
    carry (ActualColumns (r-3)) (ActualWidth (r-3)-2)=0 ∧
      ActualColumns (r-3) 2=3)

theorem same_beta_zero_seven_restriction
    (r : Nat) (time : 9≤r) (held : TwoSevenSevenFourteenAt r) :
    BetaZeroSevenRestrictionAt r := by
  refine ⟨held,?_⟩
  intro zero seven
  have data := held.2.1
  dsimp only [ElevenFiveFourteenPortsAt] at data
  have tIndex : (r-1)-1=r-2 := by omega
  have aIndex : (r-1)-2=r-3 := by omega
  rw [tIndex,aIndex] at data
  obtain ⟨_pRoom,_tWidth,aRoom,_aWidth,_tAd,_tFlat,_tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,_tRefThree,_aAd,_aGrow,_aMap,aHead,_aOrdOne,
    _epsilonBound,_deltaBound,_zetaBound,_kappaBound,_xiBound,
    _aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,aThird,_aOrdThree,
    _aDelayThree,_tFourth,_tOrdFour,_tRefFour,_aFourth,_aOrdFour,
    _aRefFour,_aDelayFour⟩ := data
  change 4≤ActualWidth (r-3) at aRoom
  change ActualColumns (r-3) 0=14 at aHead
  change ActualColumns (r-3) 2=
    3+5*carry (ActualColumns (r-1)) (ActualWidth (r-1)-2)+
      9*carry (ActualColumns (r-3)) (ActualWidth (r-3)-2) at aThird
  rw [zero] at aThird
  have ancestry := held.2.2.2
  obtain ⟨v,vCan,columns,_sevenHistory,_sixteenHistory⟩ := ancestry
  have sourceHead : columnSum v (ActualWidth (r-3)) 0=14 :=
    (columns 0 (by omega)).trans aHead
  have sourceSecond : columnSum v (ActualWidth (r-3)) 1=7 :=
    (columns 1 (by omega)).trans seven
  have thirdBound := actual_fourteen_seven_third_le_nine
    (r-3) (ActualWidth (r-3)) v (by omega)
    vCan aRoom sourceHead sourceSecond
  rw [columns 2 (by omega)] at thirdBound
  have deltaZero :
      carry (ActualColumns (r-3)) (ActualWidth (r-3)-2)=0 := by omega
  exact ⟨deltaZero,by omega⟩

def FourteenBetaZeroSevenAt (u : Nat) : Prop :=
  FourteenEightZeroFourFourteenAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    ActualColumns (u-16) 1=14 → BetaZeroSevenRestrictionAt (u-17))

theorem same_growing_beta_zero_seven
    (u : Nat) (time : 26≤u) (held : FourteenEightZeroFourFourteenAt u) :
    FourteenBetaZeroSevenAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied epsilonZero alphaFourteen
  have ports := held.2 secondOne supplied epsilonZero
  exact same_beta_zero_seven_restriction (u-17) (by omega)
    (ports.2 alphaFourteen)

def SuppliedBetaZeroSevenAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenBetaZeroSevenAt (b-3))

theorem same_supplied_beta_zero_seven
    (t : Nat) (time : 110≤t) (previous : SuppliedEightZeroFourFourteenAt t) :
    SuppliedBetaZeroSevenAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 26≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_beta_zero_seven (b-3) earlierRoom (joined.2.2 growing)

theorem same_supplied_k2_1191_beta_zero_seven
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
    (((((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t) ∧ SuppliedEightZeroFourFiveAt t) ∧ SuppliedEightZeroFourFourteenAt t) ∧ SuppliedBetaZeroSevenAt t := by
  have whole := same_supplied_k2_1191_zero_eight_zero_four_fourteen
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_beta_zero_seven t time whole.2⟩

end Direct196Nongrowth.ActualThreeElevenThirdBound
