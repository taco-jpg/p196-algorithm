import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenAcceptedOpeningPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenFourthCellCarryScalar

/-! Attach the fourth-cell scalar to the SAME original D7 orbit.
The complete accepted opening and all earlier physical records remain.
Both suffix carries are actual independent exits. No new caller guard is
introduced; the positive Q43 suffix exit is supplied by the opening row.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse
open B581Row107U9SevenAcceptedOpeningPhysical
open B581U9SevenFourthCellCarryScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenFourthCellPhysical

abbrev U9SevenFourthCellCutData (Q : Nat → List Nat) : Prop :=
  let sigma := exitCarry ((Q 31).drop 6).reverse 0
  let tau := exitCarry ((Q 33).drop 6).reverse 1
  let rho := exitCarry ((Q 35).drop 6).reverse 1
  let zeta := exitCarry ((Q 37).drop 6).reverse 0
  let d0 := 10-2*sigma+4*tau+2*rho+zeta
  let S := (Q 39).drop 5
  let c := (d0+exitCarry S.reverse 1)/10
  let r := ((Q 41).drop 3).headD 0
  let s := ((Q 41).drop 4).headD 0
  let T := (Q 41).drop 5
  let e := (s+exitCarry T.reverse 1)/10
  let Y := (Q 42).drop 3
  let A := (Q 42).drop 4
  let Z := (Q 43).drop 3
  let b := Y.headD 0
  let u := exitCarry A.reverse 0
  let z := exitCarry Z.tail.reverse 0
  let nu := exitCarry Y.reverse 0
  let g := Z.headD 0
  sigma≤1 ∧ c≤1 ∧ e≤1 ∧ u≤1 ∧ z≤1 ∧ nu≤1 ∧
    bounded Y ∧ bounded A ∧ bounded Z ∧ bounded Z.tail ∧
    Y≠[] ∧ Z≠[] ∧ Y=b::A ∧ Z=g::Z.tail ∧
    Q 42=[1,15,12,b]++A ∧ Q 43=[6,7,9,g]++Z.tail ∧
    r=1+2*sigma+c ∧ b=2*r+e ∧ 4≤b ∧ b≤9 ∧
    nu=(b+u)/10 ∧ g=(b+1)%10+2+nu ∧
    exitCarry Z.reverse 0=1 ∧ (g+z)/10=1 ∧
    paddedScan Y 1 0 (2+nu) 2=Z++[4] ∧
    paddedScan A ((b+1)/10) 0 ((b+u)%10) 2=Z.tail++[4] ∧
    sigma=1 ∧ nu=0 ∧ b≤8 ∧ (b+1)/10=0 ∧
    paddedScan A 0 0 (b+u) 2=Z.tail++[4] ∧
    ((c=0 ∧ e=0 ∧ g=9 ∧ z=1) ∨
     (c=0 ∧ e=1 ∧ g=10) ∨
     (c=1 ∧ e=0 ∧ g=11))

structure U9SevenFourthCellOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenAcceptedOpeningOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      U9SevenFourthCellCutData Q
  fourth_cases : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      exitCarry ((Q 31).drop 6).reverse 0=1 ∧
        exitCarry ((Q 42).drop 3).reverse 0=0 ∧
        (((Q 43).drop 3).headD 0=9 ∨
         ((Q 43).drop 3).headD 0=10 ∨
         ((Q 43).drop 3).headD 0=11)

theorem closing_b581_row107_u9_seven_fourth_cell_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenFourthCellOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_accepted_opening_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hBoth : ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        U9SevenFourthCellCutData Q ∧
          (exitCarry ((Q 31).drop 6).reverse 0=1 ∧
            exitCarry ((Q 42).drop 3).reverse 0=0 ∧
            (((Q 43).drop 3).headD 0=9 ∨
             ((Q 43).drop 3).headD 0=10 ∨
             ((Q 43).drop 3).headD 0=11)) := by
    intro X hThree
    let sigma := exitCarry ((Q 31).drop 6).reverse 0
    let tau := exitCarry ((Q 33).drop 6).reverse 1
    let rho := exitCarry ((Q 35).drop 6).reverse 1
    let zeta := exitCarry ((Q 37).drop 6).reverse 0
    let d0 := 10-2*sigma+4*tau+2*rho+zeta
    let S := (Q 39).drop 5
    let c := (d0+exitCarry S.reverse 1)/10
    let r := ((Q 41).drop 3).headD 0
    let s := ((Q 41).drop 4).headD 0
    let T := (Q 41).drop 5
    let e := (s+exitCarry T.reverse 1)/10
    let Y := (Q 42).drop 3
    let A := (Q 42).drop 4
    let Z := (Q 43).drop 3
    let b := Y.headD 0
    let u := exitCarry A.reverse 0
    let z := exitCarry Z.tail.reverse 0
    let nu := exitCarry Y.reverse 0
    let g := Z.headD 0
    obtain ⟨hSigma,hC,ha,hWord40,hDrop40,hWord41,hDropT,hTake41,
      hH,hT,hLengthT,hU0,hV0,hW0,hEll0,hF0,hP0,h40Reverse,
      hReflectedCell,hForwardCell,hThreeMap,hTailMap,hWholeState,
      hAfterState,hNil,hCZero,hTLower,hTUpper,hEllOne,hWOne,
      hRFormula42,hRLower,hRUpper,hRCases,hr,hs,hU1,hE1,hF1,hL1,
      hK1,hF1Zero,hL1Zero,hBFormula42,hBLower42,hBUpper42,
      hWord42,hDrop42,hTake42,hYWord,hYBound,hWord42Three,hWord42Fixed⟩ :=
      hOld.2.2.earlier.earlier.earlier.late X hThree
    obtain ⟨hHead33,hSix,hWord43,hTake43,hZBound,hLengthZ,hNu,
      h42Reverse,hOriginalScan,hState43,hStateZ,hSecond43,hThird43⟩ :=
      hOld.2.2.earlier.earlier.late X hThree
    have hZReverse : exitCarry Z.reverse 0=1 :=
      (hOld.2.2.late X hThree).2.1
    have hRHead := congrArg (fun W : List Nat => (W.drop 3).headD 0) hWord41
    have hSHead := congrArg (fun W : List Nat => (W.drop 4).headD 0) hWord41
    have hEHead := congrArg
      (fun w : Nat => (w+exitCarry T.reverse 1)/10) hSHead
    have hBHead := congrArg (fun W : List Nat => W.headD 0) hYWord
    have hRFormula : r=1+2*sigma+c := hRHead.trans hRFormula42
    have hE : e≤1 :=
      Eq.mp (congrArg (fun w : Nat => w≤1) hEHead.symm) hE1
    have hBFormula : b=2*r+e := by
      have hJoin := hBHead.trans hBFormula42
      simpa only [hRHead.symm,hEHead.symm] using hJoin
    have hBLower : 4≤b :=
      Eq.mp (congrArg (fun w : Nat => 4≤w) hBHead.symm) hBLower42
    have hBUpper : b≤9 :=
      Eq.mp (congrArg (fun w : Nat => w≤9) hBHead.symm) hBUpper42
    have hAWord := congrArg (fun W : List Nat => W.drop 4) hWord42
    have hYTail : Y.tail=A :=
      (congrArg (fun W : List Nat => W.tail) hYWord).trans hAWord.symm
    have hYNe : Y≠[] := by
      intro hNilY
      have hZero : b=0 := congrArg (fun W : List Nat => W.headD 0) hNilY
      omega
    have hYHeadTail : Y=b::Y.tail := by
      cases hYCase : Y with
      | nil => exact False.elim (hYNe hYCase)
      | cons y ys => simp only [b,hYCase,List.headD_cons,List.tail_cons]
    have hYCons : Y=b::A :=
      hYHeadTail.trans (congrArg (List.cons b) hYTail)
    have hA : bounded A := by
      have hCons : bounded (b::A) :=
        Eq.mp (congrArg (fun W : List Nat => bounded W) hYCons) hYBound
      exact fun x hx => hCons x (List.mem_cons_of_mem b hx)
    have hU : u≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hZNe : Z≠[] := by
      intro hNilZ
      have hBad : (0 : Nat)=1 := by
        simpa only [hNilZ,List.reverse_nil,exitCarry] using hZReverse
      omega
    have hZHeadTail : Z=g::Z.tail := by
      cases hZCase : Z with
      | nil => exact False.elim (hZNe hZCase)
      | cons y ys => simp only [g,hZCase,List.headD_cons,List.tail_cons]
    have hZTailBound : bounded Z.tail := by
      have hCons : bounded (g::Z.tail) :=
        Eq.mp (congrArg (fun W : List Nat => bounded W) hZHeadTail) hZBound
      exact fun x hx => hCons x (List.mem_cons_of_mem g hx)
    have hZ : z≤1 := exit_bound Z.tail.reverse 0 (by decide)
      (fun x hx => hZTailBound x (List.mem_reverse.mp hx))
    have hNuFormula : nu=(b+u)/10 := by
      change exitCarry Y.reverse 0=(b+exitCarry A.reverse 0)/10
      rw [hYCons]
      simp only [List.reverse_cons,exit_append,exitCarry]
    have hTarget : (g+z)/10=1 := by
      have hCarry := Eq.mp (congrArg (fun W : List Nat =>
        exitCarry W.reverse 0=1) hZHeadTail) hZReverse
      simpa only [List.reverse_cons,exit_append,exitCarry] using hCarry
    have hScan : paddedScan Y 1 0 (2+nu) 2=Z++[4] := hOriginalScan
    have hScanCons :
        ((b+1)%10+(2+nu))::paddedScan A ((b+1)/10) 0
          ((b+u)%10) 2=Z++[4] := by
      have hScanSource := Eq.mp (congrArg (fun W : List Nat =>
        paddedScan W 1 0 (2+nu) 2=Z++[4]) hYCons) hScan
      simpa only [padded_scan_cons] using hScanSource
    have hTargetCons : Z++[4]=g::(Z.tail++[4]) :=
      congrArg (fun W : List Nat => W++[4]) hZHeadTail
    have hCells := hScanCons.trans hTargetCons
    have hGFormula : g=(b+1)%10+2+nu := by
      have hHead := congrArg (fun W : List Nat => W.headD 0) hCells
      change (b+1)%10+(2+nu)=g at hHead
      omega
    have hRestMap :
        paddedScan A ((b+1)/10) 0 ((b+u)%10) 2=Z.tail++[4] :=
      congrArg (fun W : List Nat => W.tail) hCells
    have hCases := fourth_cell_positive_reverse_cases
      sigma c e u z r b nu g hSigma hC hE hU hZ
        hRFormula hBFormula hNuFormula hGFormula hTarget
    have hSigmaOne : sigma=1 := hCases.1
    have hNuZero : nu=0 := hCases.2.1
    have hBUpperEight : b≤8 := by
      rcases hCases.2.2 with hNine | hTen | hEleven
      all_goals omega
    have hOuterZero : (b+1)/10=0 := by omega
    have hPadNoCarry : (b+u)%10=b+u := by omega
    have hRestMapZero : paddedScan A 0 0 (b+u) 2=Z.tail++[4] := by
      simpa only [hOuterZero,hPadNoCarry] using hRestMap
    have hWord42Four : Q 42=[1,15,12,b]++A :=
      hWord42Fixed.trans (congrArg (fun W : List Nat => [1,15,12]++W) hYCons)
    have hWord43Four : Q 43=[6,7,9,g]++Z.tail :=
      hWord43.trans (congrArg (fun W : List Nat => [6,7,9]++W) hZHeadTail)
    have hHeads : g=9 ∨ g=10 ∨ g=11 := by
      rcases hCases.2.2 with hNine | hTen | hEleven
      · exact Or.inl hNine.2.2.1
      · exact Or.inr (Or.inl hTen.2.2)
      · exact Or.inr (Or.inr hEleven.2.2)
    exact ⟨⟨hSigma,hC,hE,hU,hZ,hNu,hYBound,hA,hZBound,hZTailBound,
      hYNe,hZNe,hYCons,hZHeadTail,hWord42Four,hWord43Four,hRFormula,
      hBFormula,hBLower,hBUpper,hNuFormula,hGFormula,hZReverse,hTarget,
      hScan,hRestMap,hCases.1,hCases.2.1,hBUpperEight,hOuterZero,hRestMapZero,
      hCases.2.2⟩,hCases.1,hCases.2.1,hHeads⟩
  exact ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      late := fun X hThree => (hBoth X hThree).1
      fourth_cases := fun X hThree => (hBoth X hThree).2 }⟩

#print axioms closing_b581_row107_u9_seven_fourth_cell_physical
end B581Row107U9SevenFourthCellPhysical
end UniformCapLeftTailDynamics
