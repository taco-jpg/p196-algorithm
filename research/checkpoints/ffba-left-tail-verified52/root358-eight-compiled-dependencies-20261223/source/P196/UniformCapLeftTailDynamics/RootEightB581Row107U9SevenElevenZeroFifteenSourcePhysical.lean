import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenElevenZeroFifthFivePhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Extend the accepted high-five / four-ten source implication to the
SAME original C carrier, including its fourth-sixteen alternative.
The complete earlier record and both target alternatives remain. The
phase40 premise is the retained original three-cell scan, not a new
preimage classification or an assumed middle-target guard.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenLaterSources
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeSevenPhaseFortySources PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources
open B581Row107U9SevenFourthCellPhysical
open B581Row107U9SevenPhaseFortyTwoPhysical
open B581Row107U9SevenElevenZeroFifthFivePhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace B581Row107U9SevenElevenZeroFifteenSourcePhysical

abbrev U9SevenElevenZeroFifteenSourceData (Q : Nat → List Nat) : Prop :=
  let D := (Q 40).drop 3
  let X := (Q 41).drop 3
  let N := (Q 42).drop 2
  let K := (Q 43).drop 4
  let A := (Q 44).drop 4
  let P := (Q 45).drop 5
  let R := (Q 43).drop 5
  let E := (Q 44).drop 5
  bounded D ∧ bounded X ∧ bounded N ∧ bounded K ∧ bounded A ∧
    bounded P ∧ bounded R ∧ bounded E ∧
    Q 40=2::14::1::D ∧ Q 41=10::7::6::X ∧ Q 42=1::15::N ∧
    Q 43=6::7::9::11::15::R ∧ Q 44=12::15::9::3::11::E ∧
    Q 45=8::9::5::13::5::P ∧
    K=15::R ∧ A=11::E ∧
    N=aligned (6::X) 0 1 ∧ A=aligned K 1 0 ∧ E=aligned R 1 0 ∧
    R≠[] ∧ P≠[] ∧ X.headD 0=4 ∧
    exitCarry D.reverse 1=1 ∧ exitCarry K.reverse 0=1 ∧
    exitCarry K 1=0 ∧ exitCarry R.reverse 0=0 ∧ exitCarry R 1=0 ∧
    exitCarry P 0=1 ∧
    phase40FourteenTail 1 D=X++[10] ∧
    phase42AfterFifteen N=(9::11::15::R)++[4] ∧
    thirteenPhase44Tail (11::E)=(5::P)++[16] ∧
    (Q 43).tail.tail.tail.tail.headD 0=15 ∧
    (Q 44).tail.tail.tail.tail.headD 0=11

structure U9SevenElevenZeroFifteenSourceOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenElevenZeroFifthFiveOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (Q 49).tail.tail.headD 0=11 →
      exitCarry ((Q 47).drop 3).reverse 1=0 →
      U9SevenElevenZeroFifteenSourceData Q

theorem closing_b581_row107_u9_seven_eleven_zero_fifteen_source_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenElevenZeroFifteenSourceOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_eleven_zero_fifth_five_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,{ earlier := hOld.2.2,late := ?_ }⟩
  intro X0 hThree hEleven hZero
  have hKeep := hOld.2.2.late X0 hThree hEleven hZero
  obtain ⟨hThirtyNineTen,hFortyOneFour,hStateTen,hStateThree,
    hLowerFive,hFiveNe,hPhysicalFive,hCanonicalFive,hTargets,hMiddle⟩ := hKeep
  obtain ⟨hG,hKReverse,hPReverse,hRows,hPhase48,hJoin,hSameJ,
    hThirteen,hPartition⟩ := hOld.2.2.earlier.late X0 hThree hEleven hZero
  have hFourth := hOld.2.2.earlier.earlier.earlier.fourth
  have hCells := hFourth.late X0 hThree
  dsimp only [U9SevenFourthCellCutData] at hCells
  have h43Cell := hCells.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h43Eleven :
      Q 43=[6,7,9,11]++((Q 43).drop 3).tail := by
    simpa only [hG] using h43Cell
  have hKCut := congrArg (fun V : List Nat => V.drop 4) h43Eleven
  simp only [List.cons_append,List.nil_append,List.drop] at hKCut
  have h43Fixed : Q 43=6::7::9::11::((Q 43).drop 4) := by
    simpa only [hKCut,List.cons_append,List.nil_append] using h43Eleven
  have hProducer := hOld.2.2.accepted X0 hThree
  have hEarlier : SevenSevenEarlierTrace Q :=
    hProducer.1.1.2.1.1.1.1.2
  have hLower : SevenPhase42LowerTrace Q :=
    hProducer.1.1.2.1.1.1.1.1.1.2.1
  have hForty : SevenPhase40Trace Q :=
    hProducer.1.1.2.1.1.2.1
  have hOpening : SevenEightOpeningFacts Q :=
    (hOld.2.2.earlier.earlier.earlier.earlier.late X0 hThree).2.2.2.2.2
  obtain ⟨L,M,W,N46,Z47,Y48,H49,h43,h44,h45,h46,h47,h48,h49,
    hLb,hMb,hWb,hN46b,hZ47b,hY48b,hH49b,hLNe,hMNe,hWNe,hN46Ne,
    hZLengthTwo,hYLengthTwo,hHLengthTwo,hLf,hLr,hWf,hWr,
    hZf,hZr,hHf,hHr,hMAligned,hNAligned,hYAligned,hMap44,hMap46,
    hMap48,hMLength,hWLength,hNLength,hZLength,hYLength,hHLength,
    hLHeadLower,hLHeadUpper,hHHeadLower⟩ := hEarlier
  have hLWord : L=9::11::((Q 43).drop 4) :=
    (List.cons.inj (List.cons.inj (h43.symm.trans h43Fixed)).2).2
  have hKBound : bounded ((Q 43).drop 4) := by
    intro x hx
    exact hLb x (by
      simpa only [hLWord] using
        (List.mem_cons_of_mem 9 (List.mem_cons_of_mem 11 hx)))
  have hKForward : exitCarry ((Q 43).drop 4) 1=0 := by
    simpa only [hLWord,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hLf
  have hMExpanded : M=9::3::aligned ((Q 43).drop 4) 1 0 := by
    simpa only [hLWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
      hKReverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hMAligned
  have h44Expanded : Q 44=12::15::9::3::aligned ((Q 43).drop 4) 1 0 :=
    h44.trans (congrArg (fun V : List Nat => 12::15::V) hMExpanded)
  have hAAligned : (Q 44).drop 4=aligned ((Q 43).drop 4) 1 0 := by
    have hh := congrArg (fun V : List Nat => V.drop 4) h44Expanded
    simpa only [List.drop] using hh
  have hMFixed : M=9::3::((Q 44).drop 4) :=
    hMExpanded.trans
      (congrArg (fun V : List Nat => 9::3::V) hAAligned.symm)
  have hABound : bounded ((Q 44).drop 4) := by
    intro x hx
    exact hMb x (by
      simpa only [hMFixed] using
        (List.mem_cons_of_mem 9 (List.mem_cons_of_mem 3 hx)))
  have hMHead : M.headD 0=9 := by
    simpa only [h44,List.tail_cons] using hOpening.2.2.1
  have hMReverse : exitCarry M.reverse 0=0 := by
    simpa only [h44,List.tail_cons] using hOpening.2.2.2.1
  have hWFixed : W=5::13::5::((Q 45).drop 5) := by
    cases W with
    | nil =>
      have hBad : (0:Nat)=5 := by
        simpa only [h45,List.tail_cons,List.headD_nil] using hOpening.1
      omega
    | cons a W1 =>
      have ha : a=5 := by
        simpa only [h45,List.tail_cons,List.headD_cons] using hOpening.1
      cases W1 with
      | nil =>
        have hBad : (0:Nat)=13 := by
          simpa only [h45,List.tail_cons,List.headD_nil] using hThirteen
        omega
      | cons b W2 =>
        have hb : b=13 := by
          simpa only [h45,List.tail_cons,List.headD_cons] using hThirteen
        cases W2 with
        | nil =>
          have hBad : (0:Nat)=5 := by
            simpa only [h45,List.tail_cons,List.headD_nil] using hPhysicalFive
          omega
        | cons c P0 =>
          have hc : c=5 := by
            simpa only [h45,List.tail_cons,List.headD_cons] using hPhysicalFive
          simp only [h45,List.drop,ha,hb,hc]
  have h45Fixed : Q 45=8::9::5::13::5::((Q 45).drop 5) :=
    h45.trans (congrArg (fun V : List Nat => 8::9::V) hWFixed)
  have hPBound : bounded ((Q 45).drop 5) := by
    intro x hx
    exact hWb x (by
      simpa only [hWFixed] using
        (List.mem_cons_of_mem 5
          (List.mem_cons_of_mem 13 (List.mem_cons_of_mem 5 hx))))
  have hPForward : exitCarry ((Q 45).drop 5) 0=1 := by
    simpa only [hWFixed,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hWf
  have hPNe : (Q 45).drop 5≠[] := by
    intro hNil
    have hBad : (0:Nat)=1 := by
      simpa only [hNil,exitCarry] using hPForward
    omega
  have h44Target : sevenFollowingResidual M 1=
      (5::13::5::((Q 45).drop 5))++[16] := by
    simpa only [hWFixed] using hMap44
  obtain ⟨A0,hMFactor,hA0Bound,h44Factor,hFiveLower⟩ :=
    phase44_five_thirteen_sources M ((Q 45).drop 5) 5
      hMb hMHead hMReverse h44Target
  have hA0Same : A0=(Q 44).drop 4 :=
    (List.cons.inj (List.cons.inj (hMFactor.symm.trans hMFixed)).2).2
  have h44Selected : thirteenPhase44Tail ((Q 44).drop 4)=
      (5::((Q 45).drop 5))++[16] := by
    simpa only [hA0Same] using h44Factor
  have hFortyTwo := hFourth.earlier.earlier.earlier.earlier.late X0 hThree
  dsimp only [U9SevenPhaseFortyTwoCutData] at hFortyTwo
  obtain ⟨hSigma,hC,hA,h40Word,h40Drop,h41Word,h41Drop,h41Take,
    hImageBound,hTargetBound,hLength,hU0,hV0,hW0,hEll0,hF0,hP0,
    h40Reverse,hPadEquation,hDigitEquation,h40ThreeMap,h40FiveMap,
    h41State,h41TailState,hEmpty,hSigmaZero,hTLower,hTUpper,hEllOne,
    hWOne,hRCell,hRLower,hRUpper,hRCases,hRBound,hSBound,hU1,hE1,hF1,
    hL1,hK1,hFOneZero,hLOneZero,hR2Cell,hR2Lower,hR2Upper,
    h42Word,h42Drop,h42Take,hYWord,hYBound,h42Three,h42ThreeZero⟩ := hFortyTwo
  have hDCut := congrArg (fun V : List Nat => V.drop 3) h40Word
  have hXCut := congrArg (fun V : List Nat => V.drop 3) h41Word
  simp only [List.cons_append,List.nil_append,List.drop] at hDCut hXCut
  have h40Fixed : Q 40=2::14::1::((Q 40).drop 3) := by
    simpa only [hDCut,List.cons_append,List.nil_append] using h40Word
  have h41Fixed : Q 41=10::7::6::((Q 41).drop 3) := by
    simpa only [hXCut,List.cons_append,List.nil_append] using h41Word
  have hDReverse : exitCarry ((Q 40).drop 3).reverse 1=1 := by
    simpa only [hDCut,List.reverse_cons,exit_append,exitCarry] using hWOne
  have h40Padded : paddedScan ((Q 40).drop 3) 0 1 2 4=
      ((Q 41).drop 3)++[10] := by
    simpa only [hDCut,hXCut,hWOne,Nat.reduceAdd] using h40ThreeMap
  have h40Selected : phase40FourteenTail 1 ((Q 40).drop 3)=
      ((Q 41).drop 3)++[10] := by
    simpa only [phase40FourteenTail,paddedScan,hDReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h40Padded
  obtain ⟨A40,B40,C40,hQ39,hA40Actual,hA40Bound,hA40Ne,hA40Reverse,
    hQ40,hB40Word,hB40Bound,hB40Ne,hQ41,hC40Actual,hC40Bound,
    hC40Ne,hC40Forward,hC40Reverse,hFull40,hAfter40,h40Length,
    h40Lower,h40Upper⟩ := hForty
  have hB40Shape : B40=1::((Q 40).drop 3) :=
    (List.cons.inj (List.cons.inj (hQ40.symm.trans h40Fixed)).2).2
  have hC40Shape : C40=6::((Q 41).drop 3) :=
    (List.cons.inj (List.cons.inj (hQ41.symm.trans h41Fixed)).2).2
  have hDBound : bounded ((Q 40).drop 3) := by
    intro x hx
    exact hB40Bound x (by
      simpa only [hB40Shape] using (List.mem_cons_of_mem 1 hx))
  have hXBound : bounded ((Q 41).drop 3) := by
    intro x hx
    exact hC40Bound x (by
      simpa only [hC40Shape] using (List.mem_cons_of_mem 6 hx))
  have hXHead : ((Q 41).drop 3).headD 0=4 := by
    have hh := congrArg (fun V : List Nat => V.tail.tail.tail.headD 0) h41Fixed
    have hSame : (Q 41).tail.tail.tail.headD 0=((Q 41).drop 3).headD 0 := by
      simpa only [List.tail_cons] using hh
    exact hSame.symm.trans hFortyOneFour
  obtain ⟨C42,N42,L43,hQ41Lower,hC42Actual,hC42Ne,hC42Forward,hC42Reverse,
    hN42Word,hN42Bound,hN42Ne,hQ42Lower,hQ43Lower,hL43Bound,hL43Ne,
    hFull42,hAfter42,hNC,hLN,h42Lower,h43Lower⟩ := hLower
  have hC42Shape : C42=6::((Q 41).drop 3) :=
    (List.cons.inj (List.cons.inj (hQ41Lower.symm.trans h41Fixed)).2).2
  have hN42Canonical : (Q 42).drop 2=N42 := by
    have hh := congrArg (fun V : List Nat => V.drop 2) hQ42Lower
    simpa only [List.drop] using hh
  have hNBound : bounded ((Q 42).drop 2) := by
    simpa only [hN42Canonical] using hN42Bound
  have hNAligned : (Q 42).drop 2=aligned (6::((Q 41).drop 3)) 0 1 := by
    simpa only [hN42Canonical,hC42Shape] using hN42Word
  have h42Fixed : Q 42=1::15::((Q 42).drop 2) :=
    hQ42Lower.trans
      (congrArg (fun V : List Nat => 1::15::V) hN42Canonical.symm)
  have hL43Shape : L43=9::11::((Q 43).drop 4) :=
    (List.cons.inj (List.cons.inj (hQ43Lower.symm.trans h43Fixed)).2).2
  have h42Selected : phase42AfterFifteen ((Q 42).drop 2)=
      (9::11::((Q 43).drop 4))++[4] := by
    simpa only [hN42Canonical,hL43Shape] using hAfter42
  obtain ⟨k,a,R,E,hKShape,hAShape,hRBound2,hEBound,hRNe,hEAligned,hRForward,
    hHighRows,h44High⟩ :=
    phase44_five_high_aligned_sources ((Q 43).drop 4) ((Q 44).drop 4)
      ((Q 45).drop 5) hKBound hABound hKReverse hKForward hAAligned h44Selected
  rcases hHighRows with hTen | hFifteen
  · have hKTen : (Q 43).drop 4=10::R := by
      simpa only [hTen.1] using hKShape
    have h42Ten : phase42AfterFifteen ((Q 42).drop 2)=
        (9::11::10::R)++[4] := by
      simpa only [hKTen] using h42Selected
    exact False.elim (phase40_phase42_four_ten_impossible
      ((Q 40).drop 3) ((Q 41).drop 3) ((Q 42).drop 2) R
      hDBound hXBound hNBound hRBound2 h40Selected hNAligned h42Ten
      hXHead hTen.2.1)
  · have hKFifteen : (Q 43).drop 4=15::R := by
      simpa only [hFifteen.1] using hKShape
    have hAEleven : (Q 44).drop 4=11::E := by
      simpa only [hFifteen.2.2] using hAShape
    have h43Five : Q 43=6::7::9::11::15::R :=
      h43Fixed.trans
        (congrArg (fun V : List Nat => 6::7::9::11::V) hKFifteen)
    have h44Four : Q 44=12::15::9::3::((Q 44).drop 4) :=
      h44.trans (congrArg (fun V : List Nat => 12::15::V) hMFixed)
    have h44Five : Q 44=12::15::9::3::11::E :=
      h44Four.trans
        (congrArg (fun V : List Nat => 12::15::9::3::V) hAEleven)
    have hRCanonical : (Q 43).drop 5=R := by
      have hh := congrArg (fun V : List Nat => V.drop 5) h43Five
      simpa only [List.drop] using hh
    have hECanonical : (Q 44).drop 5=E := by
      have hh := congrArg (fun V : List Nat => V.drop 5) h44Five
      simpa only [List.drop] using hh
    have h42Fifteen : phase42AfterFifteen ((Q 42).drop 2)=
        (9::11::15::R)++[4] := by
      simpa only [hKFifteen] using h42Selected
    have h44Eleven : thirteenPhase44Tail (11::E)=
        (5::((Q 45).drop 5))++[16] := by
      simpa only [hFifteen.2.2] using h44High
    have h43Head : (Q 43).tail.tail.tail.tail.headD 0=15 := by
      simpa only [h43Five,List.tail_cons,List.headD_cons]
    have h44Head : (Q 44).tail.tail.tail.tail.headD 0=11 := by
      simpa only [h44Five,List.tail_cons,List.headD_cons]
    dsimp only [U9SevenElevenZeroFifteenSourceData]
    rw [hRCanonical,hECanonical]
    exact ⟨hDBound,hXBound,hNBound,hKBound,hABound,hPBound,hRBound2,hEBound,
      h40Fixed,h41Fixed,h42Fixed,h43Five,h44Five,h45Fixed,hKFifteen,hAEleven,
      hNAligned,hAAligned,hEAligned,hRNe,hPNe,hXHead,hDReverse,hKReverse,
      hKForward,hFifteen.2.1,hRForward,hPForward,h40Selected,h42Fifteen,
      h44Eleven,h43Head,h44Head⟩

end B581Row107U9SevenElevenZeroFifteenSourcePhysical
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenElevenZeroFifteenSourcePhysical.closing_b581_row107_u9_seven_eleven_zero_fifteen_source_physical
