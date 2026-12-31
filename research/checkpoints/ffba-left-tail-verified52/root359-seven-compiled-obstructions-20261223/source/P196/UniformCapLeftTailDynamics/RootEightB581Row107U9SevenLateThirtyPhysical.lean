import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseTwentyEightCarryPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseThirtyCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineTenPenultimate

/-! SAME original D7 phase30 continuation with the complete q/s/v
parent and accepted phase29 terminal interfaces. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenPhaseTwentyEightCarryPhysical
open B581U9SevenPhaseTwentyEightCut B581U9SevenPhaseThirtyCut
open OpeningThirdInternal PhaseThirtyInterior
namespace B581Row107U9SevenLateThirtyPhysical

abbrev AcceptedPhase29TerminalData (Q : Nat → List Nat) : Prop :=
  PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
    PhaseThirtyOneThirtyEightTrace Q ∧
    PhaseThirtyOneHeadState ((Q 31).headD 0)
      (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) ∧
    PhaseTwentyNineTenInteriorTrace Q ∧
    PhaseThirtyThreeTerminalPair ((Q 33).getLastD 0)
      (exitCarry (Q 33).dropLast 0) ∧
    PhaseTwentyNineTenPenultimateState Q

structure U9SevenLateThirtyOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPhaseTwentyEightCarryOriginalData Q B
  physical_trace : PhaseThirtyOneThirtyEightTrace Q
  image30_bounded : bounded (aligned (Q 29) 0 1)
  phase30_map : paddedScan (aligned (Q 29) 0 1) 1 0
    (5+exitCarry (aligned (Q 29) 0 1).reverse 0) 2=6::Q 31
  accepted_terminal :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      AcceptedPhase29TerminalData Q
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      let R := (Q 29).drop 7
      let s := exitCarry ((Q 27).drop 9).reverse 1
      ∃ S,
        Q 29=u9SevenPhaseTwentyNineSevenPrefix++R ∧
        R=4::(8+s)::(Q 29).drop 9 ∧
        bounded R ∧ exitCarry R.reverse 1=0 ∧
        bounded (aligned R 0 1) ∧
        Q 31=u9SevenPhaseThirtyOneSixPrefix++S ∧
        (Q 31).drop 6=S ∧ (Q 31).take 6=u9SevenPhaseThirtyOneSixPrefix ∧
        bounded S ∧ S.length=R.length+1 ∧
        Terminal16State (S++[10]) 3 ∧
        AlignedPaddedState R S 0 1 0 3 2 0 ∧
        paddedScan (aligned R 0 1) 1 0
          (2+exitCarry (aligned R 0 1).reverse 0) 2=S ∧
        (Q 31).headD 0=4 ∧ exitCarry (Q 31).tail.reverse 0=0 ∧
        (Q 33).headD 0=12

theorem closing_b581_row107_u9_seven_late_thirty_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenLateThirtyOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_phase28_carry_relation
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hTrace := hOld.2.2.earlier.earlier.physical_trace
  have hTraceCopy := hTrace
  rcases hTraceCopy with
    ⟨h27,h27Row,h27Forward,h27Reverse,h28Row,h28,h28Map,h29,
      h30Row,h29Forward,h29Reverse,h30,h30Map,hLater⟩
  have hPhysical := returning_phase31_thirty_eight_trace Q h
  have hImage : bounded (aligned (Q 29) 0 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) h30Row) h30
  have hMap : paddedScan (aligned (Q 29) 0 1) 1 0
      (5+exitCarry (aligned (Q 29) 0 1).reverse 0) 2=6::Q 31 := by
    simpa only [PhaseTwentyEightPrefix.phase30Prefix,h30Row,paddedScan]
      using h30Map
  have hAccepted :
      ∀ X : List Nat,
        Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        AcceptedPhase29TerminalData Q := by
    intro X hThree
    obtain ⟨T,hBridge,hQ27,hQ29,hRest⟩ :=
      hOld.2.2.earlier.earlier.late X hThree
    have hHead29 : (Q 29).headD 0=10 := by
      have hh := congrArg (fun A : List Nat => A.headD 0) hQ29
      simpa only [u9SevenPhaseTwentyNinePrefix,List.cons_append,
        List.headD_cons] using hh
    exact returning_phase29_ten_interior_penultimate Q h hHead29
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      physical_trace := hPhysical
      image30_bounded := hImage
      phase30_map := hMap
      accepted_terminal := hAccepted
      late := ?_ }⟩
  intro X hThree
  let R := (Q 29).drop 7
  let s := exitCarry ((Q 27).drop 9).reverse 1
  obtain ⟨T,hBridge,hQ27,hQ29,hDrop29,hTake29,hW,hImage28,hT,
      hLength28,hs,hTState,hFrame28,hExact28⟩ :=
    hOld.2.2.earlier.earlier.late X hThree
  have hTake7 : (Q 29).take 7=u9SevenPhaseTwentyNineSevenPrefix := by
    have hh := congrArg (fun A : List Nat => A.take 7) hQ29
    simpa only [u9SevenPhaseTwentyNinePrefix,u9SevenPhaseTwentyNineSevenPrefix,
      List.cons_append,List.nil_append,List.take_succ_cons,List.take_zero] using hh
  have hWord29 : Q 29=u9SevenPhaseTwentyNineSevenPrefix++R :=
    (List.take_append_drop 7 (Q 29)).symm.trans
      (congrArg (fun A : List Nat => A++R) hTake7)
  have hRWordT : R=4::(8+s)::T := by
    have hh := congrArg (fun A : List Nat => A.drop 7) hQ29
    simpa only [u9SevenPhaseTwentyNinePrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hh
  have hRWord : R=4::(8+s)::(Q 29).drop 9 :=
    hRWordT.trans (congrArg (fun A : List Nat => 4::(8+s)::A) hDrop29.symm)
  have hFullBound : bounded (u9SevenPhaseTwentyNineSevenPrefix++R) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hWord29) h29
  have hR : bounded R := fun a ha =>
    hFullBound a (List.mem_append.mpr (Or.inr ha))
  have hTail : bounded ((8+s)::T) := fun a ha => hR a
    (by rw [hRWordT]; exact List.mem_cons_of_mem 4 ha)
  have hTailBit : exitCarry ((8+s)::T).reverse 1≤1 :=
    exit_bound ((8+s)::T).reverse 1 (by decide)
      (fun a ha => hTail a (List.mem_reverse.mp ha))
  have hReverseEq : exitCarry R.reverse 1=
      (4+exitCarry ((8+s)::T).reverse 1)/10 := by
    rw [hRWordT]
    simp only [List.reverse_cons,exit_append,exitCarry]
  have hReverse : exitCarry R.reverse 1=0 := by
    rw [hReverseEq]
    omega
  have hImageWord : bounded
      (aligned (u9SevenPhaseTwentyNineSevenPrefix++R) 0 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded (aligned A 0 1)) hWord29) hImage
  have hMapWord : paddedScan
      (aligned (u9SevenPhaseTwentyNineSevenPrefix++R) 0 1) 1 0
      (5+exitCarry
        (aligned (u9SevenPhaseTwentyNineSevenPrefix++R) 0 1).reverse 0)
      2=6::Q 31 :=
    Eq.mp (congrArg (fun A : List Nat => paddedScan (aligned A 0 1) 1 0
      (5+exitCarry (aligned A 0 1).reverse 0) 2=6::Q 31) hWord29) hMap
  obtain ⟨S,hWord31,hDrop31,hTake31,hS,hLength,hState,hFrame,hExact⟩ :=
    phase30_u9_seven_six_cell_complete_cut R (Q 31)
      hR hPhysical.1 hReverse hImageWord hMapWord
  have hHead31 : (Q 31).headD 0=4 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hWord31
    simpa only [u9SevenPhaseThirtyOneSixPrefix,List.cons_append,List.headD_cons]
      using hh
  have hFollowing : bounded (9::9::4::6::S) := by
    intro a ha
    apply hPhysical.1 a
    rw [hWord31]
    change a∈(4::5::9::9::4::6::S)
    exact List.mem_cons_of_mem 4 (List.mem_cons_of_mem 5 ha)
  have hFollowingBit : exitCarry (9::9::4::6::S).reverse 0≤1 :=
    exit_bound (9::9::4::6::S).reverse 0 (by decide)
      (fun a ha => hFollowing a (List.mem_reverse.mp ha))
  have hTail31 : (Q 31).tail=5::9::9::4::6::S := by
    have hh := congrArg (fun A : List Nat => A.tail) hWord31
    simpa only [u9SevenPhaseThirtyOneSixPrefix,List.cons_append,List.nil_append,
      List.tail_cons] using hh
  have hTailZero : exitCarry (Q 31).tail.reverse 0=0 := by
    calc
      exitCarry (Q 31).tail.reverse 0=
          (5+exitCarry (9::9::4::6::S).reverse 0)/10 := by
        rw [hTail31]
        simp only [List.reverse_cons,exit_append,exitCarry]
      _=0 := by omega
  have hHeads := (hAccepted X hThree).2.2.1
  have hHead33 : (Q 33).headD 0=12 := by
    simpa [PhaseThirtyOneHeadState,hHead31,hTailZero] using hHeads
  exact ⟨S,hWord29,hRWord,hR,hReverse,hFrame.image_bounded,
    hWord31,hDrop31,hTake31,hS,hLength,hState,hFrame,hExact,
    hHead31,hTailZero,hHead33⟩

#print axioms closing_b581_row107_u9_seven_late_thirty_physical
end B581Row107U9SevenLateThirtyPhysical
end UniformCapLeftTailDynamics
