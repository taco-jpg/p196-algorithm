import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenElevenZeroSourcePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenElevenZeroSourcePartition

/-! Attach the accepted middle-or-sixteen partition to the SAME original
C arm. Q45 fourth13 is derived from the retained actual carry cases and
the accepted whole-word phase46 rows. All original guards and producers
remain. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open ClosingOpeningSameWordPredecessor
open PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources
open B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen
open B581Row107ZeroPhaseSixSameWord
open PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open B581U9SevenFourthTenElevenLateContraction
open B581U9SevenElevenZeroSourcePhase48Coupling
open B581Row107U9SevenElevenZeroSourcePhysical
open B581U9SevenElevenZeroSourcePartition

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace B581Row107U9SevenElevenZeroSourcePartitionPhysical

abbrev U9SevenAcceptedElevenThirteenProducer (Q : Nat → List Nat) : Prop :=
  U9SevenAcceptedElevenOneProducer Q ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)

structure U9SevenElevenZeroSourcePartitionOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenElevenZeroSourceOriginalData Q B
  accepted : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      U9SevenAcceptedElevenThirteenProducer Q
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (Q 49).tail.tail.headD 0=11 →
      exitCarry ((Q 47).drop 3).reverse 1=0 →
      ((Q 43).drop 3).headD 0=11 ∧
        exitCarry ((Q 43).drop 4).reverse 0=1 ∧
        exitCarry ((Q 45).drop 4).reverse 1=0 ∧
        ElevenPhase46ActualRows Q ∧ ElevenZeroSourcePhase48Data Q ∧
        ElevenOneThirteenJoinedTrace Q ∧ SevenSevenSameJTrace Q ∧
        (Q 45).tail.tail.tail.headD 0=13 ∧
        ElevenZeroSourceMiddleOrSixteen Q

theorem closing_b581_row107_u9_seven_eleven_zero_source_partition_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenElevenZeroSourcePartitionOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_eleven_zero_source_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hAccepted : ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        U9SevenAcceptedElevenThirteenProducer Q := by
    intro X hThree
    have hHeads := hOld.2.2.earlier.earlier.earlier.earlier.source_heads X hThree
    have hEightHead : (Q 49).tail.headD 0=8 :=
      (hOld.2.2.earlier.earlier.late X hThree).1
    exact returning_phase43_seven_eight_eleven_one_thirteen
      Q h hHeads.1 (Or.inr hHeads.2.1) hHeads.2.2 hEightHead
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      accepted := hAccepted
      late := ?_ }⟩
  intro X hThree hEleven hZero
  have hCase :
      ((Q 43).drop 3).headD 0=11 ∧
        exitCarry ((Q 43).drop 4).reverse 0=1 ∧
        exitCarry ((Q 45).drop 4).reverse 1=0 := by
    have hCases := (hOld.2.2.earlier.late X hThree).2.2.2
    dsimp only [SevenEightFourthTenElevenCarryCases] at hCases
    rcases hCases with ⟨hg,hTen⟩ | ⟨hg,ha,hElevenCases⟩
    · rcases hTen with ⟨ha,hb,hr,hz⟩ | ⟨ha,hb,hr,ht,hz⟩
      · exact False.elim ((by decide : (0:Nat)≠1) (hZero.symm.trans hr))
      · exact False.elim ((by decide : (11:Nat)≠12) (hEleven.symm.trans hz))
    · rcases hElevenCases with ⟨hb,hr,hz⟩ | ⟨hb,hr,hz⟩ | ⟨hb,hr,ht,hz⟩
      · exact ⟨hg,ha,hb⟩
      · exact False.elim ((by decide : (11:Nat)≠12) (hEleven.symm.trans hz))
      · exact False.elim ((by decide : (11:Nat)≠12) (hEleven.symm.trans hz))
  have hCut : ElevenZeroSourcePhase48Data Q :=
    (hOld.2.2.late X hThree hEleven hZero).2.2.2.2
  have hSourceShape : Q 47=16::11::8::((Q 47).drop 3) := hCut.1
  have hTargetShape : Q 49=7::8::11::((Q 49).drop 3) := hCut.2.2.1
  have hSourceTail : (Q 47).tail.tail.tail=(Q 47).drop 3 := by
    have hh := congrArg (fun W : List Nat => W.tail.tail.tail) hSourceShape
    simpa only [List.tail_cons] using hh
  have hTargetTail : (Q 49).tail.tail.tail=(Q 49).drop 3 := by
    have hh := congrArg (fun W : List Nat => W.tail.tail.tail) hTargetShape
    simpa only [List.tail_cons] using hh
  have hOne := hOld.2.2.one_following X hThree hEleven
  have hOneActual : exitCarry (Q 49).tail.tail.tail.reverse 0=1 :=
    (congrArg (fun W : List Nat => exitCarry W.reverse 0) hTargetTail).trans hOne.1
  have hZeroActual : exitCarry (Q 47).tail.tail.tail.reverse 1=0 :=
    (congrArg (fun W : List Nat => exitCarry W.reverse 1) hSourceTail).trans hZero
  have hProducer := hAccepted X hThree
  have hJoin : ElevenOneThirteenJoinedTrace Q :=
    hProducer.2 hEleven hOneActual
  have hPriorRemaining := hOld.2.2.earlier.remaining X hThree
  have hSameJ : SevenSevenSameJTrace Q :=
    hPriorRemaining.1.1.1.1.1.1.1.1.2
  have hFour := eleven_one_phase46_actual_rows Q hJoin.2.1
  have hEven := hJoin.2.1.2.1
  obtain ⟨w,q,n47,r,y,e,u,P,A,K,D,R,h45,h46,h47,h48,h49,
    hP,hA,hK,hD,hR,hPne,hRest⟩ := hEven
  obtain ⟨o,V,hPshape⟩ := List.exists_cons_of_ne_nil hPne
  have hQ45 : Q 45=8::9::w::o::V := by
    simpa only [hPshape] using h45
  have hVZero : exitCarry V.reverse 1=0 := by
    simpa only [hQ45,List.drop] using hCase.2.2
  have hEarlierZero : exitCarry (Q 45).tail.tail.tail.tail.reverse 1=0 := by
    simpa only [hQ45,List.tail_cons] using hVZero
  have hThirteen : (Q 45).tail.tail.tail.headD 0=13 := by
    have hRows : ElevenPhase46ActualRows Q := hFour.2
    rcases hRows with h10 | h13 | h15 | h17
    · exact False.elim ((by decide : (0:Nat)≠1)
        (hEarlierZero.symm.trans h10.2.1))
    · exact h13.1
    · exact False.elim ((by decide : (0:Nat)≠1)
        (hZeroActual.symm.trans h15.2.2.2.2.1))
    · exact False.elim ((by decide : (0:Nat)≠1)
        (hEarlierZero.symm.trans h17.2.1))
  have hPartition := eleven_zero_source_middle_or_sixteen Q hJoin hSameJ hThirteen
  exact ⟨hCase.1,hCase.2.1,hCase.2.2,hFour.2,hCut,hPartition⟩

end B581Row107U9SevenElevenZeroSourcePartitionPhysical
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenElevenZeroSourcePartitionPhysical.closing_b581_row107_u9_seven_eleven_zero_source_partition_physical
