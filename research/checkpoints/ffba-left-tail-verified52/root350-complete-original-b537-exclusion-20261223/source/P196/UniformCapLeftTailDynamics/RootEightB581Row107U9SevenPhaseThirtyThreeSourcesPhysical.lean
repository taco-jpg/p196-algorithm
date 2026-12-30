import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenLateThirtyTwoPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveSources

/-! Original D7 phase33 source-row selection.
The accepted full source trace and the complete phase32 record remain.
The accepted row port is not identified with the earlier Q21 cut carry.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581U9SevenPhaseThirtyTwoCut B581Row107U9SevenLateThirtyTwoPhysical
open PhaseThirtyThreeTwelveSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPhaseThirtyThreeSourcesPhysical

structure U9SevenPhaseThirtyThreeSourcesOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenLateThirtyTwoOriginalData Q B
  physical_trace : PhaseThirtyOneThirtyEightTrace Q
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      let W := (Q 31).drop 6
      let sigma := exitCarry W.reverse 0
      let V := (Q 33).drop 6
      Phase33TwelveSourceTrace Q ∧
      ∃ K L J Y,
        Q 33=12::9::K ∧ (Q 33).drop 2=K ∧
        K=[10,18,17,11+sigma]++V ∧
        bounded K ∧ K≠[] ∧ exitCarry K.reverse 1=1 ∧ exitCarry K 1=1 ∧
        L=aligned K 1 1 ∧ bounded L ∧
        Q 34=5::0::L ∧ exitCarry (0::L).reverse 1=0 ∧
        Q 35=7::5::J ∧ bounded J ∧ J≠[] ∧ exitCarry J 0=1 ∧
        Q 36=14::(10+exitCarry J.reverse 1)::aligned J 0 1 ∧
        Q 37=8::Y ∧ bounded Y ∧ Y≠[] ∧ Y.tail≠[] ∧
        Y.headD 0=6+exitCarry J.reverse 1 ∧
        6≤Y.headD 0 ∧ Y.headD 0≤9 ∧ exitCarry Y.reverse 0=0 ∧
        (Y.headD 0=9 → exitCarry Y.tail.reverse 0=0) ∧
        phase34AfterFive (0::L)=(5::J)++[10] ∧
        phase36AfterFourteen (aligned (5::J) 0 1)=Y++[4] ∧
        J.length=K.length ∧ Y.tail.length=J.length

theorem closing_b581_row107_u9_seven_phase33_sources_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPhaseThirtyThreeSourcesOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_late_thirty_two_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      physical_trace := hOld.2.2.physical_trace
      late := ?_ }⟩
  intro X hThree
  let W := (Q 31).drop 6
  let sigma := exitCarry W.reverse 0
  let V := (Q 33).drop 6
  obtain ⟨V0,hWord31,hWord33,hDrop33,hTake33,hRest⟩ :=
    hOld.2.2.late X hThree
  have hVCanonical : V0=V := hDrop33.symm
  have hQ33Fixed : Q 33=[12,9,10,18,17,11+sigma]++V := by
    have hh := hWord33.trans
      (congrArg (fun A : List Nat => u9SevenPhaseThirtyThreePrefix sigma++A)
        hVCanonical)
    simpa only [u9SevenPhaseThirtyThreePrefix] using hh
  have hHead12 : (Q 33).headD 0=12 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hQ33Fixed
    simpa only [List.cons_append,List.headD_cons] using hh
  have hSources := returning_phase33_twelve_sources Q h hHead12
  refine ⟨hSources.2,?_⟩
  obtain ⟨T,hTWord,hT,hTReverse,hTForward,hSuffix⟩ := hSources.2
  obtain ⟨b,K,u,L,a,J,Y,hTK,hK,hKne,hLWord,hL,hQ34,hQ35,hJ,hJne,
      hRows,hKForward,hJForward,hQ36,hQ37,hY,hYne,hYTailne,hYHeadRaw,
      hYLower,hYUpper,hYReverse,hYNine,hMap34,hMap36,hJK,hYJ⟩ := hSuffix
  have hQ33Accepted : Q 33=12::b::K :=
    hTWord.trans (congrArg (fun A : List Nat => 12::A) hTK)
  have hJoin : 12::b::K=12::9::([10,18,17,11+sigma]++V) := by
    simpa only [List.cons_append,List.nil_append]
      using hQ33Accepted.symm.trans hQ33Fixed
  have hSecond := List.cons.inj (List.cons.inj hJoin).2
  have hb9 : b=9 := hSecond.1
  have hKFixed : K=[10,18,17,11+sigma]++V := hSecond.2
  have hSelected :
      exitCarry K.reverse 1=1 ∧ u=0 ∧ a=5 ∧
        exitCarry (u::L).reverse 1=0 := by
    simpa [PhaseThirtyThreeTwelveSources.SourceRows,hb9] using hRows
  obtain ⟨hKReverse,hu0,ha5,hRowPort⟩ := hSelected
  have hQ33Nine : Q 33=12::9::K := by
    simpa only [hb9] using hQ33Accepted
  have hDropTwo : (Q 33).drop 2=K := by
    have hh := congrArg (fun A : List Nat => A.drop 2) hQ33Nine
    simpa only [List.drop_succ_cons,List.drop_zero] using hh
  have hLFixed : L=aligned K 1 1 := by
    simpa only [hb9,Nat.reduceAdd,Nat.reduceDiv] using hLWord
  have hQ34Fixed : Q 34=5::0::L := by
    simpa only [hu0] using hQ34
  have hZeroRowPort : exitCarry (0::L).reverse 1=0 := by
    simpa only [hu0] using hRowPort
  have hQ35Fixed : Q 35=7::5::J := by
    simpa only [ha5] using hQ35
  have hQ36Fixed : Q 36=14::(10+exitCarry J.reverse 1)::aligned J 0 1 := by
    simpa only [ha5,Nat.reduceMul] using hQ36
  have hYHead : Y.headD 0=6+exitCarry J.reverse 1 := by
    have hh : Y.headD 0=10+exitCarry J.reverse 1-4 := by
      simpa only [ha5,Nat.reduceMul] using hYHeadRaw
    omega
  have hMap34Fixed : phase34AfterFive (0::L)=(5::J)++[10] := by
    simpa only [hu0,ha5] using hMap34
  have hMap36Fixed :
      phase36AfterFourteen (aligned (5::J) 0 1)=Y++[4] := by
    simpa only [ha5] using hMap36
  exact ⟨K,L,J,Y,hQ33Nine,hDropTwo,hKFixed,hK,hKne,hKReverse,hKForward,
    hLFixed,hL,hQ34Fixed,hZeroRowPort,hQ35Fixed,hJ,hJne,hJForward,hQ36Fixed,
    hQ37,hY,hYne,hYTailne,hYHead,hYLower,hYUpper,hYReverse,hYNine,
    hMap34Fixed,hMap36Fixed,hJK,hYJ⟩

#print axioms closing_b581_row107_u9_seven_phase33_sources_physical
end B581Row107U9SevenPhaseThirtyThreeSourcesPhysical
end UniformCapLeftTailDynamics
