import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFivePhysicalExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenSourceOneCut

/-! Attach the source7,1 residual to the SAME original Q/B/n under the
original five U9 guards. The physical Q1/Q3 prefixes occur only in the
returned implication. Preserve the complete Late22 record, the earlier
joint source5 exclusion, and both downstream terminal borders.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581U9PhaseTwoCoupledSelection B581Row107ZeroNineBothCoupledSameWord
open B581Row107ZeroNineLateTwentyTwoSameWord
open B581Row107U9SevenFivePhysicalExclusion B581U9SevenSourceOneCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenSourceOnePhysical

structure ZeroNineSevenSourceOnePhysicalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : ZeroNineLateTwentyTwoData Q B
  joint_source_five_exclusion :
    ∀ P T : List Nat,
      Q 1=[13,16,7,0,2,7,11,8,12,4,5,8,15,7,5]++P →
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++T → False
  source_one :
    ∀ H T : List Nat,
      Q 1=[13,16,7,0,2,7,11,8,12,4,5,8,15]++H →
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++T →
      ∃ P A V K E J : List Nat,
        H=7::1::P ∧ T=8::A ∧
        Q 5=[7,12,7,5,3,10,9,12,11,17,10,10,18]++(14::13::V) ∧
        (Q 9).drop 10=0::4::5::E ∧
        (Q 11).drop 10=7::9::9::J ∧
        bounded P ∧ bounded A ∧ bounded V ∧ bounded K ∧
        exitCarry P.reverse 0=0 ∧ Terminal16State (P++[10]) 1 ∧
        AlignedPaddedState P (A++[16]) 0 0 0 2 8 0 ∧
        paddedScan (aligned P 0 0) 0 0
          (2+exitCarry (aligned P 0 0).reverse 0) 8=A++[16] ∧
        AlignedPaddedState A (V++[10]) 0 1 1 8 4 1 ∧
        paddedScan (aligned A 0 1) 1 1
          (7+exitCarry (aligned A 0 1).reverse 1) 4=V++[10] ∧
        AlignedPaddedState V K 1 1 0 8 2 1 ∧
        paddedScan (aligned V 1 1) 0 0
          (8+exitCarry (aligned V 1 1).reverse 0) 2=K ∧
        exitCarry K.reverse 0=1 ∧
        Terminal16State ((10::9::K)++[10]) 9 ∧
        AlignedPaddedState (10::9::K) (5::(E++[16])) 1 0 0 3 8 1 ∧
        paddedScan (aligned (10::9::K) 1 0) 0 0
          (3+exitCarry (aligned (10::9::K) 1 0).reverse 0) 8=5::(E++[16]) ∧
        Terminal16State (E++[16,16]) 2 ∧
        AlignedPaddedState E (J++[10]) 0 1 1 1 4 0 ∧
        paddedScan (aligned E 0 1) 1 1
          (exitCarry (aligned E 0 1).reverse 1) 4=J++[10] ∧
        exitCarry J.reverse 1=0

theorem closing_b581_row107_u9_seven_source_one_physical_data
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ZeroNineSevenSourceOnePhysicalData Q B := by
  have hOld := closing_b581_row107_u9_seven_five_physical_exclusion
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2.1
      joint_source_five_exclusion := hOld.2.2.2
      source_one := ?_ }⟩
  intro H T hOne hThree
  have hBoth : ZeroNineBothCoupledData Q B :=
    hOld.2.2.1.earlier.earlier.earlier.earlier
  rcases hBoth.coupled with hFour|hDouble
  · obtain ⟨D,Z,F,E,J,hQ3,_⟩ := hFour
    have hh := congrArg (fun X : List Nat => (X.drop 11).headD 0)
      (hQ3.symm.trans hThree)
    simp only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero,List.headD_cons] at hh
    have hFalse : False := by omega
    exact False.elim hFalse
  · obtain ⟨D,Z,F,E,J,W,hQ3,hQ5,hDState,hDMap,hDExact,hQ1,
      hOpeningTerminal,hWForward,hWState,hWMap,hWExact,hInitialCases,
      hQ9,hQ11,hZState,hZMap,hZExact,hFState,hFMap,hFExact,
      hEState,hEMap,hEExact,hJReverse,hDNotSmall,hCases⟩ := hDouble
    have hDWord : D=7::T := by
      have hh := congrArg (fun X : List Nat => X.drop 13)
        (hQ3.symm.trans hThree)
      simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero] using hh
    have hDHead : D.headD 0=7 := by rw [hDWord]; rfl
    have hWWord : W=8::15::H := by
      have hh := congrArg (fun X : List Nat => X.drop 11)
        (hQ1.symm.trans hOne)
      simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero] using hh
    obtain ⟨x,y,H0,l,s,i,hChoice,hRows,hForward,hState,hMap,hExact⟩ := hCases
    have hSame : x::y::H0=8::15::H := hChoice.symm.trans hWWord
    have hx : x=8 := (List.cons.inj hSame).1
    have hRest : y::H0=15::H := (List.cons.inj hSame).2
    have hy : y=15 := (List.cons.inj hRest).1
    have hSameH : H0=H := (List.cons.inj hRest).2
    subst x
    subst y
    subst H0
    have hPorts : l=1 ∧ s=0 ∧ i=1 := by
      rcases hRows with h45|h810|h815
      · have hFalse : (8 : Nat)=4 := h45.1
        omega
      · have hFalse : (15 : Nat)=10 := h810.2.1
        omega
      · exact ⟨h815.2.2.1,h815.2.2.2.1,h815.2.2.2.2.1⟩
    rcases hPorts with ⟨rfl,rfl,rfl⟩
    obtain ⟨P,A,V,K,hHOne,hDRefined,hZRefined,hFRefined,
        hP,hPReverse,hPState,hPFrame,hPExact,hAFrame,hAExact,
        hVFrame,hVExact,hK,hKReverse⟩ :=
      phase2_u9_eight_fifteen_seven_source_one_cut H D Z F E
        (by simpa only [Nat.reduceSub] using hState) hMap
        (by simpa only [Nat.reduceSub,Nat.zero_add] using hExact)
        hDHead hDState hZState hDMap hDExact hZMap hZExact hFMap hEState
    have hTWord : T=8::A :=
      (List.cons.inj (hDWord.symm.trans hDRefined)).2
    have hQ5Refined :
        Q 5=[7,12,7,5,3,10,9,12,11,17,10,10,18]++(14::13::V) :=
      hQ5.trans (congrArg
        (fun X : List Nat => [7,12,7,5,3,10,9,12,11,17,10,10,18]++X)
        hZRefined)
    have hFStateKeep : Terminal16State ((10::9::K)++[10]) 9 := by
      simpa only [hFRefined] using hFState
    have hFFrameKeep :
        AlignedPaddedState (10::9::K) (5::(E++[16])) 1 0 0 3 8 1 := by
      simpa only [hFRefined] using hFMap
    have hFExactKeep : paddedScan (aligned (10::9::K) 1 0) 0 0
        (3+exitCarry (aligned (10::9::K) 1 0).reverse 0) 8=5::(E++[16]) := by
      simpa only [hFRefined] using hFExact
    exact ⟨P,A,V,K,E,J,hHOne,hTWord,hQ5Refined,hQ9,hQ11,
      hP,hAFrame.source_bounded,hVFrame.source_bounded,hK,
      hPReverse,hPState,hPFrame,hPExact,hAFrame,hAExact,hVFrame,hVExact,
      hKReverse,hFStateKeep,hFFrameKeep,hFExactKeep,
      hEState,hEMap,hEExact,hJReverse⟩

#print axioms closing_b581_row107_u9_seven_source_one_physical_data
end B581Row107U9SevenSourceOnePhysical
end UniformCapLeftTailDynamics
