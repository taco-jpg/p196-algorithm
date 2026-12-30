import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPositivePortsPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseEighteenTwentyPorts

/-! Attach the phase18/20 complement to the SAME canonical Q19/Q21 tails.
The original five guards and all earlier data remain. The physical
D7 prefix is a condition inside the returned record, not a new input.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenPositivePortsPhysical B581U9SevenPhaseEighteenTwentyPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenLateTwentyPhysical

structure U9SevenLateTwentyOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPositiveOriginalData Q B
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ∃ N T U y,
        (Q 17).drop 11=7::N ∧
        (Q 19).drop 11=(13+exitCarry N.reverse 1)::T ∧
        (Q 21).drop 11=y::U ∧
        bounded T ∧ bounded (aligned T 1 0) ∧ bounded U ∧
        exitCarry N.reverse 1≤1 ∧ exitCarry T.reverse 0≤1 ∧
        exitCarry (aligned T 1 0).reverse 0≤1 ∧
        exitCarry ((Q 19).drop 11).reverse 0=1 ∧
        exitCarry ((Q 21).drop 11).reverse 1+exitCarry N.reverse 1=1 ∧
        SevenPhaseTwentyHeadCases (exitCarry N.reverse 1)
          (exitCarry T.reverse 0) (exitCarry (aligned T 1 0).reverse 0) y ∧
        AlignedPaddedState N (T++[4]) 0 1 0
          (6+exitCarry N.reverse 1) 2 (exitCarry N.reverse 1) ∧
        paddedScan (aligned N 0 1) 1 0
          (5+exitCarry N.reverse 1+exitCarry (aligned N 0 1).reverse 0) 2=T++[4] ∧
        paddedScan (aligned T 1 0)
          ((7+2*exitCarry N.reverse 1+exitCarry T.reverse 0+1)/10) 0
          ((7+2*exitCarry N.reverse 1+exitCarry T.reverse 0+
            exitCarry (aligned T 1 0).reverse 0)%10) 8=U++[16]

theorem closing_b581_row107_u9_seven_late_twenty_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenLateTwentyOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_positive_ports_physical
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,{ earlier := hOld.2.2, late := ?_ }⟩
  intro X hThree
  obtain ⟨J,L,M,N,hQ11,hLWord,hBWord,hQ17,hNWord,hRest⟩ :=
    hOld.2.2.seven X hThree
  have hEighteen := hOld.2.2.earlier.earlier.earlier
  have hTwenty := hOld.2.2.earlier.earlier
  obtain ⟨P0,hPDropNine,hPDrop,hPState,h18Map,h18Exact⟩ := hEighteen.late
  obtain ⟨R0,hRWord,hRDrop,hP,hR,hr,hPForward,hRForward,
      hPNe,hRNe,hLength,hRState,h20Map,h20Exact⟩ := hTwenty.late
  have h18Canonical : AlignedPaddedState (7::N) (((Q 19).drop 11)++[4])
      1 1 0 7 2 0 := by
    simpa only [hNWord,hPDrop] using h18Map
  have h18ExactCanonical : paddedScan (aligned (7::N) 1 1) 0 0
      (7+exitCarry (aligned (7::N) 1 1).reverse 0) 2=((Q 19).drop 11)++[4] := by
    simpa only [hNWord,hPDrop] using h18Exact
  have h20Canonical : AlignedPaddedState ((Q 19).drop 11)
      (((Q 21).drop 11)++[16]) 1 0 0
      (4+exitCarry ((Q 19).drop 11).reverse 0) 8
      (exitCarry ((Q 19).drop 11).reverse 0) := by
    simpa only [hRDrop] using h20Map
  have h20ExactCanonical : paddedScan (aligned ((Q 19).drop 11) 1 0) 1 0
      (3+exitCarry ((Q 19).drop 11).reverse 0+
        exitCarry (aligned ((Q 19).drop 11) 1 0).reverse 0) 8=
      ((Q 21).drop 11)++[16] := by
    simpa only [hRDrop] using h20Exact
  have hRCanonical : bounded ((Q 21).drop 11) := by
    simpa only [hRDrop] using hR
  obtain ⟨T,U,y,hPWord,hUWord,hT,hTImage,hU,ht,he,hv,hPReverse,
      hComplement,hCases,hNMap,hNExact,hTExact⟩ :=
    phase18_seven_phase20_complete_port_cut N ((Q 19).drop 11)
      ((Q 21).drop 11) h18Canonical h18ExactCanonical
      h20Canonical h20ExactCanonical hRCanonical
  exact ⟨N,T,U,y,hNWord,hPWord,hUWord,hT,hTImage,hU,ht,he,hv,
    hPReverse,hComplement,hCases,hNMap,hNExact,hTExact⟩

#print axioms closing_b581_row107_u9_seven_late_twenty_physical
end B581Row107U9SevenLateTwentyPhysical
end UniformCapLeftTailDynamics
