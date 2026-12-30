import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseThirtyEightSourcePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseThirtySevenCarryAlignment

/-! The original D7 phase34/36 maps remove the sole phase37 reflected
crossing. Both phase38 source quotients are the SAME earlier sigma.
Complete preceding maps, borders and original guards remain retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenPhaseThirtyEightSourcePhysical
open B581U9SevenPhaseThirtySevenCut B581U9SevenPhaseThirtySevenCarryAlignment
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPhaseThirtyEightAlignedCarryPhysical

structure U9SevenPhaseThirtyEightAlignedCarryOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPhaseThirtyEightSourceOriginalData Q B
  physical_trace : PhaseThirtyOneThirtyEightTrace Q
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      let W := (Q 31).drop 6
      let sigma := exitCarry W.reverse 0
      let V := (Q 33).drop 6
      let tau := exitCarry V.reverse 1
      let P := (Q 35).drop 6
      let rho := exitCarry P.reverse 1
      let Z := (Q 37).drop 6
      let zeta := exitCarry Z.reverse 0
      let b := 6+4*sigma+2*tau+rho
      let g := 12*(1-sigma)+4*tau+2*rho+zeta
      (sigma=0 → tau=1 → rho=1 → zeta=0) ∧
        b/10=sigma ∧ (b+zeta)/10=sigma ∧
        b%10+(b+zeta)%10=g ∧
        Q 38=[12,12,16,16+sigma,g]++
          (aligned Z sigma 0++[8+exitCarry Z sigma]) ∧
        (Q 38).drop 5=aligned Z sigma 0++[8+exitCarry Z sigma] ∧
        (Q 38).take 5=[12,12,16,16+sigma,g] ∧
        exitCarry Z sigma≤1 ∧ exitCarry (Q 37) 1=exitCarry Z sigma

theorem closing_b581_row107_u9_seven_phase38_aligned_carry_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPhaseThirtyEightAlignedCarryOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_phase38_source_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      physical_trace := hOld.2.2.physical_trace
      late := ?_ }⟩
  intro X hThree
  let W := (Q 31).drop 6
  let sigma := exitCarry W.reverse 0
  let V := (Q 33).drop 6
  let tau := exitCarry V.reverse 1
  let P := (Q 35).drop 6
  let rho := exitCarry P.reverse 1
  let Z := (Q 37).drop 6
  let zeta := exitCarry Z.reverse 0
  let b := 6+4*sigma+2*tau+rho
  let g := 12*(1-sigma)+4*tau+2*rho+zeta
  obtain ⟨hSourceWord,hZ,hZNe,hBLo,hBHi,hStateZ,hZeta,hK,hC,hCell,
      hExitBit,hWord38,hDrop38,hTake38,hLength38,hForward38⟩ :=
    hOld.2.2.late X hThree
  obtain ⟨P0,Z0,hWord35,hDrop35,hTake35,hWord37,hDrop37,hTake37,
      hV,hG,hP0,hH,hZ0,hVNe,hP0Ne,hZ0Ne,hPV,hZP,hSigma,hTau,hRho0,
      hGBit,hHBit,hVForward,hPForward,hVState,hP0State,hZ0State,
      hFrame34,hScan34,hFrame36,hScan36⟩ := hOld.2.2.earlier.late X hThree
  have hPCanonical : P0=P := hDrop35.symm
  have hZCanonical : Z0=Z := hDrop37.symm
  subst P0
  subst Z0
  have hRho : rho≤1 := hRho0
  have h34Full : paddedScan (aligned V 1 1) 0 1
      (3+2*sigma+tau+exitCarry (aligned V 1 1).reverse 1) 4=P++[10] := hScan34
  have h36Full : paddedScan (aligned P 1 1) 0 0
      (1+4*sigma+2*tau+rho+exitCarry (aligned P 1 1).reverse 0) 2=Z++[4] :=
    hScan36
  have hBoundary : sigma=0 → tau=1 → rho=1 → zeta=0 := by
    intro hSigmaZero hTauOne hRhoOne
    have hStateThree : Terminal16State (V++[16,16]) 3 := by
      simpa only [hSigmaZero,Nat.add_zero] using hVState
    have hVReverse : exitCarry V.reverse 1=1 := hTauOne
    have hPReverse : exitCarry P.reverse 1=1 := hRhoOne
    have h34Fixed : paddedScan (aligned V 1 1) 0 1
        (4+exitCarry (aligned V 1 1).reverse 1) 4=P++[10] := by
      simpa only [hSigmaZero,hTauOne,Nat.mul_zero,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMul] using h34Full
    have h36Fixed : paddedScan (aligned P 1 1) 0 0
        (4+exitCarry (aligned P 1 1).reverse 0) 2=Z++[4] := by
      simpa only [hSigmaZero,hTauOne,hRhoOne,Nat.mul_zero,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMul] using h36Full
    exact phase34_phase36_double_positive_forces_zero
      V P Z hV hP0 hZ0 hG hH hVNe hP0Ne hStateThree
      hVReverse hPReverse h34Fixed h36Fixed
  obtain ⟨hForwardSame,hReflectedSame,hCellSame⟩ :=
    phase37_three_bit_carry_alignment sigma tau rho zeta
      hSigma hTau hRho hZeta hBoundary
  have hWord : Q 38=[12,12,16,16+sigma,g]++
      (aligned Z sigma 0++[8+exitCarry Z sigma]) := by
    simpa only [u9SevenPhaseThirtyEightFivePrefix,
      hForwardSame,hReflectedSame,hCellSame] using hWord38
  have hDrop : (Q 38).drop 5=aligned Z sigma 0++[8+exitCarry Z sigma] := by
    simpa only [hForwardSame] using hDrop38
  have hTake : (Q 38).take 5=[12,12,16,16+sigma,g] := by
    simpa only [u9SevenPhaseThirtyEightFivePrefix,hReflectedSame,hCellSame]
      using hTake38
  have hExit : exitCarry Z sigma≤1 := by
    simpa only [hForwardSame] using hExitBit
  have hForward : exitCarry (Q 37) 1=exitCarry Z sigma := by
    simpa only [hForwardSame] using hForward38
  exact ⟨hBoundary,hForwardSame,hReflectedSame,hCellSame,hWord,hDrop,hTake,
    hExit,hForward⟩

#print axioms closing_b581_row107_u9_seven_phase38_aligned_carry_physical
end B581Row107U9SevenPhaseThirtyEightAlignedCarryPhysical
end UniformCapLeftTailDynamics
