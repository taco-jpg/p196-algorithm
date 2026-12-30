import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseThirtyEightAlignedCarryPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyTerminal

/-! Factor the SAME original D7 physical Q38 at its actual terminal8.
The accepted phase37--40 trace forces the original forward exit to zero.
All earlier records and original guards remain. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseEightSixteenPrefix
open B581Row107U9SevenPhaseThirtyEightAlignedCarryPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPhaseThirtyEightFactoredPhysical

structure U9SevenPhaseThirtyEightFactoredOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPhaseThirtyEightAlignedCarryOriginalData Q B
  terminal_trace : PhaseThirtySevenFortyTerminalTrace Q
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
      let g := 12*(1-sigma)+4*tau+2*rho+zeta
      let G := aligned Z sigma 0
      let R := (Q 38).dropLast
      exitCarry Z sigma=0 ∧ bounded G ∧
        R=[12,12,16,16+sigma,g]++G ∧ Q 38=R++[8] ∧
        Q 39=phase8Prefix R 8 ∧ bounded R ∧ bounded (Q 39) ∧
        exitCarry (Q 39) 0=1 ∧ exitCarry (Q 39).reverse 1=1 ∧
        Q 40=aligned (Q 39) 0 1 ∧ bounded (Q 40)

theorem closing_b581_row107_u9_seven_phase38_factored_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPhaseThirtyEightFactoredOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_phase38_aligned_carry_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hKeep := returning_phase37_forty_terminal_trace Q h
  have hCopy := hKeep.2
  obtain ⟨T,U,L,h37,hT,hTNe,hTForward,hTReverse,hUWord,hU,h38,
      hLWord,hL,h39,hRest⟩ := hCopy
  obtain ⟨hLForward,hLReverse,h40,hQ40,h37One,h37Zero,hPair,
      hTerminal,hLast37,hDrop37⟩ := hRest
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      terminal_trace := hKeep.2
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
  let g := 12*(1-sigma)+4*tau+2*rho+zeta
  let G := aligned Z sigma 0
  let R := (Q 38).dropLast
  obtain ⟨hBoundary,hForwardQuotient,hReflectedQuotient,hCell,
      hWord38,hDrop38,hTake38,hExit,hForward⟩ := hOld.2.2.late X hThree
  have hZForward : exitCarry Z sigma=0 := hForward.symm.trans h37One
  have hPhysical :
      Q 38=[12,12,16,16+sigma,g]++(G++[8]) := by
    simpa only [hZForward,Nat.add_zero,G] using hWord38
  have hUFull :
      U++[8]=([12,12,16,16+sigma,g]++G)++[8] := by
    calc
      U++[8]=Q 38 := h38.symm
      _ = [12,12,16,16+sigma,g]++(G++[8]) := hPhysical
      _ = ([12,12,16,16+sigma,g]++G)++[8] :=
        (List.append_assoc [12,12,16,16+sigma,g] G [8]).symm
  have hUFactor : U=[12,12,16,16+sigma,g]++G :=
    List.append_cancel_right hUFull
  have hG : bounded G := by
    intro x hx
    apply hU x
    rw [hUFactor]
    exact List.mem_append_right _ hx
  have hUCanonical : U=R := by
    dsimp only [R]
    rw [h38,List.dropLast_concat]
  have hRFactor : R=[12,12,16,16+sigma,g]++G :=
    hUCanonical.symm.trans hUFactor
  have hRWord : Q 38=R++[8] :=
    h38.trans (congrArg (fun A : List Nat => A++[8]) hUCanonical)
  have hMap39 : Q 39=phase8Prefix R 8 :=
    (h39.trans hLWord).trans
      (congrArg (fun A : List Nat => phase8Prefix A 8) hUCanonical)
  have hR : bounded R :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hUCanonical) hU
  have hBound39 : bounded (Q 39) := by
    simpa only [h39] using hL
  have hForward39 : exitCarry (Q 39) 0=1 := by
    simpa only [h39] using hLForward
  have hReverse39 : exitCarry (Q 39).reverse 1=1 := by
    simpa only [h39] using hLReverse
  have hMap40 : Q 40=aligned (Q 39) 0 1 := by
    simpa only [h39] using h40
  exact ⟨hZForward,hG,hRFactor,hRWord,hMap39,hR,hBound39,
    hForward39,hReverse39,hMap40,hQ40⟩

#print axioms closing_b581_row107_u9_seven_phase38_factored_physical
end B581Row107U9SevenPhaseThirtyEightFactoredPhysical
end UniformCapLeftTailDynamics
