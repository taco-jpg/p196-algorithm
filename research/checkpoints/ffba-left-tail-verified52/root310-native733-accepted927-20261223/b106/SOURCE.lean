import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenFifteenEndpointCompatibility

/-! The SAME original B prefix forces its cut-nine reverse-one endpoint.
Only accepted terminal normal peeling and the accepted deficit obstruction are used.
The actual consumer keeps the whole Q/B/n parent, both original seeded Q13 roots,
and the complete pending phase13-to-seeded-phase15 residual record.
No original Q13 row is removed without an explicit low-seam premise.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseElevenThirteenSameWordPredecessor
open PhaseTwelveFourteenSameWordTerminalState
open PhaseThirteenFifteenSeededCarryAnnotatedPredecessor
open ClosingOpeningSameWordPredecessor
open PhaseElevenThirteenEndpointCompatibility
open PhaseThirteenFifteenEndpointCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFifteenB106ResidualEndpoint

def b106Prefix : List Nat := [12,10,3,5,12,12,12,7,9]

theorem terminal16_b106_residual_reverse_one
    (W : List Nat) (hW : bounded W)
    (hState : Terminal16State (b106Prefix++W) 4) :
    exitCarry W.reverse 1=1 := by
  have h0 : Terminal16State (12::10::3::5::12::12::12::7::9::W) 4 := by
    simpa only [b106Prefix,List.cons_append,List.nil_append] using hState
  have h1 : Terminal16State (10::3::5::12::12::12::7::9::W) 8 :=
    terminal16_normal_step (10::3::5::12::12::12::7::9::W) 4 12 h0
      (by decide) (by decide)
  have h2 : Terminal16State (3::5::12::12::12::7::9::W) 2 :=
    terminal16_normal_step (3::5::12::12::12::7::9::W) 8 10 h1
      (by decide) (by decide)
  have h3 : Terminal16State (5::12::12::12::7::9::W) 1 :=
    terminal16_normal_step (5::12::12::12::7::9::W) 2 3 h2
      (by decide) (by decide)
  have h4 : Terminal16State (12::12::12::7::9::W) 4 :=
    terminal16_normal_step (12::12::12::7::9::W) 1 5 h3
      (by decide) (by decide)
  have h5 : Terminal16State (12::12::7::9::W) 8 :=
    terminal16_normal_step (12::12::7::9::W) 4 12 h4
      (by decide) (by decide)
  have h6 : Terminal16State (12::7::9::W) 4 :=
    terminal16_normal_step (12::7::9::W) 8 12 h5
      (by decide) (by decide)
  have h7 : Terminal16State (7::9::W) 8 :=
    terminal16_normal_step (7::9::W) 4 12 h6
      (by decide) (by decide)
  have hBound : exitCarry W.reverse 1<=1 :=
    exit_bound W.reverse 1 (by decide)
      (fun x hx => hW x (List.mem_reverse.mp hx))
  have hBits : exitCarry W.reverse 1=0 ∨ exitCarry W.reverse 1=1 := by
    omega
  rcases hBits with hZero | hOne
  · have hTailZero : exitCarry (9::W).reverse 1=0 := by
      rw [List.reverse_cons,exit_append,hZero]
      rfl
    exact False.elim
      (terminal16_deficit_reverse_zero_impossible (9::W) 8 (by decide) h7 hTailZero)
  · exact hOne

theorem closing_b106_residual_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : B.take 9=b106Prefix) :
    ClosingOpeningWholeState Q B n ∧
      PhaseThirteenFifteenSeededCarryAnnotatedPrefix Q B 9 ∧
      PhaseThirteenFifteenEndpointData Q B 10 ∧
      PhaseThirteenTargetEndpoint Q 10∈
        (invWithPorts (11::b106Prefix) [2] 0 0 7 ++
          invWithPorts (11::b106Prefix) [6] 0 0 7).filter
            (fun row => terminal16ExactPrefixPossible row.1 2 row.2.1) ∧
      exitCarry (B.drop 9).reverse 1=1 ∧
      phaseFifteenSeededReverseEndpoint B 10=1 ∧
      (PhaseThirteenTargetEndpoint Q 10).2.2<=
        phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q 10)+
          phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q 10) := by
  have hTake : (B.take 9).length=9 := by
    rw [hPrefix]
    rfl
  have hNine : 9<=B.length := by
    rw [←hTake]
    exact List.length_take_le' 9 B
  have hJoined :=
    closing_phase13_seeded_phase15_annotated_endpoint_compatibility Q B n 9 hWhole hNine
  have hData : PhaseThirteenFifteenEndpointData Q B 10 := hJoined.2.2.1
  have hEleven : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hState : PhaseTwelveFourteenSameWordState Q B := hEleven.1.1
  have hB : bounded B := hState.1.2.1.1
  have hSplit : B=b106Prefix++B.drop 9 := by
    calc
      B=B.take 9++B.drop 9 := (List.take_append_drop 9 B).symm
      _=b106Prefix++B.drop 9 := by rw [hPrefix]
  have hTail : bounded (B.drop 9) := by
    intro x hx
    apply hB x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hTerminal : Terminal16State (b106Prefix++B.drop 9) 4 := by
    rw [←hSplit]
    exact hData.tail_terminal
  have hReverse : exitCarry (B.drop 9).reverse 1=1 :=
    terminal16_b106_residual_reverse_one (B.drop 9) hTail hTerminal
  have hTarget : phaseFifteenSeededReverseEndpoint B 10=1 :=
    ((hData.seed_offset 9 rfl).2.2.2).trans hReverse
  have hMember :
      PhaseThirteenTargetEndpoint Q 10∈
        (invWithPorts (11::b106Prefix) [2] 0 0 7 ++
          invWithPorts (11::b106Prefix) [6] 0 0 7).filter
            (fun row => terminal16ExactPrefixPossible row.1 2 row.2.1) := by
    simpa only [hPrefix] using hJoined.2.2.2
  have hNotLow :
      ¬(phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q 10)+
          phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q 10)<
        (PhaseThirteenTargetEndpoint Q 10).2.2) := by
    intro hLow
    exact Nat.one_ne_zero (hTarget.symm.trans (hData.compatible.1 hLow))
  have hSeam :
      (PhaseThirteenTargetEndpoint Q 10).2.2<=
        phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q 10)+
          phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q 10) :=
    Nat.le_of_not_lt hNotLow
  exact ⟨hWhole,hJoined.2.1,hData,hMember,hReverse,hTarget,hSeam⟩

theorem closing_b106_low_seam_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : B.take 9=b106Prefix)
    (hLow :
      phaseThirteenRowPad (PhaseThirteenTargetEndpoint Q 10)+
        phaseThirteenRowInlet (PhaseThirteenTargetEndpoint Q 10)<
      (PhaseThirteenTargetEndpoint Q 10).2.2) : False := by
  obtain ⟨_,_,_,_,_,_,hSeam⟩ :=
    closing_b106_residual_endpoint Q B n hWhole hPrefix
  exact (Nat.not_lt_of_ge hSeam) hLow

#print axioms UniformCapLeftTailDynamics.PhaseFifteenB106ResidualEndpoint.terminal16_b106_residual_reverse_one
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB106ResidualEndpoint.closing_b106_residual_endpoint
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB106ResidualEndpoint.closing_b106_low_seam_impossible
end PhaseFifteenB106ResidualEndpoint
end UniformCapLeftTailDynamics
