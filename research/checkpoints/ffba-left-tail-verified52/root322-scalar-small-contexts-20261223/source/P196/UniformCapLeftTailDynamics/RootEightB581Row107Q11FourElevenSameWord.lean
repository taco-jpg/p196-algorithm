import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11FourElevenExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenB581Row107SameWordResidual

/-! Exclude one Q11 prefix under the SAME B581/row107 original whole parent.
The parent parameter n stays independent of both ten-cell cuts and the
nine-cell B cut. No complete B581 or Q11 cover is assumed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseElevenThirteenSameWordPredecessor
open PhaseTenTwelveSameWordTerminalState PhaseTwelveFourteenSameWordTerminalState
open ClosingOpeningSameWordPredecessor
open PhaseSixteenEighteenB581ForwardSources PhaseThirteenCommonSixTerminalCut
open PhaseFifteenB581Row107SameWordResidual B581Row107Q11FourElevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q11FourElevenSameWord

theorem closing_b581_row107_excludes_q11_four_eleven
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107) :
    ClosingOpeningWholeState Q B n ∧ (Q 11).take 10≠q11FourElevenPrefix := by
  refine ⟨hWhole,?_⟩
  intro hD10
  obtain ⟨_,_,hRow107⟩ :=
    closing_b581_row107_same_word_residual Q B n hWhole hB9 hC10
  have hEleven : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hTen := hEleven.1
  rcases hTen with ⟨hParent,_,hD,_,_,_,hRow12,hTerminal,_,_,_⟩
  have hParentData := hParent
  rcases hParentData with ⟨_,hQ12,_,_,_,_,_,hMap12,_,_,_,_,_,_,_,_⟩
  let K := (Q 11).drop 10
  have hSplit : Q 11=q11FourElevenPrefix++K := by
    rw [←hD10,List.take_append_drop]
  have hK : bounded K := by
    intro x hx
    apply hD x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hImage : Q 12=aligned (q11FourElevenPrefix++K) 1 1 := by
    exact hRow12.trans (congrArg (fun X : List Nat => aligned X 1 1) hSplit)
  have hForward : exitCarry q11FourElevenPrefix 1=1 := by rfl
  have hH : bounded (aligned K 1 1) := by
    intro x hx
    apply hQ12 x
    rw [hImage,aligned_append,hForward]
    exact List.mem_append.mpr (Or.inr hx)
  have hScan : paddedScan (Q 12) 0 0 (2+exitCarry (Q 12).reverse 0) 2=
      Q 13++[4] := by
    simpa only [PhaseTwelvePrefix.phase12Prefix,paddedScan] using hMap12
  have hFullMap : paddedScan (aligned (q11FourElevenPrefix++K) 1 1) 0 0
      (2+exitCarry (aligned (q11FourElevenPrefix++K) 1 1).reverse 0) 2=
      Q 13++[4] := by
    simpa only [hImage] using hScan
  obtain ⟨hSource,hCut⟩ :=
    four_eleven_same_phase12_cut K (Q 13) hK hH hFullMap hC10
  have hFixedTerminal : Terminal16State ((q11FourElevenPrefix++K)++[10,13]) 6 := by
    rw [hSplit] at hTerminal
    exact hTerminal
  have hStateOne := four_eleven_terminal_state_one K hFixedTerminal
  have hNineMap : paddedScan (aligned K 1 1) 0 0
      (3+exitCarry (aligned K 1 1).reverse 0) 2=
      (9::((Q 13).drop 10).tail)++[4] := by
    rw [hRow107.source_nine] at hCut
    exact hCut
  exact phase12_state_one_source_one_excludes_next_nine
    K ((Q 13).drop 10).tail hK hH hStateOne hSource hNineMap

#print axioms closing_b581_row107_excludes_q11_four_eleven
end B581Row107Q11FourElevenSameWord
end UniformCapLeftTailDynamics
