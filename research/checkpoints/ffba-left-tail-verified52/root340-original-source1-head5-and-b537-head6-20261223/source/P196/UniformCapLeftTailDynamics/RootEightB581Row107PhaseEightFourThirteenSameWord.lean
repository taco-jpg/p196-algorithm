import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightFourThirteen
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! The exact Q9 [4,13] predecessor restriction on the SAME whole Q/B/n.
The arbitrary n is retained, and the fixed Q9 cut10 is transported once.
The V=U++[4] boundary and actual Q7=8::U word are returned explicitly.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSevenNineSameWordPredecessor ClosingOpeningSameWordPredecessor
open B581Row107PhaseEightFourThirteenBoundary B581Row107PhaseEightFourThirteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseEightFourThirteenSameWord

theorem closing_q9_four_thirteen_phase8_cut
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix) :
    ClosingOpeningWholeState Q B n ∧
      ∃ U Z, Q 7=8::U ∧ U++[4]=phase8FourThirteenSourcePrefix++Z ∧
        PhaseEightFourThirteenResidual Z ((Q 9).drop 10) := by
  have hSeven : PhaseSevenNinePredecessorPrefix Q B n := hWhole.1.1.1.1.1
  have hQ8 := hSeven.1.2.1
  rcases hSeven.2 with
    ⟨U,V,a,A,hVword,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6,ha,
      hPrefix6,hResidual6,h6f,h6r,hQ6,hQ7,hV,hRow8,hVf,hVr,
      hMap6,hMapResidual,hMapV,hState7,hStateV,hWhole7,hWholeU,
      hLength7,hLength8,hLength9V,hLength7V,hTakeV,hTake7,hMember,hKeepV,hKeep7⟩
  have hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) := by
    simpa only [hRow8] using hQ8
  let H := (Q 9).drop 10
  have hQ9Split : Q 9=q9FourThirteenPrefix++H := by
    dsimp only [H]
    rw [←hQ9Ten,List.take_append_drop]
  have hFixedMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8=
      (q9FourThirteenPrefix++H)++[16] :=
    hMapV.trans (congrArg (fun W : List Nat => W++[16]) hQ9Split)
  obtain ⟨Z,hShape,hResidual⟩ :=
    phase8_q9_four_thirteen_complete_cut V H hV hImage hStateV hVr
      (by simpa only [List.append_assoc] using hFixedMap)
  exact ⟨hWhole,U,Z,h7,hVword.symm.trans hShape,hResidual⟩

end B581Row107PhaseEightFourThirteenSameWord
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightFourThirteenSameWord.closing_q9_four_thirteen_phase8_cut
