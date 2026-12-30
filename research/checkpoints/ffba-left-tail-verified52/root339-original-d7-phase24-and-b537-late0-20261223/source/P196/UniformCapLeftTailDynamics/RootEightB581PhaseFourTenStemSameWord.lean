import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourTenStem
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourSevenTwelveSevenFiveCut
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! SAME-parent attachment of the phase4 ten-stem residuals.
The original parent n is independent of the fixed Q5 cut8.
The v15 branch retains its literal deficit state; all source and image
ports and the complete target suffix [10] survive.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseThreeFiveSameWordPredecessor ClosingOpeningSameWordPredecessor
open B581PhaseFourSevenTwelveSevenFiveCut B581PhaseFourTenStem
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourTenStemSameWord

theorem closing_phase4_ten_stem_word
    (Q : Nat → List Nat) (B R : List Nat) (n v : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hv : v=10 ∨ v=15 ∨ v=12 ∨ v=17)
    (hQ5 : Q 5=7::12::7::5::3::10::9::v::R) :
    ClosingOpeningWholeState Q B n ∧
    ∃ D, Q 3=12::12::10::6::D ∧ PhaseFourTenStemResidual D R v := by
  have hThree : ThreeFiveSameWordData Q := hWhole.1.1.1.2.2
  obtain ⟨D,hQ3,hState,hData,hMap⟩ :=
    three_five_seven_twelve_seven_five_complete_cut
      Q (3::10::9::v::R) hThree hQ5
  have hDataFixed :
      AlignedPaddedState D (3::10::9::v::(R++[10])) 0 1 1 4 4 0 := by
    simpa only [List.cons_append] using hData
  have hMapFixed : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) 1 1
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 1) 4=
      3::10::9::v::(R++[10]) := by
    simpa only [List.cons_append] using hMap
  exact ⟨hWhole,D,hQ3,phase4_ten_stem_complete_cut
    D R v hv hState hDataFixed hMapFixed⟩

theorem closing_phase4_ten_stem_prefix
    (Q : Nat → List Nat) (B : List Nat) (n v : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hv : v=10 ∨ v=15 ∨ v=12 ∨ v=17)
    (hQ5Prefix : (Q 5).take 8=[7,12,7,5,3,10,9,v]) :
    ClosingOpeningWholeState Q B n ∧
    ∃ D, Q 3=12::12::10::6::D ∧
      PhaseFourTenStemResidual D ((Q 5).drop 8) v := by
  have hQ5 : Q 5=7::12::7::5::3::10::9::v::((Q 5).drop 8) := by
    calc
      Q 5=(Q 5).take 8++(Q 5).drop 8 := (List.take_append_drop 8 (Q 5)).symm
      _ =[7,12,7,5,3,10,9,v]++(Q 5).drop 8 :=
        congrArg (fun W : List Nat => W++(Q 5).drop 8) hQ5Prefix
      _ =7::12::7::5::3::10::9::v::((Q 5).drop 8) := rfl
  exact closing_phase4_ten_stem_word Q B ((Q 5).drop 8) n v hWhole hv hQ5

#print axioms closing_phase4_ten_stem_word
#print axioms closing_phase4_ten_stem_prefix
end B581PhaseFourTenStemSameWord
end UniformCapLeftTailDynamics
