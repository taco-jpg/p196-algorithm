import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawTwentySixSixSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawTwentySixLowTen
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightThirteenFiveSameWord

/-! Original raw26 retains only the17/15 Q9 branch.
The eliminated13/5 branch first forces10 using its full phase10 map,
then contradicts the SAME earlier phase8 parent. Complete raw26
exclusion remains open. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor
open B537Q9FourCellRigidity B537Q9RawTwentySixFirstSix
open B537Q9RawTwentySixSixSameWord B537Q9RawTwentySixLowTen
open B537PhaseEightThirteenFiveSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixSeventeenFifteenSameWord

def SeventeenFifteenResidual (X R : List Nat) : Prop :=
  ∃ A, X=15::13::10::12::17::15::A ∧ bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
    exitCarry A.reverse 1=1 ∧ Terminal16State (A++[16,16]) 6 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 1 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=
      3::7::12::(R++[10])

theorem closing_q11_raw_twenty_six_seventeen_fifteen
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,8,13,10,3,7,12]) :
    ClosingOpeningWholeState Q B n ∧
      Q9FourCellResidual (Q 9) ((Q 11).drop 4) 6 ∧
      SixResidual (Q 9) ((Q 11).drop 9) ∧
      SeventeenFifteenResidual (Q 9) ((Q 11).drop 9) := by
  have hOld := closing_q11_raw_twenty_six_first_six Q B n hWhole hPrefix
  have hFour := hOld.2.1
  have hSix := hOld.2.2
  obtain ⟨X,hQ9,hCases⟩ := hOld.2.2
  obtain ⟨A,hA,hAr,hCases⟩ := hCases
  rcases hCases with
    ⟨hLow,hAImage,hATerminal,hAMap⟩ | ⟨hHigh,hAImage,hATerminal,hAMap⟩
  · have hRest : (Q 11).drop 9++[10]≠[] := by
      intro hz
      have hLength := congrArg List.length hz
      simp only [List.length_append,List.length_cons,List.length_nil] at hLength
      omega
    obtain ⟨T,hAT,_,_,_,_,_⟩ :=
      phase10_raw_twenty_six_low_branch_ten A ((Q 11).drop 9++[10])
        hRest hA hAImage hAr hATerminal hAMap
    have hWord : Q 9=15::13::10::12::13::5::10::T := by
      rw [hQ9,hLow,hAT]
    have hPrefix7 : (Q 9).take 7=[15,13,10,12,13,5,10] := by
      rw [hWord]
      rfl
    exact False.elim (closing_q9_thirteen_five_ten_impossible Q B n hWhole hPrefix7)
  · have hWord : Q 9=15::13::10::12::17::15::A := by
      rw [hQ9,hHigh]
    exact ⟨hWhole,hFour,hSix,A,hWord,hA,hAImage,hAr,hATerminal,hAMap⟩

#print axioms closing_q11_raw_twenty_six_seventeen_fifteen
end B537RawTwentySixSeventeenFifteenSameWord
end UniformCapLeftTailDynamics
