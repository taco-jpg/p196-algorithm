import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenLateTwentyEightPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwentySixPrependTerminalFive

/-! Strengthen the SAME physical Q27 cut9 using the retained phase26
one-cell remainder and the existing cut9/cut10 bridge. No leading
phase26 cell or phase29 classifier is replayed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenLateTwentyEightPhysical B581U9SevenPhaseTwentySixCut
open B581PhaseTwentySixPrependTerminalFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPhaseTwentySevenTerminalFive

structure U9SevenPhaseTwentySevenTerminalFiveData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenLateTwentyEightOriginalData Q B
  source_terminal :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      Terminal16State (((Q 27).drop 9)++[16,16]) 5

theorem closing_b581_row107_u9_seven_phase27_terminal_five
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPhaseTwentySevenTerminalFiveData Q B := by
  have hOld := closing_b581_row107_u9_seven_late_twenty_eight_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,{ earlier := hOld.2.2, source_terminal := ?_ }⟩
  intro X hThree
  let U := (Q 23).drop 10
  let R := (Q 25).drop 10
  let q := exitCarry ((Q 21).drop 11).reverse 1
  let t := exitCarry U.reverse 1
  let r := exitCarry R.reverse 0
  let u := exitCarry (aligned R 0 0).reverse 0
  let d := 6+4*q+2*t+r
  let x := (d+1)%10+(4+(d+u)/10)
  obtain ⟨S,hQ25,hq,ht,hr,hu,hQ27,hDrop27,hTakeNine,hU,hR,hG,hS,
      hLength24,hLength26,hRState,hURFrame,hURExact,hSState,hRSFrame,hRSExact⟩ :=
    hOld.2.2.earlier.late X hThree
  have hqBit : q≤1 := hq
  have htBit : t≤1 := ht
  have hrBit : r≤1 := hr
  have hd : d≤18 := by
    dsimp only [d]
    omega
  have hLift := phase26_prepend_terminal_five (aligned R 0 0) S d hd hG hRSExact
  obtain ⟨T,hBridge,hRest⟩ := hOld.2.2.late X hThree
  have hWord : (Q 27).drop 9=x::S :=
    hBridge.trans (congrArg (fun A : List Nat =>
      (u9SevenPhaseTwentySevenPrefix q t r u).drop 9++A) hDrop27)
  exact Eq.mp (congrArg (fun A : List Nat =>
    Terminal16State (A++[16,16]) 5) hWord.symm) hLift

#print axioms closing_b581_row107_u9_seven_phase27_terminal_five
end B581Row107U9SevenPhaseTwentySevenTerminalFive
end UniformCapLeftTailDynamics
