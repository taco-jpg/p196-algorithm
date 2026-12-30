import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseTwentySevenTerminalFive
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseTwentyEightCarryRelation

/-! Attach the phase26/28 carry relation to the unchanged original
D7 parent. The full earlier phase24/26/28 data, both Q27 cuts, all four
original carries, and the explicit ReturningLeftCap witness remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581U9SevenPhaseTwentySixCut
open B581Row107U9SevenPhaseTwentySevenTerminalFive
open B581U9PhaseTwentyEightCarryRelation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPhaseTwentyEightCarryPhysical

structure U9SevenPhaseTwentyEightCarryOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPhaseTwentySevenTerminalFiveData Q B
  carry_relation :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      let q := exitCarry ((Q 21).drop 11).reverse 1
      let s := exitCarry ((Q 27).drop 9).reverse 1
      let v := exitCarry ((Q 29).drop 9).reverse 1
      (q=0 ∧ v=s) ∨ (q=1 ∧ v+s=1)

theorem closing_b581_row107_u9_seven_phase28_carry_relation
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPhaseTwentyEightCarryOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_phase27_terminal_five
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2, carry_relation := ?_ }⟩
  intro X hThree
  let U := (Q 23).drop 10
  let R := (Q 25).drop 10
  let q := exitCarry ((Q 21).drop 11).reverse 1
  let t := exitCarry U.reverse 1
  let r := exitCarry R.reverse 0
  let u := exitCarry (aligned R 0 0).reverse 0
  let W := (Q 27).drop 9
  let x := (6+4*q+2*t+r+1)%10+(4+(6+4*q+2*t+r+u)/10)
  obtain ⟨S,hQ25,hq,ht,hr,hu,hQ27,hDrop27,hTakeNine,hU,hR,hG,hS,
      hLength24,hLength26,hRState,hURFrame,hURExact,hSState,hRSFrame,hRSExact⟩ :=
    hOld.2.2.earlier.earlier.late X hThree
  obtain ⟨T,hBridge,hQ27Nine,hQ29,hDrop29,hTake29,hW,hImage,hT,
      hLength28,hs,hTState,hWTFrame,hWTExact⟩ :=
    hOld.2.2.earlier.late X hThree
  have hWWord : W=x::S :=
    hBridge.trans (congrArg (fun A : List Nat =>
      (u9SevenPhaseTwentySevenPrefix q t r u).drop 9++A) hDrop27)
  have hWState : Terminal16State (W++[16,16]) 5 :=
    hOld.2.2.source_terminal X hThree
  have hRelation := phase28_terminal_five_phase26_carry_relation
    W S T q t r u x hq ht hr hu rfl hWWord hWState hT hWTFrame hWTExact
  have hTCanonical : T=(Q 29).drop 9 := hDrop29.symm
  exact Eq.mp (congrArg (fun A : List Nat =>
    (q=0 ∧ exitCarry A.reverse 1=exitCarry W.reverse 1) ∨
    (q=1 ∧ exitCarry A.reverse 1+exitCarry W.reverse 1=1)) hTCanonical) hRelation

#print axioms closing_b581_row107_u9_seven_phase28_carry_relation
end B581Row107U9SevenPhaseTwentyEightCarryPhysical
end UniformCapLeftTailDynamics
