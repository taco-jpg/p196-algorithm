import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDPhaseThirtySevenNoTwelvePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DHeadNineEarlierCoupling
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtySevenNineSourceTwelve

/-! The SAME original D head9 history forces both earlier phase27/29 ports
to zero and retains the complete earlier and later raw cuts.
The branch head9 remains an explicit condition inside the original late
record. No stronger top-level caller or whole-D exclusion is asserted.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse
open B581Row107U9SevenDPhaseThirtySevenNoTwelvePhysical
open B581DHeadNineEarlierCoupling B581DPhaseThirtySevenNineSourceTwelve
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDHeadNineEarlierPhysical

structure U9SevenDHeadNineEarlierCutData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDPhaseThirtySevenNoTwelveCutData Q
  earlier_cut : HeadNineEarlierData
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
  later_cut : HeadNineSourceTwelveData
    ((Q 37).drop 6) ((Q 39).drop 5) ((Q 41).drop 5)
    ((Q 43).drop 4) ((Q 45).drop 4) (((Q 40).drop 4).headD 0)
  phase27_tail_reverse : exitCarry ((Q 27).drop 9).reverse 1=0
  phase29_tail_reverse : exitCarry ((Q 29).drop 9).reverse 1=0
  phase30_image_bounded : bounded (aligned ((Q 29).drop 9) 0 1)
  phase30_image_bit : exitCarry (aligned ((Q 29).drop 9) 0 1).reverse 0≤1
  phase30_following_map :
    paddedScan (aligned ((Q 29).drop 9) 0 1) 1 0
      (6+exitCarry (aligned ((Q 29).drop 9) 0 1).reverse 0) 2=
        ((Q 31).drop 6).tail.tail
  source43_twelve : ((Q 43).drop 4).headD 0=12

structure U9SevenDHeadNineEarlierOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDPhaseThirtySevenNoTwelveOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 37).drop 6).headD 0=9 →
      U9SevenDHeadNineEarlierCutData Q

theorem closing_b581_row107_u9_seven_d_head_nine_earlier_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDHeadNineEarlierOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_phase37_no_twelve_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hEleven hPZero hZOne hNine
  have hCut := hKeep.2.2.late X hThree hEleven hPZero hZOne
  have hEarly := phase37_nine_requires_phase31_second_fifteen
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    hCut.earlier.earlier.refined hCut.tail31_head_lower hCut.tail31_head_upper hNine
  have hLater := phase37_head_nine_source_twelve
    ((Q 37).drop 6) ((Q 39).drop 5) ((Q 41).drop 5)
    ((Q 43).drop 4) ((Q 45).drop 4) (((Q 40).drop 4).headD 0)
    hCut.earlier.complete hNine hCut.earlier.source_nine_excluded
  let s := exitCarry ((Q 27).drop 9).reverse 1
  obtain ⟨v,u,G,hV,hU,hSmall,hUBit,hG,hGBound,hWWord,
    hLow,hHigh,hTail⟩ := hCut.phase30_tail
  have hHeadEquation : 15+2*s+v=15 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hWWord
    simpa only [List.headD_cons,hEarly.tail31_head] using hh.symm
  have hZeros : s=0 ∧ v=0 := by
    constructor <;> omega
  have hSZero : exitCarry ((Q 27).drop 9).reverse 1=0 := hZeros.1
  have hVZero : v=0 := hZeros.2
  have h29Zero : exitCarry ((Q 29).drop 9).reverse 1=0 :=
    hV.symm.trans hVZero
  have hImageBound : bounded (aligned ((Q 29).drop 9) 0 1) := by
    simpa only [hG] using hGBound
  have hImageBit : exitCarry (aligned ((Q 29).drop 9) 0 1).reverse 0≤1 := by
    simpa only [hU,hG] using hUBit
  have hFollowing :
      paddedScan (aligned ((Q 29).drop 9) 0 1) 1 0
        (6+exitCarry (aligned ((Q 29).drop 9) 0 1).reverse 0) 2=
          ((Q 31).drop 6).tail.tail := by
    simpa only [hSZero,hVZero,Nat.mul_zero,Nat.add_zero,hU,hG] using hTail
  exact
    { earlier := hCut
      earlier_cut := hEarly
      later_cut := hLater
      phase27_tail_reverse := hSZero
      phase29_tail_reverse := h29Zero
      phase30_image_bounded := hImageBound
      phase30_image_bit := hImageBit
      phase30_following_map := hFollowing
      source43_twelve := hLater.head43 }

end B581Row107U9SevenDHeadNineEarlierPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDHeadNineEarlierPhysical.closing_b581_row107_u9_seven_d_head_nine_earlier_physical
