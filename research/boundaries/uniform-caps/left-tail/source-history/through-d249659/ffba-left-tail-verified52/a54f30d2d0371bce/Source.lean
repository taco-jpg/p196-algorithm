import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDEarlierHeadsPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseTwentyEightOneZeroExclusionPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseTwentyFourTwentySixZeroPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyHighSecondCut
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyOneFifteenSixteenCut

/-! Common original D guards force q21=1, s27=0 and v29=1.
The SAME complete phase30 tail producer then gives second31=16.
The existing fifteen/sixteen theorem yields phase37 head9 or10.
No phase43 source11 guard is introduced. Both complete original
producers and the full phase30 and phase32/34/36 results are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse
open B581Row107U9SevenDEarlierHeadsPhysical
open B581Row107U9SevenPhaseTwentyEightOneZeroExclusionPhysical
open B581Row107U9SevenPhaseTwentyFourTwentySixZeroPhysical
open B581DPhaseThirtyHighSecondCut B581DPhaseThirtyOneFifteenSixteenCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDCommonPositiveCarryPhysical

abbrev CommonDPhaseThirtyComplete (Q : Nat → List Nat) : Prop :=
  let T := (Q 29).drop 9
  let W := (Q 31).drop 6
  let s := exitCarry ((Q 27).drop 9).reverse 1
  ∃ v u G, v=exitCarry T.reverse 1 ∧ u=exitCarry G.reverse 0 ∧
    s+v≤1 ∧ u≤1 ∧ G=aligned T 0 1 ∧ bounded G ∧
    W.tail=(15+2*s+v)::W.tail.tail ∧
    15≤W.tail.headD 0 ∧ W.tail.headD 0≤17 ∧
    paddedScan G 1 0 (6+2*s+v+u) 2=W.tail.tail

structure U9SevenDCommonPositiveCarryCutData
    (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDEarlierHeadsCutData Q
  phase30_complete : CommonDPhaseThirtyComplete Q
  phase21_one : exitCarry ((Q 21).drop 11).reverse 1=1
  phase27_zero : exitCarry ((Q 27).drop 9).reverse 1=0
  phase29_one : exitCarry ((Q 29).drop 9).reverse 1=1
  phase31_second : ((Q 31).drop 6).tail.headD 0=16
  word31 : (Q 31).drop 6=11::16::((Q 31).drop 6).tail.tail
  phase30_image_bounded : bounded (aligned ((Q 29).drop 9) 0 1)
  phase30_image_bit : exitCarry (aligned ((Q 29).drop 9) 0 1).reverse 0≤1
  phase30_following_map :
    paddedScan (aligned ((Q 29).drop 9) 0 1) 1 0
      (7+exitCarry (aligned ((Q 29).drop 9) 0 1).reverse 0) 2=
        ((Q 31).drop 6).tail.tail
  fifteen_sixteen : FifteenSixteenSourceData
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
  phase37_cases : ((Q 37).drop 6).headD 0=9 ∨ ((Q 37).drop 6).headD 0=10

structure U9SevenDCommonPositiveCarryOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDEarlierHeadsOriginalData Q B
  phase28 : U9SevenPhaseTwentyEightOneZeroOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      U9SevenDCommonPositiveCarryCutData Q

theorem closing_b581_row107_u9_seven_d_common_positive_carry_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDCommonPositiveCarryOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_earlier_heads_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hPhase28 := closing_b581_row107_u9_seven_phase28_one_zero_exclusion_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2, phase28 := hPhase28.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne
  have hOld := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne
  let T := (Q 29).drop 9
  let W := (Q 31).drop 6
  let s := exitCarry ((Q 27).drop 9).reverse 1
  have hReverse : exitCarry ((8+s)::T).reverse 1=0 :=
    Eq.mp (congrArg (fun A : List Nat => exitCarry A.reverse 1=0)
      hOld.phase30_tail_word) hOld.phase30_tail_reverse
  have hImage : bounded (aligned ((8+s)::T) 0 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded (aligned A 0 1))
      hOld.phase30_tail_word) hOld.phase30_tail_image
  have hMap : paddedScan (aligned ((8+s)::T) 0 1) 0 0
      (8+exitCarry (aligned ((8+s)::T) 0 1).reverse 0) 2=W.tail :=
    Eq.mp (congrArg (fun A : List Nat => paddedScan (aligned A 0 1) 0 0
      (8+exitCarry (aligned A 0 1).reverse 0) 2=W.tail)
      hOld.phase30_tail_word) hOld.phase30_tail_map
  have hComplete := phase30_eight_tail_complete T W.tail s hReverse hImage hMap
  obtain ⟨v,u,G,hV,hU,hSmall,hUBit,hG,hGBound,hWord,hLow,hHigh,hTail⟩ :=
    hComplete
  have hRelation := hPhase28.2.2.earlier.carry_relation X hThree
  have hQOne : exitCarry ((Q 21).drop 11).reverse 1=1 := by
    rcases hRelation with hZero | hOne
    · have hVS : v=s := hV.trans hZero.2
      have hsZero : s=0 := by omega
      exact False.elim (original_phase24_phase26_zero_impossible
        Q B hPhase28.2.2.earlier X hThree hZero.1 hsZero)
    · exact hOne.1
  have hSum : v+s=1 := by
    rcases hRelation with hZero | hOne
    · have hBad : (0 : Nat)=1 := hZero.1.symm.trans hQOne
      omega
    · simpa only [hV] using hOne.2
  have hSZero : s=0 := by
    by_cases hsZero : s=0
    · exact hsZero
    · have hsOne : s=1 := by omega
      have hvZero : v=0 := by omega
      have hActualZero : exitCarry ((Q 29).drop 9).reverse 1=0 :=
        hV.symm.trans hvZero
      exact False.elim (hPhase28.2.2.one_zero_impossible X hThree
        ⟨hsOne,hActualZero⟩)
  have hvOne : v=1 := by omega
  have hVOne : exitCarry ((Q 29).drop 9).reverse 1=1 :=
    hV.symm.trans hvOne
  have hWordSixteen : W.tail=16::W.tail.tail := by
    simpa only [hSZero,hvOne,Nat.mul_zero,Nat.add_zero,Nat.reduceAdd] using hWord
  have hSecond : W.tail.headD 0=16 := by
    simpa only [List.headD_cons] using
      (congrArg (fun A : List Nat => A.headD 0) hWordSixteen)
  have hWord31 : W=11::16::W.tail.tail :=
    hOld.refined.word31.trans (congrArg (fun A : List Nat => 11::A) hWordSixteen)
  have hImageBound : bounded (aligned ((Q 29).drop 9) 0 1) := by
    simpa only [hG] using hGBound
  have hImageBit :
      exitCarry (aligned ((Q 29).drop 9) 0 1).reverse 0≤1 := by
    simpa only [hU,hG] using hUBit
  have hFollowing : paddedScan (aligned ((Q 29).drop 9) 0 1) 1 0
      (7+exitCarry (aligned ((Q 29).drop 9) 0 1).reverse 0) 2=W.tail.tail := by
    simpa only [hSZero,hvOne,Nat.mul_zero,Nat.add_zero,Nat.reduceAdd,hU,hG]
      using hTail
  have hAtMostSixteen : W.tail.headD 0≤16 := by omega
  have hFifteenSixteen := phase31_fifteen_sixteen_phase37_nine_ten
    W ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    hOld.refined hLow hAtMostSixteen
  exact {
    earlier := hOld
    phase30_complete := ⟨v,u,G,hV,hU,hSmall,hUBit,hG,hGBound,hWord,hLow,hHigh,hTail⟩
    phase21_one := hQOne
    phase27_zero := hSZero
    phase29_one := hVOne
    phase31_second := hSecond
    word31 := hWord31
    phase30_image_bounded := hImageBound
    phase30_image_bit := hImageBit
    phase30_following_map := hFollowing
    fifteen_sixteen := hFifteenSixteen
    phase37_cases := hFifteenSixteen.head37_cases }

#print axioms closing_b581_row107_u9_seven_d_common_positive_carry_physical
end B581Row107U9SevenDCommonPositiveCarryPhysical
end UniformCapLeftTailDynamics
