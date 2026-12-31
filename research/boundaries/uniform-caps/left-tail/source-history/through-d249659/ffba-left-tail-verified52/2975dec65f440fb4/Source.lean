import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDHeadTenPositiveZeroPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseTwentyFourTwentySixZeroPhysical

/-! The SAME original head10/source11 caller has phase27 reverse-inlet1
value0. The generic original phase24/26 obstruction therefore excludes
phase21 reverse-inlet1 value0. The existing full records and every original
guard remain; the two remaining zero/positive rows keep their correlations.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenDHeadTenPositiveZeroPhysical
open B581Row107U9SevenPhaseTwentyEightCarryPhysical
open B581Row107U9SevenPhaseTwentyFourTwentySixZeroPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDHeadTenPhaseTwentyOneOnePhysical

abbrev OriginalHeadTenPositiveCarryRows (Q : Nat → List Nat) : Prop :=
  let W := (Q 31).drop 6
  let V := (Q 33).drop 6
  let P := (Q 35).drop 6
  let Z := (Q 37).drop 6
  (W.tail.headD 0=16 ∧ exitCarry W.tail.tail.reverse 0=0 ∧
    V.tail.headD 0=7 ∧ exitCarry V.tail.tail.reverse 1=0 ∧
    P.tail.headD 0=11 ∧ exitCarry P.tail.tail.reverse 1=1 ∧
    Z.tail.headD 0=8) ∨
  (W.tail.headD 0=16 ∧ exitCarry W.tail.tail.reverse 0=0 ∧
    V.tail.headD 0=7 ∧ exitCarry V.tail.tail.reverse 1=1 ∧
    P.tail.headD 0=12 ∧ exitCarry P.tail.tail.reverse 1=0 ∧
    Z.tail.headD 0=9)

structure U9SevenDHeadTenPhaseTwentyOneOneCutData
    (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDHeadTenPositiveZeroCutData Q
  phase21_zero_impossible : exitCarry ((Q 21).drop 11).reverse 1=0 → False
  phase21_one : exitCarry ((Q 21).drop 11).reverse 1=1
  phase29_one : exitCarry ((Q 29).drop 9).reverse 1=1
  phase31_second : ((Q 31).drop 6).tail.headD 0=16
  zero_positive_rows :
    exitCarry ((Q 37).drop 6).tail.reverse 0=0 →
    exitCarry ((Q 39).drop 5).tail.reverse 1=1 →
    OriginalHeadTenPositiveCarryRows Q

structure U9SevenDHeadTenPhaseTwentyOneOneOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDHeadTenPositiveZeroOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 43).drop 4).headD 0=11 →
      U9SevenDHeadTenPhaseTwentyOneOneCutData Q

theorem closing_b581_row107_u9_seven_d_head_ten_phase21_one_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDHeadTenPhaseTwentyOneOneOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_head_ten_positive_zero_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hCarry : U9SevenPhaseTwentyEightCarryOriginalData Q B :=
    hKeep.2.2.earlier.phase28.earlier
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hSourceEleven
  have hOld := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne hSourceEleven
  have hImpossible : exitCarry ((Q 21).drop 11).reverse 1=0 → False :=
    fun hQZero => original_phase24_phase26_zero_impossible Q B hCarry X hThree
      hQZero hOld.earlier.phase27_reverse_zero
  have hQOne : exitCarry ((Q 21).drop 11).reverse 1=1 := by
    rcases hCarry.carry_relation X hThree with hZero|hOne
    · exact False.elim (hImpossible hZero.1)
    · exact hOne.1
  have hVOne : exitCarry ((Q 29).drop 9).reverse 1=1 :=
    hOld.earlier.phase21_phase29_reverse.symm.trans hQOne
  have hSecond : ((Q 31).drop 6).tail.headD 0=16 := by
    obtain ⟨v,u,G,hV,hU,hVBit,hUBit,hG,hGBound,hWord,hMap⟩ :=
      hOld.earlier.phase30_following
    have hvOne : v=1 := hV.trans hVOne
    have hh := congrArg (fun A : List Nat => A.headD 0) hWord
    simpa only [List.headD_cons,hvOne,Nat.reduceAdd] using hh
  refine {
    earlier := hOld
    phase21_zero_impossible := hImpossible
    phase21_one := hQOne
    phase29_one := hVOne
    phase31_second := hSecond
    zero_positive_rows := ?_ }
  intro hz hu
  have hRows := hOld.earlier.zero_positive_rows hz hu
  rcases hRows with hA|hB|hC
  · exact False.elim (hImpossible hA.1)
  · exact Or.inl hB.2.2
  · exact Or.inr hC.2.2

end B581Row107U9SevenDHeadTenPhaseTwentyOneOnePhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDHeadTenPhaseTwentyOneOnePhysical.closing_b581_row107_u9_seven_d_head_ten_phase21_one_physical
