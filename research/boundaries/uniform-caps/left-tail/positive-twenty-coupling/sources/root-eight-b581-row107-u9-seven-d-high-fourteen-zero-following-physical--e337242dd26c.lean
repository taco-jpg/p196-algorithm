import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDHighFourteenFollowingPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581TwelveTwelvePositiveFollowingExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581DHighElevenFollowingFiftyTwoCut

/-! SAME-original high14: the complete phase54 record excludes the positive
following branch. The complete prior high14/phase50--52 records remain retained,
and the surviving zero branch has the exact phase53 prefix [9,5,17,16].
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyThreeThreeSixtySources
open B581Row107U9SevenDHighFourteenFollowingPhysical
open B581TwelveTwelvePositiveFollowingExclusion
open B581DHighElevenFollowingFiftyTwoCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDHighFourteenZeroFollowingPhysical

structure U9SevenDHighFourteenZeroFollowingCutData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDHighFourteenFollowingCutData Q
  sixty : ThreeSixtySourceTrace Q
  following_zero : exitCarry ((Q 43).drop 4).tail.tail.reverse 0=0
  zero_fiftytwo : ZeroHighFiftyTwoTrace Q

structure U9SevenDHighFourteenZeroFollowingOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDHighFourteenFollowingOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 35).drop 6).tail.headD 0=14 →
      exitCarry ((Q 35).drop 6).tail.tail.reverse 1=1 →
      U9SevenDHighFourteenZeroFollowingCutData Q

theorem closing_b581_row107_u9_seven_d_high_fourteen_zero_following_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDHighFourteenZeroFollowingOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_high_fourteen_following_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hFourteen hFollowing
  have hPrior := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne
    hFourteen hFollowing
  have hRemaining := hKeep.2.2.original_d.earlier.earlier.remaining X hThree
  have hRefined := hRemaining.1.1.1.1.1.1.2
  have hSixty : ThreeSixtySourceTrace Q := hRefined.2.2
  have hZero : exitCarry ((Q 43).drop 4).tail.tail.reverse 0=0 := by
    rcases hPrior.earlier.correlated with hZero | hOne
    · exact hZero.1
    · have hFourth : ((Q 49).drop 3).headD 0=12 := by
        simpa only [List.headD_cons] using
          congrArg (fun A : List Nat => A.headD 0) hOne.2.word49
      have hDrop : (Q 49).drop 4=((Q 49).drop 3).tail := by
        have hx := congrArg (fun A : List Nat => A.drop 4) hOne.2.earlier.word49
        rw [hOne.2.word49] at hx
        simp only [List.cons_append,List.nil_append,
          List.drop_succ_cons,List.drop_zero] at hx
        have ht := congrArg List.tail hOne.2.word49
        simp only [List.tail_cons] at ht
        exact hx.trans ht.symm
      have hPositive : exitCarry ((Q 49).drop 4).reverse 0=1 :=
        (congrArg (fun A : List Nat => exitCarry A.reverse 0) hDrop).trans
          hOne.2.tail49_reverse
      exact False.elim (twelve_twelve_positive_following_impossible Q
        hPrior.following hSixty hFourth hPositive)
  exact {
    earlier := hPrior
    sixty := hSixty
    following_zero := hZero
    zero_fiftytwo := phase49_eleven_full_following_sixteen
      Q (hPrior.earlier.zero_complete hZero).2 hPrior.following }

end B581Row107U9SevenDHighFourteenZeroFollowingPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDHighFourteenZeroFollowingPhysical.closing_b581_row107_u9_seven_d_high_fourteen_zero_following_physical
