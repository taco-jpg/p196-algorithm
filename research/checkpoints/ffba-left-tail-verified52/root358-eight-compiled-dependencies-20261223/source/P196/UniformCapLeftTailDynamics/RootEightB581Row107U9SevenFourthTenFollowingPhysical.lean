import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthTenPositiveNextPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenTwelveFifteenSeventeenFollowing
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenTwelveEighteenFollowing

/-! Original fourth10 following composition. Complete parent records survive.
No new caller guard. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open B581Row107U9SevenAcceptedEightPhysical B581Row107U9SevenFourthCellPhysical
open B581U9SevenFourthNineLateContraction B581U9SevenFourthTenElevenLateContraction
open B581Row107U9SevenFourthTenElevenPhysical
open PhaseFourteenThirtySmallOnePrefixInverse PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open B581Row107U9SevenFourthTenNonzeroPhysical
open B581U9SevenFourthTenPositiveNextScalar
open PhaseSixteenTwentyPaddedTerminalStates
open B581Row107U9SevenFourthTenPositiveNextPhysical
open B581U9SevenTwelveFifteenSeventeenFollowing
open B581U9SevenTwelveEighteenFollowing
namespace B581Row107U9SevenFourthTenFollowingPhysical
abbrev TwelveEighteenFollowingProducer (Q : Nat → List Nat) : Prop :=
  SevenEightLeadingTrace Q ∧
    exitCarry (Q 49).tail.tail.tail.reverse 0=1 ∧
    (Q 50).tail.tail.headD 0=5 ∧
    (Q 51).tail.tail.headD 0=13 ∧
    ((Q 51).tail.tail.tail.headD 0=13 ∨
      (Q 51).tail.tail.tail.headD 0=14) ∧
    exitCarry (Q 51).tail.tail.tail.reverse 1=1 ∧
    (Q 53).tail.tail.headD 0=18

abbrev FourthTenFollowingFacts (Q : Nat → List Nat) : Prop :=
  exitCarry ((Q 49).drop 3).reverse 0=1 ∧
    (Q 50).tail.tail.headD 0=5 ∧
    (Q 51).tail.tail.headD 0=13 ∧
    ((Q 53).tail.tail.headD 0=17 ∨ (Q 53).tail.tail.headD 0=18) ∧
    (((Q 49).drop 3).headD 0=15 → (Q 53).tail.tail.headD 0=17) ∧
    (((Q 49).drop 3).headD 0=17 → (Q 53).tail.tail.headD 0=18) ∧
    (((Q 45).drop 4).headD 0=5 → (Q 53).tail.tail.headD 0=18) ∧
    (((Q 45).drop 4).headD 0=4 →
      exitCarry ((Q 47).drop 3).tail.reverse 1=0 →
      (Q 53).tail.tail.headD 0=17)

structure FourthTenFollowingOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenFourthTenPositiveNextOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=10 →
      U9SevenFourthTenPositiveNextCutData Q ∧ SevenEightLeadingTrace Q ∧
        FourthTenFollowingFacts Q ∧
        (((Q 49).drop 3).headD 0≤17 → TwelveFifteenSeventeenTrace Q) ∧
        (((Q 49).drop 3).headD 0=18 → TwelveEighteenFollowingProducer Q)
theorem closing_b581_row107_u9_seven_fourth_ten_following_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      FourthTenFollowingOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_fourth_ten_positive_next_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hG
  have hCut := hKeep.2.2.late X hThree hG
  have hLeading : SevenEightLeadingTrace Q :=
    (hKeep.2.2.earlier.earlier.remaining X hThree).1.1.1.2.1
  let k := ((Q 49).drop 3).headD 0
  let e := exitCarry ((Q 47).drop 3).tail.reverse 1
  have he : e≤1 := hCut.carry_bounds.2.2.2.2.1
  have hRange : 15≤k ∧ k≤18 := by
    have hCases := hCut.next_cases
    dsimp only [U9SevenFourthTenPositiveNextCases] at hCases
    rcases hCases with h4 | h5
    · rcases h4 with ⟨_,_,_,_,_,_,hh⟩
      change k=15+e at hh
      omega
    · rcases h5 with ⟨_,_,_,_,_,_,hh,_⟩
      change k=17+e at hh
      omega
  have hTwelve : (Q 49).tail.tail.headD 0=12 :=
    congrArg (fun W : List Nat => W.tail.tail.headD 0) hCut.word49
  have hFourth : (Q 49).tail.tail.tail.headD 0=k :=
    congrArg (fun W : List Nat => W.tail.tail.tail.headD 0) hCut.word49
  have hTail : (Q 49).tail.tail.tail=(Q 49).drop 3 :=
    congrArg (fun W : List Nat => W.tail.tail.tail) hCut.word49
  have hSmall : k≤17 → TwelveFifteenSeventeenTrace Q := by
    intro hk
    have hlo : 15≤(Q 49).tail.tail.tail.headD 0 := by
      simpa only [hFourth] using hRange.1
    have hhi : (Q 49).tail.tail.tail.headD 0≤17 := by
      simpa only [hFourth] using hk
    exact (seven_eight_twelve_fifteen_seventeen_following
      Q hLeading hTwelve hlo hhi).2
  have hEighteen : k=18 → TwelveEighteenFollowingProducer Q := by
    intro hk
    exact seven_eight_twelve_eighteen_following Q hLeading hTwelve
      (hFourth.trans hk)
  have hSummary :
      exitCarry ((Q 49).drop 3).reverse 0=1 ∧
      (Q 50).tail.tail.headD 0=5 ∧
      (Q 51).tail.tail.headD 0=13 ∧
      ((Q 53).tail.tail.headD 0=17 ∨ (Q 53).tail.tail.headD 0=18) ∧
      (k=15 → (Q 53).tail.tail.headD 0=17) ∧
      (k=17 → (Q 53).tail.tail.headD 0=18) := by
    by_cases hk : k≤17
    · obtain ⟨k0,b,c,d,a,S,G,A,h49,h50,h51,hK,hB,hACell,
        hSCanonical,hGCanonical,hACanonical,hAligned,hGdef,hS,hGbound,hA,
        hAne,hKlo,hKhi,hc,hd,hCdef,hDdef,hBlinear,hAhead,hAlinear,
        hSourcePort,hImagePort,h50third,h51third,hMap,hState,hReverse,
        hFormula,hCases⟩ := hSmall hk
      have hSource : (Q 49).drop 3=k0::S :=
        congrArg (fun W : List Nat => W.drop 3) h49
      have hPort : exitCarry ((Q 49).drop 3).reverse 0=1 := by
        simpa only [hSource] using hSourcePort
      have hCarry : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1
        (by decide) (fun x hx => hA x (List.mem_reverse.mp hx))
      have hFinal : (Q 53).tail.tail.headD 0=17 ∨
          (Q 53).tail.tail.headD 0=18 := by omega
      have hFifteen : k=15 → (Q 53).tail.tail.headD 0=17 := by
        intro hk15
        have hk0 : k0=15 := hK.trans hk15
        rcases hCases with h15 | h16 | h17
        all_goals omega
      have hSeventeen : k=17 → (Q 53).tail.tail.headD 0=18 := by
        intro hk17
        have hk0 : k0=17 := hK.trans hk17
        rcases hCases with h15 | h16 | h17
        all_goals omega
      exact ⟨hPort,h50third,h51third,hFinal,hFifteen,hSeventeen⟩
    · have hk18 : k=18 := by omega
      obtain ⟨_,hPort,h50,h51,_,_,h53⟩ := hEighteen hk18
      have hActualPort : exitCarry ((Q 49).drop 3).reverse 0=1 := by
        simpa only [hTail] using hPort
      exact ⟨hActualPort,h50,h51,Or.inr h53,by omega,by omega⟩
  obtain ⟨hPort,h50,h51,hFinal,hFifteen,hSeventeen⟩ := hSummary
  have hFive : ((Q 45).drop 4).headD 0=5 →
      (Q 53).tail.tail.headD 0=18 := by
    intro hp
    have hCases := hCut.next_cases
    dsimp only [U9SevenFourthTenPositiveNextCases] at hCases
    have hkCases : k=17 ∨ k=18 := by
      rcases hCases with h4 | h5
      · rcases h4 with ⟨_,hFour,_,_,_,_,_⟩
        omega
      · rcases h5 with ⟨_,_,_,_,_,_,hh,_⟩
        change k=17+e at hh
        omega
    rcases hkCases with hk17 | hk18
    · exact hSeventeen hk17
    · exact (hEighteen hk18).2.2.2.2.2.2
  have hFourZero : ((Q 45).drop 4).headD 0=4 →
      exitCarry ((Q 47).drop 3).tail.reverse 1=0 →
      (Q 53).tail.tail.headD 0=17 := by
    intro hp he0
    have hCases := hCut.next_cases
    dsimp only [U9SevenFourthTenPositiveNextCases] at hCases
    have hk15 : k=15 := by
      rcases hCases with h4 | h5
      · rcases h4 with ⟨_,_,_,_,_,_,hh⟩
        change k=15+e at hh
        have heZero : e=0 := he0
        omega
      · rcases h5 with ⟨_,hFive,_,_,_,_,_,_⟩
        omega
    exact hFifteen hk15
  exact ⟨hCut,hLeading,
    ⟨hPort,h50,h51,hFinal,hFifteen,hSeventeen,hFive,hFourZero⟩,
    hSmall,hEighteen⟩

#print axioms closing_b581_row107_u9_seven_fourth_ten_following_physical
end B581Row107U9SevenFourthTenFollowingPhysical
end UniformCapLeftTailDynamics
