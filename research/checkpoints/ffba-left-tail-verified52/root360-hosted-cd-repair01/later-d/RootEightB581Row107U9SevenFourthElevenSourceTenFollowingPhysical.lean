import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthElevenSourceTenNextPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenTwelveElevenTwelveFollowing

/-! Preserve the entire original D/source10 record and attach its two
correlated phase49 heads to the complete phase50/52 words and maps.
The original caller and nested D7/D/source10 guards are unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenEightLeadingSources
open B581Row107U9SevenFourthElevenZeroOnePhysical
open B581DElevenSourceTenNextHeads
open B581Row107U9SevenFourthElevenSourceTenNextPhysical
open B581U9SevenTwelveElevenTwelveFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenFourthElevenSourceTenFollowingPhysical

structure U9SevenFourthElevenSourceTenFollowingOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenFourthElevenSourceTenNextOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 43).drop 4).headD 0=10 →
      U9SevenFourthElevenZeroOneCutData Q ∧
        DElevenSourceTenNextData ((Q 43).drop 4) ((Q 45).drop 4)
          ((Q 47).drop 3) ((Q 49).drop 3) ∧
        SevenEightLeadingTrace Q ∧ TwelveElevenTwelveTrace Q
  following : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 43).drop 4).headD 0=10 →
      ((((Q 47).drop 3).headD 0=15 →
          ((Q 51).drop 3).headD 0=8 ∨ ((Q 51).drop 3).headD 0=9) ∧
        (((Q 47).drop 3).headD 0=16 →
          (((Q 51).drop 3).headD 0=10 ∨ ((Q 51).drop 3).headD 0=11) ∧
            (Q 53).tail.tail.headD 0=18))

theorem closing_b581_row107_u9_seven_fourth_eleven_source_ten_following_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenFourthElevenSourceTenFollowingOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_fourth_eleven_source_ten_next_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hBoth : ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        ((Q 43).drop 3).headD 0=11 →
        exitCarry ((Q 45).drop 4).reverse 1=0 →
        exitCarry ((Q 47).drop 3).reverse 1=1 →
        ((Q 43).drop 4).headD 0=10 →
        U9SevenFourthElevenZeroOneCutData Q ∧
          DElevenSourceTenNextData ((Q 43).drop 4) ((Q 45).drop 4)
            ((Q 47).drop 3) ((Q 49).drop 3) ∧
          SevenEightLeadingTrace Q ∧ TwelveElevenTwelveTrace Q := by
    intro X hThree hEleven hPZero hZOne hTen
    have hPrior := hKeep.2.2.late X hThree hEleven hPZero hZOne
    have hD := hPrior.1
    have hNext := hPrior.2 hTen
    have hHeads := hKeep.2.2.heads X hThree hEleven hPZero hZOne hTen
    have hHeadCases :
        ((Q 49).drop 3).headD 0=11 ∨ ((Q 49).drop 3).headD 0=12 := by
      rcases hHeads.2 with hFirst|hSecond
      · exact Or.inl hFirst.2
      · exact Or.inr hSecond.2
    have hRem := hKeep.2.2.earlier.earlier.earlier.earlier.remaining X hThree
    have hLeading : SevenEightLeadingTrace Q := hRem.1.1.1.2.1
    have hTwelve : (Q 49).tail.tail.headD 0=12 := by
      have hh := congrArg (fun W : List Nat => W.tail.tail.headD 0) hD.word49
      simpa only [List.cons_append,List.nil_append,List.tail_cons,List.headD_cons]
        using hh
    have hTail : (Q 49).tail.tail.tail=(Q 49).drop 3 := by
      have hh := congrArg (fun W : List Nat => W.tail.tail.tail) hD.word49
      simpa only [List.cons_append,List.nil_append,List.tail_cons] using hh
    have hLo : 11≤(Q 49).tail.tail.tail.headD 0 := by
      rw [hTail]
      rcases hHeadCases with h11|h12 <;> omega
    have hHi : (Q 49).tail.tail.tail.headD 0≤12 := by
      rw [hTail]
      rcases hHeadCases with h11|h12 <;> omega
    have hLater := seven_eight_twelve_eleven_twelve_following
      Q hLeading hTwelve hLo hHi
    exact ⟨hD,hNext,hLater.1,hLater.2⟩
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2
      late := hBoth
      following := ?_ }⟩
  intro X hThree hEleven hPZero hZOne hTen
  have hNew := hBoth X hThree hEleven hPZero hZOne hTen
  obtain ⟨k,b,c,d,a,z,S,G,A,J,C,hCut⟩ := hNew.2.2.2
  have hHeads := hKeep.2.2.heads X hThree hEleven hPZero hZOne hTen
  have hc := hCut.source_bit
  have hACell := hCut.target_cell
  constructor
  · intro hFifteen
    have hH11 : ((Q 49).drop 3).headD 0=11 := by
      rcases hHeads.2 with hFirst|hSecond
      · exact hFirst.2
      · omega
    have hk11 : k=11 := hCut.source_cell.trans hH11
    rcases hCut.head_cases with hFirst|hSecond
    · have ha := hFirst.2.1
      omega
    · omega
  · intro hSixteen
    have hH12 : ((Q 49).drop 3).headD 0=12 := by
      rcases hHeads.2 with hFirst|hSecond
      · omega
      · exact hSecond.2
    have hk12 : k=12 := hCut.source_cell.trans hH12
    rcases hCut.head_cases with hFirst|hSecond
    · omega
    · have ha := hSecond.2.1
      have hz := hSecond.2.2
      refine ⟨?_,?_⟩
      · omega
      · have hh := congrArg (fun W : List Nat => W.tail.tail.headD 0) hCut.word53
        simpa only [hz,List.cons_append,List.nil_append,List.tail_cons,
          List.headD_cons,Nat.reduceAdd] using hh

#print axioms closing_b581_row107_u9_seven_fourth_eleven_source_ten_following_physical
end B581Row107U9SevenFourthElevenSourceTenFollowingPhysical
end UniformCapLeftTailDynamics
