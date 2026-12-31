import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDCommonPositiveCarryPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDSourceElevenTwelvePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DHighFourteenZeroSixteenExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581DHighFourteenPhaseFortyFourPositive
import P196.UniformCapLeftTailDynamics.RootEightB581DHighFourteenPhaseFortySixFortyEightCut

/-! SAME-original high14 continuation through phases46 and48.
The original caller guards are retained verbatim. The conditional high14 arm
uses the original phase35 second coefficient and its actual following port.
Both complete original producers and the complete high14 record are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseTwentyTwentyFourSixTenSourcePeeling
open B581Row107U9SevenDCommonPositiveCarryPhysical
open B581Row107U9SevenDSourceElevenTwelvePhysical
open B581DHighFourteenCompleteCoupling B581DHighFourteenZeroPhaseFortyTwo
open B581DHighFourteenZeroSixteenExclusion B581DHighFourteenPhaseFortyFourPositive
open B581DHighFourteenPhaseFortySixFortyEightCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDHighFourteenLatePhysical

abbrev OriginalHighFourteenComplete (Q : Nat → List Nat) : Prop :=
  HighFourteenCompleteData
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0)

abbrev OriginalHighFourteenZeroFollowing (Q : Nat → List Nat) : Prop :=
  ZeroFollowingData
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0)

structure U9SevenDHighFourteenLateCutData (Q : Nat → List Nat) : Prop where
  common : U9SevenDCommonPositiveCarryCutData Q
  earlier : U9SevenDSourceElevenTwelveCutData Q
  high : OriginalHighFourteenComplete Q
  zero_complete : exitCarry ((Q 43).drop 4).tail.tail.reverse 0=0 →
    OriginalHighFourteenZeroFollowing Q ∧ FifteenElevenLateData Q
  one_complete : exitCarry ((Q 43).drop 4).tail.tail.reverse 0=1 →
    Terminal16State (((Q 45).drop 4).tail.tail++[16,16]) 0 ∧
      SixteenTwelveLateData Q
  correlated :
    (exitCarry ((Q 43).drop 4).tail.tail.reverse 0=0 ∧ FifteenElevenLateData Q) ∨
    (exitCarry ((Q 43).drop 4).tail.tail.reverse 0=1 ∧ SixteenTwelveLateData Q)

structure U9SevenDHighFourteenLateOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  common : U9SevenDCommonPositiveCarryOriginalData Q B
  earlier : U9SevenDSourceElevenTwelveOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 35).drop 6).tail.headD 0=14 →
      exitCarry ((Q 35).drop 6).tail.tail.reverse 1=1 →
      U9SevenDHighFourteenLateCutData Q

theorem closing_b581_row107_u9_seven_d_high_fourteen_late_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDHighFourteenLateOriginalData Q B := by
  have hCommon := closing_b581_row107_u9_seven_d_common_positive_carry_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hKeep := closing_b581_row107_u9_seven_d_source_eleven_twelve_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { common := hCommon.2.2, earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hFourteen hFollowing
  have hOld := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne
  have hEarly := hCommon.2.2.late X hThree hFourthEleven hPZero hZOne
  let W := (Q 31).drop 6
  let V := (Q 33).drop 6
  let P := (Q 35).drop 6
  let Z := (Q 37).drop 6
  let U := (Q 39).drop 5
  let T := (Q 41).drop 5
  let S := (Q 43).drop 4
  let L := (Q 45).drop 4
  let a := ((Q 40).drop 4).headD 0
  have hHigh : HighFourteenCompleteData W V P Z U T S L a :=
    phase35_fourteen_phase43_twelve_nine W V P Z U T S L a
      hEarly.fifteen_sixteen hOld.complete hFourteen hFollowing
  have hZeroComplete : exitCarry S.tail.tail.reverse 0=0 →
      OriginalHighFourteenZeroFollowing Q ∧ FifteenElevenLateData Q := by
    intro hZero
    obtain ⟨hZeroData,hUZero,hTWord,hImageOne,hLWord,hYZero,hYNonempty,
        hYState,hMap44⟩ :=
      phase43_zero_forces_phase45_fifteen W V P Z U T S L a hHigh hZero
    exact ⟨hZeroData,phase45_eight_fifteen_complete_late
      Q hOld.original_d hLWord hYZero⟩
  have hOneComplete : exitCarry S.tail.tail.reverse 0=1 →
      Terminal16State (L.tail.tail++[16,16]) 0 ∧ SixteenTwelveLateData Q := by
    intro hOne
    obtain ⟨hRetained,hRLower,hRUpper,hImageZero,hLWord,hYState,hYNonempty,
        hYUpper,hYZero,hMap44⟩ :=
      phase43_following_positive_phase45_zero W V P Z U T S L a hHigh hOne
    exact ⟨hYState,phase45_nine_six_complete_late Q hOld.original_d hLWord hYZero⟩
  have hBound : bounded S.tail.tail := fun x hx =>
    hOld.original_d.source_bounded x
      (List.mem_of_mem_tail (List.mem_of_mem_tail hx))
  have hBit : exitCarry S.tail.tail.reverse 0≤1 :=
    exit_bound S.tail.tail.reverse 0 (by decide)
      (fun x hx => hBound x (List.mem_reverse.mp hx))
  have hCases : exitCarry S.tail.tail.reverse 0=0 ∨
      exitCarry S.tail.tail.reverse 0=1 := by omega
  have hCorrelated :
      (exitCarry S.tail.tail.reverse 0=0 ∧ FifteenElevenLateData Q) ∨
      (exitCarry S.tail.tail.reverse 0=1 ∧ SixteenTwelveLateData Q) := by
    rcases hCases with hZero | hOne
    · exact Or.inl ⟨hZero,(hZeroComplete hZero).2⟩
    · exact Or.inr ⟨hOne,(hOneComplete hOne).2⟩
  exact {
    common := hEarly
    earlier := hOld
    high := hHigh
    zero_complete := hZeroComplete
    one_complete := hOneComplete
    correlated := hCorrelated }

end B581Row107U9SevenDHighFourteenLatePhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDHighFourteenLatePhysical.closing_b581_row107_u9_seven_d_high_fourteen_late_physical
