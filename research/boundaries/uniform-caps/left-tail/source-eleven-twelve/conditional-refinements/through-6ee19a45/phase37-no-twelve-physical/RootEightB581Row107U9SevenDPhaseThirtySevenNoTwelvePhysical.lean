import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDSourceElevenTwelvePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyHighSecondCut
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtySevenNoTwelve

/-! The SAME original D history excludes phase37 residual head12.
The complete source11/12 original record and complete phase30 tail
refinement are retained. This does not exclude phase43 source12.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse
open B581Row107U9SevenDSourceElevenTwelvePhysical
open B581DPhaseThirtyHighSecondCut B581DPhaseThirtySevenNoTwelve
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDPhaseThirtySevenNoTwelvePhysical

abbrev OriginalPhaseThirtyHighSecondData (Q : Nat → List Nat) : Prop :=
  let T := (Q 29).drop 9
  let W := ((Q 31).drop 6).tail
  let s := exitCarry ((Q 27).drop 9).reverse 1
  ∃ v u G, v=exitCarry T.reverse 1 ∧ u=exitCarry G.reverse 0 ∧
    s+v≤1 ∧ u≤1 ∧ G=aligned T 0 1 ∧ bounded G ∧
    W=(15+2*s+v)::W.tail ∧
    15≤W.headD 0 ∧ W.headD 0≤17 ∧
    paddedScan G 1 0 (6+2*s+v+u) 2=W.tail

structure U9SevenDPhaseThirtySevenNoTwelveCutData
    (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDSourceElevenTwelveCutData Q
  phase30_tail : OriginalPhaseThirtyHighSecondData Q
  tail31_head_lower : 15≤((Q 31).drop 6).tail.headD 0
  tail31_head_upper : ((Q 31).drop 6).tail.headD 0≤17
  head37_upper : ((Q 37).drop 6).headD 0≤11
  head37_not_twelve : ((Q 37).drop 6).headD 0≠12
  head35_twelve_requires_head37_eleven :
    ((Q 35).drop 6).headD 0=12 → ((Q 37).drop 6).headD 0=11

structure U9SevenDPhaseThirtySevenNoTwelveOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDSourceElevenTwelveOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      U9SevenDPhaseThirtySevenNoTwelveCutData Q

theorem closing_b581_row107_u9_seven_d_phase37_no_twelve_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDPhaseThirtySevenNoTwelveOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_source_eleven_twelve_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hEleven hPZero hZOne
  have hCut := hKeep.2.2.late X hThree hEleven hPZero hZOne
  have hHeads := hCut.earlier
  let A := (Q 29).drop 8
  let T := (Q 29).drop 9
  let W := ((Q 31).drop 6).tail
  let s := exitCarry ((Q 27).drop 9).reverse 1
  have hAWord : A=(8+s)::T := hHeads.phase30_tail_word
  have hSource : exitCarry ((8+s)::T).reverse 1=0 :=
    Eq.mp (congrArg (fun L : List Nat => exitCarry L.reverse 1=0) hAWord)
      hHeads.phase30_tail_reverse
  have hImage : bounded (aligned ((8+s)::T) 0 1) :=
    Eq.mp (congrArg (fun L : List Nat => bounded (aligned L 0 1)) hAWord)
      hHeads.phase30_tail_image
  have hMap : paddedScan (aligned ((8+s)::T) 0 1) 0 0
      (8+exitCarry (aligned ((8+s)::T) 0 1).reverse 0) 2=W := by
    exact Eq.mp (congrArg (fun L : List Nat =>
      paddedScan (aligned L 0 1) 0 0
        (8+exitCarry (aligned L 0 1).reverse 0) 2=W) hAWord)
      hHeads.phase30_tail_map
  have hRaw := phase30_eight_tail_complete T W s hSource hImage hMap
  have hFull : OriginalPhaseThirtyHighSecondData Q := hRaw
  obtain ⟨v,u,G,hV,hU,hSmall,hUBit,hGWord,hGBound,hWWord,
    hLow,hHigh,hTail⟩ := hRaw
  have hResult := phase37_head_at_most_eleven
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    hHeads.refined hLow hHigh
  have hNotTwelve : ((Q 37).drop 6).headD 0≠12 := by
    intro hTwelve
    have hBad : (12 : Nat)≤11 :=
      Eq.mp (congrArg (fun n : Nat => n≤11) hTwelve) hResult.1
    exact (by decide : ¬((12 : Nat)≤11)) hBad
  exact
    { earlier := hCut
      phase30_tail := hFull
      tail31_head_lower := hLow
      tail31_head_upper := hHigh
      head37_upper := hResult.1
      head37_not_twelve := hNotTwelve
      head35_twelve_requires_head37_eleven := hResult.2 }

end B581Row107U9SevenDPhaseThirtySevenNoTwelvePhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDPhaseThirtySevenNoTwelvePhysical.closing_b581_row107_u9_seven_d_phase37_no_twelve_physical
