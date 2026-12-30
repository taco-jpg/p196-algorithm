import P196.UniformCapLeftTailDynamics.RootEightB537ThirdEightSixFirstCut
import P196.UniformCapLeftTailDynamics.RootEightB537ThirdThirteenCompleteTailCut
import P196.UniformCapLeftTailDynamics.RootEightB537ZeroResidualEightNineExclusion

/-! The raw26 residual8,6 cannot have next phase5 source13 when joined
to the SAME original zero-source phase12/14/16 tail maps.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537Q11ZeroHeadScalar B537Q11ZeroResidualSources B537Q11ZeroResidualTransport
open B537ThirdEightSixFirstCut B537ThirdThirteenCompleteTailCut
open B537ZeroResidualEightNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirdEightSixThirteenExclusion

theorem third_eight_six_thirteen_zero_maps_impossible
    (L T J Z C V E : List Nat)
    (hHeads : B537ZeroResidualHeads Z C V E)
    (hTailMaps : B537ZeroResidualTailMaps Z C V E)
    (hLHead : L.headD 0=13)
    (hL : bounded L)
    (hLImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 1))
    (hLr : exitCarry L.reverse 1=1)
    (hLMarked : Terminal16State (6::(L++[10,13])) 7)
    (hMapL : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=T)
    (hT : bounded T)
    (hTImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 0))
    (hTr : exitCarry T.reverse 0=1)
    (hTTerminal : Terminal16State (T++[10]) 4)
    (hMapT : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) 0 0
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 0).reverse 0) 8=
        J++[16])
    (hJ : bounded J)
    (hJImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned J 1 1))
    (hJr : exitCarry J.reverse 1=0)
    (hJTerminal : Terminal16State (J++[16,16]) 5)
    (hMapJ : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 1) 4=
        Z++[10]) : False := by
  have hBounds : 6≤Z.headD 0 ∧ Z.headD 0≤8 := by
    have hCases := hHeads.2.2.2.2
    rcases hCases with h6 | h7a | h7b | h8a | h8b <;> omega
  have hAppendHead : (Z++[10]).headD 0=Z.headD 0 := by
    cases Z with
    | nil => exact False.elim (hHeads.1 rfl)
    | cons z W => rfl
  have hFirst := third_eight_six_first_cut L T J (Z++[10])
    hL hLImage hLr hLMarked hMapL
    hT hTImage hTr hTTerminal hMapT
    hJ hJImage hJr hJTerminal hMapJ
    (by simpa only [hAppendHead] using hBounds.1)
    (by simpa only [hAppendHead] using hBounds.2)
  obtain ⟨A,D,K,hBranches⟩ := hFirst.2
  rcases hBranches with ⟨hTShape,hJShape,hDr,hHead,hLCases⟩ |
    ⟨hTShape,hJShape,hDr,hKr,hHead,hLCases⟩
  · rcases hLCases with ⟨hLShape,hAr⟩ | ⟨hLShape,hAr⟩
    all_goals
      have hBad := hLHead
      simp only [hLShape,List.headD_cons] at hBad
      omega
  · rcases hLCases with ⟨hLShape,hAr⟩ | ⟨hLShape,hAr⟩
    · obtain ⟨z,W,hZWord⟩ := List.exists_cons_of_ne_nil hHeads.1
      have hz8 : z=8 := by
        simpa only [hZWord,List.cons_append,List.headD_cons] using hHead
      have hZShape : Z=8::W := by simpa only [hz8] using hZWord
      have hWr : exitCarry W.reverse 1=0 := by
        have hCases := hHeads.2.2.2.2
        simp only [hZShape,List.headD_cons,List.tail_cons] at hCases
        rcases hCases with h6 | h7a | h7b | h8a | h8b <;> omega
      have hWPad : exitCarry (W++[10]).reverse 1=0 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hWr
      have hNine := third_thirteen_complete_maps_force_tail_nine A D K (W++[10])
        (by simpa only [hLShape] using hL)
        (by simpa only [hLShape] using hLImage)
        hAr (by simpa only [hLShape] using hFirst.1)
        (by simpa only [hLShape,hTShape] using hMapL)
        (by simpa only [hTShape] using hT)
        (by simpa only [hTShape] using hTImage)
        hDr (by simpa only [hTShape,hJShape] using hMapT)
        (by simpa only [hJShape] using hJ)
        (by simpa only [hJShape] using hJImage)
        hKr (by simpa only [hJShape,hZShape,List.cons_append] using hMapJ) hWPad
      cases W with
      | nil =>
        simp only [List.nil_append,List.headD_cons] at hNine
        omega
      | cons w W0 =>
        have hw9 : w=9 := by
          simpa only [List.cons_append,List.headD_cons] using hNine
        have hNext : Z.take 2=[8,9] := by rw [hZShape,hw9]; rfl
        exact b537_zero_residual_eight_nine_impossible Z C V E hHeads hTailMaps hNext
    · have hBad := hLHead
      simp only [hLShape,List.headD_cons] at hBad
      omega

#print axioms third_eight_six_thirteen_zero_maps_impossible
end B537ThirdEightSixThirteenExclusion
end UniformCapLeftTailDynamics
