import P196.UniformCapLeftTailDynamics.RootEightB581CommonCoupledSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourTenStemSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourFifteenStemSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourFifteenSixExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseSixC6SeventeenTenExclusion

/-! The actual c6 branch with original first residual10 has only the ten-v12 arm.
Both other arms are excluded through their SAME maps; the survivor retains
the complete phase4 and phase6 residuals and arbitrary whole-parent n.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ClosingOpeningSameWordPredecessor
open B581CommonCoupledSameWord B581PhaseSixSevenTwelveSeven
open B581PhaseFourTenStem B581PhaseFourTenStemSameWord
open B581PhaseFourFifteenStem B581PhaseFourFifteenStemSameWord
open B581PhaseFourFifteenSixExclusion B581PhaseSixC6SeventeenTenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581CommonC6FirstTenSameWord

def C6PhaseFourSixResidual (Q : Nat → List Nat) (R : List Nat) : Prop :=
  ∃ K V, Q 5=7::12::7::5::3::10::9::12::K ∧
    Q 3=12::12::10::6::4::10::8::11::V ∧
    Terminal16State (K++[10,13]) 3 ∧
    AlignedPaddedState K (10::(R++[4])) 1 1 0 6 2 1 ∧
    paddedScan (aligned K 1 1) 0 0
      (6+exitCarry (aligned K 1 1).reverse 0) 2=10::(R++[4]) ∧
    Terminal16State V 9 ∧ PhaseFourTenStemMap V K 1 3

theorem closing_q7_c6_first_ten_single_arm
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ7Nine : (Q 7).take 9=[8,11,10,7,8,8,1,6,10]) :
    ClosingOpeningWholeState Q B n ∧ B581CommonCoupledResidual Q 6 ∧
      C6PhaseFourSixResidual Q ((Q 7).drop 9) := by
  have hQ7Word : Q 7=[8,11,10,7,8,8,1,6,10]++(Q 7).drop 9 := by
    calc
      Q 7=(Q 7).take 9++(Q 7).drop 9 := (List.take_append_drop 9 (Q 7)).symm
      _ =[8,11,10,7,8,8,1,6,10]++(Q 7).drop 9 :=
        congrArg (fun W : List Nat => W++(Q 7).drop 9) hQ7Nine
  have hQ7Eight : (Q 7).take 8=[8,11,10,7,8,8,1,6] := by
    have hh := congrArg (fun W : List Nat => W.take 8) hQ7Word
    simpa only [List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh
  have hDrop8 : (Q 7).drop 8=10::(Q 7).drop 9 := by
    have hh := congrArg (fun W : List Nat => W.drop 8) hQ7Word
    simpa only [List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hh
  have hOld := closing_q7_eight_eleven_ten_coupled_residual
    Q B n 6 (Or.inr rfl) hWhole hQ7Eight
  obtain ⟨X,D,hQ5,hResidual,hSix,hQ3,hDState,hDMap,hDScan⟩ := hOld.2
  refine ⟨hWhole,hOld.2,?_⟩
  rcases hSix with ⟨hBad,_⟩ | ⟨_,hCases⟩
  · omega
  · rcases hCases with hTwelve | hSeventeen | hFifteen
    · obtain ⟨K,hWord,hKState,hKData,hKScan⟩ := hTwelve
      have hX : X=3::10::9::12::K := by
        have hh : 5::X=5::3::10::9::12::K := by
          simpa only [List.cons_append,List.nil_append] using hWord
        exact (List.cons.inj hh).2
      have hQ5Word : Q 5=7::12::7::5::3::10::9::12::K := by
        simpa only [hX] using hQ5
      obtain ⟨D',hQ3D,hPhase4⟩ :=
        (closing_phase4_ten_stem_word Q B K n 12 hWhole (by decide) hQ5Word).2
      obtain ⟨V,hDWord,hVState,hVMap⟩ :
          ∃ V, D'=[4,10,8,11]++V ∧
            Terminal16State V 9 ∧ PhaseFourTenStemMap V K 1 3 := by
        rcases hPhase4 with ⟨hBad,_⟩ | ⟨hBad,_⟩ |
          ⟨_,V,hDWord,hVState,hVMap⟩ | ⟨hBad,_⟩
        · omega
        · omega
        · exact ⟨V,hDWord,hVState,hVMap⟩
        · omega
      have hQ3Word : Q 3=12::12::10::6::4::10::8::11::V := by
        simpa only [hDWord,List.cons_append,List.nil_append] using hQ3D
      have hKDataFixed : AlignedPaddedState K
          (10::((Q 7).drop 9++[4])) 1 1 0 6 2 1 := by
        simpa only [hDrop8,List.cons_append,Nat.reduceAdd] using hKData
      have hKScanFixed : paddedScan (aligned K 1 1) 0 0
          (6+exitCarry (aligned K 1 1).reverse 0) 2=
          10::((Q 7).drop 9++[4]) := by
        simpa only [hDrop8,List.cons_append] using hKScan
      exact ⟨K,V,hQ5Word,hQ3Word,hKState,hKDataFixed,hKScanFixed,hVState,hVMap⟩
    · obtain ⟨K,hWord,hKState,hKData,hKScan⟩ := hSeventeen
      exact False.elim
        (phase6_c6_ten_seventeen_target_ten_impossible K ((Q 7).drop 9)
          hKState (by simpa only [hDrop8,List.cons_append,Nat.reduceAdd] using hKData))
    · obtain ⟨K,hWord,hKState,hKData,hKScan⟩ := hFifteen
      have hX : X=3::15::9::7::K := by
        have hh : 5::X=5::3::15::9::7::K := by
          simpa only [List.cons_append,List.nil_append] using hWord
        exact (List.cons.inj hh).2
      have hQ5Word : Q 5=7::12::7::5::3::15::9::7::K := by
        simpa only [hX] using hQ5
      obtain ⟨D',hQ3D,hPhase4⟩ :=
        (closing_phase4_fifteen_stem_word Q B K n 7 hWhole (Or.inr rfl) hQ5Word).2
      rcases hPhase4 with ⟨hBad,_⟩ | ⟨_,V,hDWord,hVState,hVData,hVScan⟩
      · omega
      · exact False.elim (phase4_eight_phase6_three_impossible
          V K ((Q 7).drop 8) hVState hVData hVScan hKState hKData hKScan)

#print axioms closing_q7_c6_first_ten_single_arm
end B581CommonC6FirstTenSameWord
end UniformCapLeftTailDynamics
