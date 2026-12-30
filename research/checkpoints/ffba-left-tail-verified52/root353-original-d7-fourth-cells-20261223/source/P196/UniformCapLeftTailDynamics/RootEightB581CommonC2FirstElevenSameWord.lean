import P196.UniformCapLeftTailDynamics.RootEightB581CommonCoupledSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581CommonPhaseTwoSourceTwoSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourTenStemSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourFifteenStemSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourSixC2TenFiveFiveTwoExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourSixC2FifteenFiveExclusion

/-! The physical c2 prefix has exactly two remaining phase4/phase6 arms.
The ten-v10 arm requires the original eleventh coefficient6; the fifteen-w5
arm retains both original coefficients2/6. The whole parent, common source-two
data, literal terminal suffixes, and every surviving complete map are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ClosingOpeningSameWordPredecessor
open B581CommonCoupledSameWord B581PhaseSixSevenTwelveSeven
open B581CommonPhaseTwoZeroSameWord B581CommonPhaseTwoSourceTwoSameWord
open B581PhaseFourTenStem B581PhaseFourTenStemSameWord
open B581PhaseFourFifteenStem B581PhaseFourFifteenStemSameWord
open B581PhaseFourSixC2TenFiveFiveTwoExclusion
open B581PhaseFourSixC2FifteenFiveExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581CommonC2FirstElevenSameWord

def C2PhaseFourSixResidual
    (Q : Nat → List Nat) (R : List Nat) (d : Nat) : Prop :=
  (d=6 ∧ ∃ K V,
    Q 5=7::12::7::5::3::10::9::10::K ∧
    Q 3=12::12::10::6::4::10::8::10::V ∧
    Terminal16State (K++[10,13]) 1 ∧
    AlignedPaddedState K (5::5::d::(R++[4])) 1 1 0 2 2 1 ∧
    paddedScan (aligned K 1 1) 0 0
      (2+exitCarry (aligned K 1 1).reverse 0) 2=5::5::d::(R++[4]) ∧
    Terminal16State V 8 ∧ PhaseFourTenStemMap V K 1 1) ∨
  (∃ K V,
    Q 5=7::12::7::5::3::15::9::5::K ∧
    Q 3=12::12::10::6::4::12::11::10::V ∧
    Terminal16State (K++[10,13]) 1 ∧
    AlignedPaddedState K (5::5::d::(R++[4])) 0 1 0 2 2 0 ∧
    paddedScan (aligned K 0 1) 1 0
      (1+exitCarry (aligned K 0 1).reverse 0) 2=5::5::d::(R++[4]) ∧
    Terminal16State V 7 ∧
    AlignedPaddedState V (K++[10]) 1 1 1 1 4 0 ∧
    paddedScan (aligned V 1 1) 0 1
      (1+exitCarry (aligned V 1 1).reverse 1) 4=K++[10])

theorem closing_q7_c2_first_eleven_cases
    (Q : Nat → List Nat) (B : List Nat) (n d : Nat)
    (hd : d=2 ∨ d=6)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ7Eleven : (Q 7).take 11=[8,11,10,7,8,8,1,2,5,5,d]) :
    ClosingOpeningWholeState Q B n ∧
      B581CommonCoupledResidual Q 2 ∧
      B581CommonPhaseTwoZeroResidual Q 2 ∧
      B581CommonPhaseTwoSourceTwoResidual Q 2 ∧
      C2PhaseFourSixResidual Q ((Q 7).drop 11) d := by
  have hQ7Word : Q 7=[8,11,10,7,8,8,1,2,5,5,d]++(Q 7).drop 11 := by
    calc
      Q 7=(Q 7).take 11++(Q 7).drop 11 := (List.take_append_drop 11 (Q 7)).symm
      _ =[8,11,10,7,8,8,1,2,5,5,d]++(Q 7).drop 11 :=
        congrArg (fun W : List Nat => W++(Q 7).drop 11) hQ7Eleven
  have hQ7Eight : (Q 7).take 8=[8,11,10,7,8,8,1,2] := by
    have hh := congrArg (fun W : List Nat => W.take 8) hQ7Word
    simpa only [List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh
  have hDrop8 : (Q 7).drop 8=5::5::d::(Q 7).drop 11 := by
    have hh := congrArg (fun W : List Nat => W.drop 8) hQ7Word
    simpa only [List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hh
  have hOld := closing_q7_eight_eleven_ten_coupled_residual
    Q B n 2 (Or.inl rfl) hWhole hQ7Eight
  have hSourceTwo := closing_q7_common_phase2_source_two
    Q B n 2 (Or.inl rfl) hWhole hQ7Eight
  obtain ⟨X,D,hQ5,hResidual,hSix,hQ3,hDState,hDMap,hDScan⟩ := hOld.2
  refine ⟨hWhole,hOld.2,hSourceTwo.2.1,hSourceTwo.2.2,?_⟩
  rcases hSix with ⟨_,hCases⟩ | ⟨hBad,_⟩
  · rcases hCases with hTen | hFifteen | hFifteenStem
    · obtain ⟨K,hWord,hKState,hKData,hKScan⟩ := hTen
      have hX : X=3::10::9::10::K := by
        have hh : 5::X=5::3::10::9::10::K := by
          simpa only [List.cons_append,List.nil_append] using hWord
        exact (List.cons.inj hh).2
      have hQ5Word : Q 5=7::12::7::5::3::10::9::10::K := by
        simpa only [hX] using hQ5
      obtain ⟨D',hQ3D,hPhase4⟩ :=
        (closing_phase4_ten_stem_word Q B K n 10 hWhole (by decide) hQ5Word).2
      obtain ⟨V,hDWord,hVState,hVMap⟩ :
          ∃ V, D'=[4,10,8,10]++V ∧
            Terminal16State V 8 ∧ PhaseFourTenStemMap V K 1 1 := by
        rcases hPhase4 with ⟨_,V,hDWord,hVState,hVMap⟩ |
          ⟨hBad,_⟩ | ⟨hBad,_⟩ | ⟨hBad,_⟩
        · exact ⟨V,hDWord,hVState,hVMap⟩
        · omega
        · omega
        · omega
      have hQ3Word : Q 3=12::12::10::6::4::10::8::10::V := by
        simpa only [hDWord,List.cons_append,List.nil_append] using hQ3D
      have hKDataFixed : AlignedPaddedState K
          (5::5::d::((Q 7).drop 11++[4])) 1 1 0 2 2 1 := by
        simpa only [hDrop8,List.cons_append,Nat.reduceAdd] using hKData
      have hKScanFixed : paddedScan (aligned K 1 1) 0 0
          (2+exitCarry (aligned K 1 1).reverse 0) 2=
          5::5::d::((Q 7).drop 11++[4]) := by
        simpa only [hDrop8,List.cons_append] using hKScan
      rcases hd with hdTwo | hdSix
      · exact False.elim (phase4_phase6_c2_ten_five_five_two_impossible
          V K ((Q 7).drop 11) hVState hVMap.1 hVMap.2 hKState
          (by simpa only [hdTwo] using hKDataFixed))
      · exact Or.inl ⟨hdSix,K,V,hQ5Word,hQ3Word,hKState,
          hKDataFixed,hKScanFixed,hVState,hVMap⟩
    · obtain ⟨K,hWord,hKState,hKData,hKScan⟩ := hFifteen
      have hX : X=3::10::9::15::K := by
        have hh : 5::X=5::3::10::9::15::K := by
          simpa only [List.cons_append,List.nil_append] using hWord
        exact (List.cons.inj hh).2
      have hQ5Word : Q 5=7::12::7::5::3::10::9::15::K := by
        simpa only [hX] using hQ5
      obtain ⟨D',hQ3D,hPhase4⟩ :=
        (closing_phase4_ten_stem_word Q B K n 15 hWhole (by decide) hQ5Word).2
      obtain ⟨V,hDWord,hVState,hVMap⟩ :
          ∃ V, D'=[4,10,9,2]++V ∧
            Terminal16State (2::V) 3 ∧ PhaseFourTenStemMap V K 0 6 := by
        rcases hPhase4 with ⟨hBad,_⟩ | ⟨_,V,hDWord,hVState,hVMap⟩ |
          ⟨hBad,_⟩ | ⟨hBad,_⟩
        · omega
        · exact ⟨V,hDWord,hVState,hVMap⟩
        · omega
        · omega
      exact False.elim (phase4_phase6_c2_fifteen_first_five_impossible
        V K (5::d::(Q 7).drop 11) hVState hVMap.1 hVMap.2 hKState
        (by simpa only [hDrop8,List.cons_append,Nat.reduceAdd] using hKData)
        (by simpa only [hDrop8,List.cons_append] using hKScan))
    · obtain ⟨K,hWord,hKState,hKData,hKScan⟩ := hFifteenStem
      have hX : X=3::15::9::5::K := by
        have hh : 5::X=5::3::15::9::5::K := by
          simpa only [List.cons_append,List.nil_append] using hWord
        exact (List.cons.inj hh).2
      have hQ5Word : Q 5=7::12::7::5::3::15::9::5::K := by
        simpa only [hX] using hQ5
      obtain ⟨D',hQ3D,hPhase4⟩ :=
        (closing_phase4_fifteen_stem_word Q B K n 5 hWhole (Or.inl rfl) hQ5Word).2
      obtain ⟨V,hDWord,hVState,hVData,hVScan⟩ :
          ∃ V, D'=[4,12,11,10]++V ∧ Terminal16State V 7 ∧
            AlignedPaddedState V (K++[10]) 1 1 1 1 4 0 ∧
            paddedScan (aligned V 1 1) 0 1
              (1+exitCarry (aligned V 1 1).reverse 1) 4=K++[10] := by
        rcases hPhase4 with ⟨_,V,hDWord,hVState,hVData,hVScan⟩ | ⟨hBad,_⟩
        · exact ⟨V,hDWord,hVState,hVData,hVScan⟩
        · omega
      have hQ3Word : Q 3=12::12::10::6::4::12::11::10::V := by
        simpa only [hDWord,List.cons_append,List.nil_append] using hQ3D
      have hKDataFixed : AlignedPaddedState K
          (5::5::d::((Q 7).drop 11++[4])) 0 1 0 2 2 0 := by
        simpa only [hDrop8,List.cons_append,Nat.reduceAdd] using hKData
      have hKScanFixed : paddedScan (aligned K 0 1) 1 0
          (1+exitCarry (aligned K 0 1).reverse 0) 2=
          5::5::d::((Q 7).drop 11++[4]) := by
        simpa only [hDrop8,List.cons_append] using hKScan
      exact Or.inr ⟨K,V,hQ5Word,hQ3Word,hKState,hKDataFixed,hKScanFixed,
        hVState,hVData,hVScan⟩
  · omega

#print axioms closing_q7_c2_first_eleven_cases
end B581CommonC2FirstElevenSameWord
end UniformCapLeftTailDynamics
