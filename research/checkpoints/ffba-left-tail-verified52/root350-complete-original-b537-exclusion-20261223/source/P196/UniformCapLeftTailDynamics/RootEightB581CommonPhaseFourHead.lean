import P196.UniformCapLeftTailDynamics.RootEightB581CommonPhaseTwoZeroSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourTenStem
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourFifteenStemSameWord

/-! The common six phase6 cases force one of two SAME phase4 source heads.
All conclusions are conditional on the original whole Q/B/n.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ClosingOpeningSameWordPredecessor
open B581PhaseSixSevenTwelveSeven B581CommonPhaseTwoZeroSameWord
open B581PhaseFourTenStem B581PhaseFourFifteenStem B581PhaseFourFifteenStemSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581CommonPhaseFourHead

def CommonPhaseFourHead (H : List Nat) : Prop :=
  (∃ J, H=10::J ∧ exitCarry J.reverse 1=0) ∨
  (∃ T, H=12::11::T)

theorem common_phase4_head_from_six_cases
    (Q : Nat → List Nat) (B X H : List Nat) (n c : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ5 : Q 5=7::12::7::5::3::X)
    (hQ3 : Q 3=12::12::10::6::4::H)
    (hState : Terminal16State H 4)
    (hData : AlignedPaddedState H (X++[10]) 0 1 1 10 4 1)
    (hImage : exitCarry (aligned H 0 1).reverse 1=0)
    (hMap : paddedScan (aligned H 0 1) 1 1 9 4=X++[10])
    (hSix : PhaseSixSevenTwelveSevenCases (5::3::X) ((Q 7).drop 8) c) :
    CommonPhaseFourHead H := by
  have hTen (Z : List Nat) (hX : X=10::Z) : CommonPhaseFourHead H := by
    obtain ⟨J,hH,hJState,hJData,hJMap⟩ :=
      phase4_state_four_target_ten_cut H (Z++[10]) (by simp) hState
        (by simpa only [hX,List.cons_append] using hData) hImage
        (by simpa only [hX,List.cons_append] using hMap)
    exact Or.inl ⟨J,hH,hJData.source_reverse⟩
  have hFifteen (w : Nat) (T : List Nat) (hw : w=5 ∨ w=7)
      (hX : X=15::9::w::T) : CommonPhaseFourHead H := by
    have hQ5Word : Q 5=7::12::7::5::3::15::9::w::T := by
      simpa only [hX] using hQ5
    obtain ⟨D,hQ3D,hResidual⟩ :=
      (closing_phase4_fifteen_stem_word Q B T n w hWhole hw hQ5Word).2
    have hEq := hQ3.symm.trans hQ3D
    have hD : 4::H=D :=
      (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hEq).2).2).2).2
    rcases hResidual with ⟨_,V,hWord,hVState,hVMap,hVScan⟩ |
      ⟨_,V,hWord,hVState,hVMap,hVScan⟩
    · have hShape : 4::H=4::12::11::10::V := by
        simpa only [List.cons_append,List.nil_append] using hD.trans hWord
      exact Or.inr ⟨10::V,(List.cons.inj hShape).2⟩
    · have hShape : 4::H=4::12::11::11::V := by
        simpa only [List.cons_append,List.nil_append] using hD.trans hWord
      exact Or.inr ⟨11::V,(List.cons.inj hShape).2⟩
  rcases hSix with ⟨_,hCases⟩ | ⟨_,hCases⟩
  · rcases hCases with hCase | hCase | hCase
    · obtain ⟨T,hWord,_,_,_⟩ := hCase
      have h : 5::3::X=5::3::10::9::10::T := by
        simpa only [List.cons_append,List.nil_append] using hWord
      exact hTen (9::10::T) (List.cons.inj (List.cons.inj h).2).2
    · obtain ⟨T,hWord,_,_,_⟩ := hCase
      have h : 5::3::X=5::3::10::9::15::T := by
        simpa only [List.cons_append,List.nil_append] using hWord
      exact hTen (9::15::T) (List.cons.inj (List.cons.inj h).2).2
    · obtain ⟨T,hWord,_,_,_⟩ := hCase
      have h : 5::3::X=5::3::15::9::5::T := by
        simpa only [List.cons_append,List.nil_append] using hWord
      exact hFifteen 5 T (Or.inl rfl) (List.cons.inj (List.cons.inj h).2).2
  · rcases hCases with hCase | hCase | hCase
    · obtain ⟨T,hWord,_,_,_⟩ := hCase
      have h : 5::3::X=5::3::10::9::12::T := by
        simpa only [List.cons_append,List.nil_append] using hWord
      exact hTen (9::12::T) (List.cons.inj (List.cons.inj h).2).2
    · obtain ⟨T,hWord,_,_,_⟩ := hCase
      have h : 5::3::X=5::3::10::9::17::T := by
        simpa only [List.cons_append,List.nil_append] using hWord
      exact hTen (9::17::T) (List.cons.inj (List.cons.inj h).2).2
    · obtain ⟨T,hWord,_,_,_⟩ := hCase
      have h : 5::3::X=5::3::15::9::7::T := by
        simpa only [List.cons_append,List.nil_append] using hWord
      exact hFifteen 7 T (Or.inr rfl) (List.cons.inj (List.cons.inj h).2).2

#print axioms common_phase4_head_from_six_cases
end B581CommonPhaseFourHead
end UniformCapLeftTailDynamics
