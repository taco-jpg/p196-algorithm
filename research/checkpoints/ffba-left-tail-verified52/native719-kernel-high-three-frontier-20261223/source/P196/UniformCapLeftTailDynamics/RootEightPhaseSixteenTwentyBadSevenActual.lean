import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineteenHeadSamePredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyBadSevenPrefix

/-! The whole previous actual head7 return is retained literally.
The same existing phase15 witness supplies the complete earlier maps.
No extra physical premise or finite-prefix certificate is introduced.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseSixteenPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyTwentyFourHighSevenActual
open PhaseFifteenNineteenHeadSamePredecessor PhaseSixteenTwentyBadSevenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixteenTwentyBadSevenActual

abbrev HighSevenFullReturn (Q : Nat → List Nat) (R : List Nat) : Prop :=
    HighSevenWholeParent Q R ∧
      Q 29=highThreeTargetPrefix++R ∧ (Q 23).headD 0=7 ∧
      ∃ d V, (d=5 ∨ d=7) ∧ Q 25=[7,12,12,9,d]++V ∧
        exitCarry (Q 19).reverse 0=1 ∧
        exitCarry (Q 21).reverse 1=0 ∧
        exitCarry (Q 23).reverse 1=0 ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0) 0 0
          (exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0).reverse 0) 8=
          Q 21++[16]) ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) 0 1
          (4+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1).reverse 1) 4=
          10::Q 23) ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
          (1+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
          ([7,12,12,9,d]++V)++[4]) ∧
        (Q 23).take 2=[7,3] ∧ (Q 21).take 3=[7,10,10]


theorem returning_head_seven_bad21_prefix_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    HighSevenFullReturn Q R ∧
      ∀ a : Nat, (a=9 ∨ a=10) →
        (Q 21).take 8≠[7,10,10,12,7,7,7,a] := by
  have hOld : HighSevenFullReturn Q R :=
    returning_high_three_head_seven_prefixes Q h R h29 h7
  have hEarly := hOld.1.1.1
  obtain ⟨B,hTrace,h19⟩ := hEarly.1.2
  have hSame := phase15_head13_same_phase16_phase18_sources Q B hTrace h19
  rcases hSame with
    ⟨_,_,_,_,_,_,_,_,hBimage,_,h17,hE,h18bound,_,h18word,_,_,_,hEheads,_,_,_,_,h18⟩
  have hEimage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) := by
    simpa only [h18word] using h18bound
  have h16 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=
      Q 17 := by
    simpa only [phase16Prefix,paddedScan] using h17.symm
  have hEarlier := hEarly.2.1.2.1
  have hSimage := hEarlier.1
  have hS : bounded (Q 19) := by
    have hStep := h 19 (by decide)
    have hBound := hStep.1
    intro x hx
    exact hBound x (List.mem_append_left _ hx)
  obtain ⟨d,V,hd,h25,hSr,hAr,hPr,h20,h22,h24,hP2,hA3⟩ := hOld.2.2.2
  refine ⟨hOld,?_⟩
  intro a ha
  exact complete_phase16_phase18_phase20_bad21_take_impossible
    B (Q 17) (Q 19) (Q 21) a ha hBimage hE hEimage hS hSimage
    hEheads h19 hSr h16 h18 h20

#print axioms returning_head_seven_bad21_prefix_exclusion
end PhaseSixteenTwentyBadSevenActual
end UniformCapLeftTailDynamics
