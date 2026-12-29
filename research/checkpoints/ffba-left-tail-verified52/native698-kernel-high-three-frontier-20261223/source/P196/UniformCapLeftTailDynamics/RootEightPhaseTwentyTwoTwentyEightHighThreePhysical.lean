import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreeRows
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourTwentyEightHighThreePhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyPhysical

/-! Actual same-Q phase22/24 attachment. The complete preceding phase24
record and accepted phase20--23 physical trace remain literal conjuncts.
The two retained low pairs and ten high pairs use the actual Q25/Q27.
No phase21 head, Q12 origin, or replacement-word premise is added.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyPrefix PhaseTwentyFourPrefix PhaseTwentyEightPrefix
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyFourTwentyEightHighThreePhysical
open PhaseTwentyTwoTwentyEightHighThreeRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwoTwentyEightHighThreePhysical

abbrev Phase29HighThreePhase22Rows
    (Q : Nat → List Nat) (R : List Nat) : Prop :=
  Phase29HighThreePhase24Rows Q R ∧
  PhaseTwentyTwentyThreeTrace Q (Q 20) ∧
  ((exitCarry (Q 28).reverse 1=0 ∧
      ((Q 27).take 8,(Q 25).take 8)∈highThreePhase22LowPairs) ∨
   (exitCarry (Q 28).reverse 1=1 ∧
      ((Q 27).take 8,(Q 25).take 8)∈highThreePhase24HighPairs))

theorem returning_phase29_high_three_phase22_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R) :
    Phase29HighThreePhase22Rows Q R := by
  have hParent := returning_phase29_high_three_phase24_rows Q h R h29
  have hEarlier := returning_phase20_twenty_three_prefix Q h (Q 20) rfl
  have hEarlierData := hEarlier
  rcases hEarlierData with ⟨_,_,hW,_,h22word,_,hWr,hGW,h22,_,_⟩
  rcases hParent.1.1 with
    ⟨hP,_,_,hPr,_,h24word,hGP,h24,_,_,_,h26word,_,_,h26,_⟩
  rcases hParent.1.2.1 with ⟨_,_,_,_,h28word,_,h28,_⟩
  have hGWraw : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
    simpa only [h22word] using hGW
  have hGPraw : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) := by
    simpa only [h24word] using hGP
  have h22raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) 0 1
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1).reverse 1) 4=
      10::Q 23 := by
    simpa only [phase22Prefix,paddedScan,h22word] using h22
  have h24raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      Q 25++[4] := by
    simpa only [phase24Prefix,paddedScan,h24word] using h24
  have hX8 : 8≤(Q 25).length := by
    have he28 := congrArg List.length h28
    change (paddedScan (Q 28) 0 1 (7+exitCarry (Q 28).reverse 1) 4).length=
      (Q 29++[10]).length at he28
    rw [padded_scan_length,h28word,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he28
    simp only [h29,highThreeTargetPrefix,List.length_append,
      List.length_cons,List.length_nil] at he28
    have he26 := congrArg List.length h26
    change (paddedScan (Q 26) 0 0 0 8).length=
      (Q 27++[16]).length at he26
    rw [padded_scan_length,h26word,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he26
    simp only [List.length_append,List.length_cons,List.length_nil] at he26
    omega
  have hRows := (complete_phase22_phase24_high_three_prefix_pairs
    (Q 21) (Q 23) (Q 25) (Q 27) (exitCarry (Q 28).reverse 1)
    hW hP hGWraw hGPraw hWr hPr hX8 h22raw h24raw hParent.2).2.2
  exact ⟨hParent,hEarlier,hRows⟩

#print axioms returning_phase29_high_three_phase22_rows
end PhaseTwentyTwoTwentyEightHighThreePhysical
end UniformCapLeftTailDynamics
