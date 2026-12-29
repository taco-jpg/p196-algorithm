import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourTwentyEightHighThreeRows
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePhysical

/-! Actual same-Q phase24/26/28 attachment. The entire preceding physical
record remains the first conjunct, including both complete accepted traces.
The fourteen paired prefixes use the actual Q25 and Q27; no phase21
head assumption or independent replacement word is introduced.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentySixTwentyEightHighThreePhysical
open PhaseTwentyFourTwentyEightHighThreeRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyFourTwentyEightHighThreePhysical

abbrev Phase29HighThreePhase24Rows
    (Q : Nat → List Nat) (R : List Nat) : Prop :=
  Phase29HighThreeEarlierRows Q R ∧
  ((exitCarry (Q 28).reverse 1=0 ∧
      ((Q 27).take 8,(Q 25).take 8)∈highThreePhase24LowPairs) ∨
   (exitCarry (Q 28).reverse 1=1 ∧
      ((Q 27).take 8,(Q 25).take 8)∈highThreePhase24HighPairs))

theorem returning_phase29_high_three_phase24_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R) :
    Phase29HighThreePhase24Rows Q R := by
  have hParent := returning_phase29_high_three_earlier_rows Q h R h29
  rcases hParent.1 with
    ⟨hP,_,_,hPr,_,h24word,hGP,h24,hX,_,hXr,h26word,hGX,hGXr,h26,_⟩
  rcases hParent.2.1 with ⟨hT,_,_,hTr,h28word,hGT,h28,_⟩
  have hGPraw : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) := by
    simpa only [h24word] using hGP
  have hGXraw : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0) := by
    simpa only [h26word] using hGX
  have hGTraw : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1) := by
    simpa only [h28word] using hGT
  have hGXrraw : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0).reverse 0=1 := by
    simpa only [h26word] using hGXr
  have h24raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      Q 25++[4] := by
    simpa only [phase24Prefix,paddedScan,h24word] using h24
  have h26raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0) 0 0 0 8=
      Q 27++[16] := by
    simpa only [phase26Prefix,paddedScan,h26word] using h26
  have h28raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1) 0 1
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1).reverse 1) 4=
      (highThreeTargetPrefix++R)++[10] := by
    simpa only [phase28Prefix,paddedScan,h28word,h29] using h28
  have hRows := (complete_phase24_to28_high_three_prefix_pairs
    (Q 23) (Q 25) (Q 27) R hP hX hT hGPraw hGXraw hGTraw
    hPr hXr hTr hGXrraw h24raw h26raw h28raw).2.2.2
  refine ⟨hParent,?_⟩
  simpa only [h28word] using hRows

#print axioms returning_phase29_high_three_phase24_rows
end PhaseTwentyFourTwentyEightHighThreePhysical
end UniformCapLeftTailDynamics
