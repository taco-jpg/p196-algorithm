import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreeActualRows
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenHeads

/-! Attach the seventeen necessary earlier prefixes to one actual returning
word family. Both accepted complete phase23--27 and phase27--31 traces
remain first. No phase12 or phase21 head premise is added.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentySixTwentyEightHighThreeActualRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentySixTwentyEightHighThreePhysical

abbrev Phase29HighThreeEarlierRows
    (Q : Nat → List Nat) (R : List Nat) : Prop :=
  PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
  PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
  Q 29=highThreeTargetPrefix++R ∧
  PhaseTwentyFiveHeadState ((Q 25).headD 0)
    (exitCarry (Q 25).tail.reverse 0) ((Q 27).headD 0)
    (exitCarry (Q 27).tail.reverse 1) 10 ∧
  ((exitCarry (Q 28).reverse 1=0 ∧
      (Q 27).take 8∈highThreePredecessorsLow) ∨
   (exitCarry (Q 28).reverse 1=1 ∧
      (Q 27).take 8∈highThreePredecessorsHighAtPhase26One))

theorem returning_phase29_high_three_earlier_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R) :
    Phase29HighThreeEarlierRows Q R := by
  have h23trace := returning_phase23_twenty_seven_prefix Q h (Q 23) rfl
  have h27trace := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  have hStates := phase25_twenty_nine_head_states Q h23trace h27trace
  have hStates10 : PhaseTwentyFiveHeadState ((Q 25).headD 0)
      (exitCarry (Q 25).tail.reverse 0) ((Q 27).headD 0)
      (exitCarry (Q 27).tail.reverse 1) 10 := by
    simpa only [h29,highThreeTargetPrefix,List.cons_append,List.headD_cons]
      using hStates
  have h25 := h 25 (by decide)
  change Accept (leftFrame (tableFrame 25) 0 4 8)
    (Q 25++[4,4]) (Q 26++[8,8]) at h25
  have h26 := h 26 (by decide)
  change Accept (leftFrame (tableFrame 26) 0 8 16)
    (Q 26++[8,8]) (Q 27++[16,16]) at h26
  have h27 := h 27 (by decide)
  change Accept (leftFrame (tableFrame 27) 1 7 14)
    (Q 27++[16,16]) (Q 28++[14,14]) at h27
  have h28 := h 28 (by decide)
  change Accept (leftFrame (tableFrame 28) 1 5 10)
    (Q 28++[14,14]) (Q 29++[10,10]) at h28
  rw [h29] at h28
  have hRows := phase25_to28_frames_high_three_prefix_rows
    (Q 25) (Q 26) (Q 27) (Q 28) R h25 h26 h27 h28
  rcases hRows with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hRows⟩
  exact ⟨h23trace,h27trace,h29,hStates10,hRows⟩

#print axioms returning_phase29_high_three_earlier_rows
end PhaseTwentySixTwentyEightHighThreePhysical
end UniformCapLeftTailDynamics
