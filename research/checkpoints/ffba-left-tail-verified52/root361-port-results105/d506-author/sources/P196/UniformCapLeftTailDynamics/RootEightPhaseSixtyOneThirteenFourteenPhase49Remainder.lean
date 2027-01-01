import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFourteenPhase49Preimage
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyStateThreeRemainder

/-! The same original C14 history retains the complete phase49 prefix,
both original acceptances, and every earlier record while specializing
the state3 remainder theorem. No extra arrival or port premise.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open PhaseSixtyOneThirteenFourteenPhase49Preimage PhaseFiftyStateThreeRemainder
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenFourteenPhase49Remainder

structure ThirteenFourteenPhase49RemainderData
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V : List Nat) : Prop where
  earlier : ThirteenFourteenPhase49PreimageData
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V
  remainder : StateThreeRemainderData V Y.tail

theorem phase49_preimage_remainder_heads
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V : List Nat)
    (h : ThirteenFourteenPhase49PreimageData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V) :
    ThirteenFourteenPhase49RemainderData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V := by
  have hLocal := state_three_remainder_heads V Y.tail
    h.preimage.remainder_bounded h.preimage.remainder_image_bounded
    h.preimage.remainder_nonempty h.preimage.remainder_reverse
    h.preimage.remainder_forward h.preimage.remainder_state
    h.earlier.bounded51_tail h.earlier.nonempty51_tail
    h.earlier.reverse51_tail h.earlier.forward51_tail
    h.earlier.state51_tail h.preimage.remainder_map
  exact ⟨h,hLocal⟩

#print axioms phase49_preimage_remainder_heads
end PhaseSixtyOneThirteenFourteenPhase49Remainder
end UniformCapLeftTailDynamics
