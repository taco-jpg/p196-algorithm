import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFourteenPhase49Preimage
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFiftyTwoRightBoundary

/-! The SAME complete C14 history retains both opposite-end restrictions.
The phase49 remainder ends4 or8; its exact phase51 output remainder
ends12 or16. All earlier original maps remain in the input record.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixtyOneThirteenFourteenPhase49Preimage
open PhaseFiftyFiftyTwoRightBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenFourteenRightBoundary

structure ThirteenFourteenRightBoundaryData
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V VP WP : List Nat) :
    Prop where
  earlier : ThirteenFourteenPhase49PreimageData
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V
  phase49_remainder_rows :
    (V=VP++[4] ∧ exitCarry VP 0=0) ∨
    (V=VP++[8] ∧ exitCarry VP 0=1)
  phase51_remainder_rows :
    (Y.tail=WP++[12] ∧ exitCarry WP 1=0) ∨
    (Y.tail=WP++[16] ∧ exitCarry WP 1=1)

theorem fourteen_original_right_boundary
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V : List Nat)
    (h : ThirteenFourteenPhase49PreimageData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V) :
    ∃ VP WP, ThirteenFourteenRightBoundaryData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V VP WP := by
  obtain ⟨VP,hVP⟩ := phase50_terminal_sixteen_source_last_rows V Y.tail
    h.preimage.remainder_bounded h.preimage.remainder_image_bounded
    h.preimage.remainder_nonempty h.preimage.remainder_forward
    h.preimage.remainder_map
  obtain ⟨WP,hWP⟩ := phase52_terminal_ten_source_last_rows Y.tail C2.tail
    ((9+exitCarry (aligned Y.tail 1 1).reverse 1)%10)
    h.earlier.bounded51_tail h.earlier.image51_tail_bounded
    h.earlier.nonempty51_tail h.earlier.forward51_tail h.earlier.residual52
  exact ⟨VP,WP,⟨h,hVP,hWP⟩⟩

#print axioms fourteen_original_right_boundary
end PhaseSixtyOneThirteenFourteenRightBoundary
end UniformCapLeftTailDynamics
