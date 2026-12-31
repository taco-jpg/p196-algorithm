import Lean
import P196.Direct196Overflow.BSixteenEightFourZeroFifth

/-! SOURCE_ONLY_UNCOMPILED.
This checkpoint contains the scalar core of the exact shared-fifth continuation.
The actual-row consumer is being developed separately; no actual exclusion is claimed.
-/
namespace Direct196Overflow.BSixteenEightFourZeroExactFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
macro "acceptedExact16840Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

theorem shared_fifth_scalar_forced
    (v u x y z a0 b0 a1 b1 a2 b2 f g : Nat)
    (lower : 5≤v) (upper : v≤9) (fb : f<2) (gb : g<2)
    (emission : u=v+4+f) (reverse : f=(v+g)/10)
    (c0 : acceptedExact16840Ten[NgCell] u 0 1 x a0 b0)
    (c1 : acceptedExact16840Ten[NgCell] x 1 0 y a1 b1)
    (c2 : acceptedExact16840Ten[NgCell] y 0 0 z a2 b2)
    (last : z≤9) : v=6 ∧ u=10 ∧ f=0 := by
  obtain ⟨uBound,a0Bound,b0Bound,a0Eq,b0Eq,image0⟩ := c0
  obtain ⟨xBound,a1Bound,b1Bound,a1Eq,b1Eq,image1⟩ := c1
  obtain ⟨yBound,a2Bound,b2Bound,a2Eq,b2Eq,image2⟩ := c2
  omega

end Direct196Overflow.BSixteenEightFourZeroExactFifth
#print axioms Direct196Overflow.BSixteenEightFourZeroExactFifth.shared_fifth_scalar_forced
