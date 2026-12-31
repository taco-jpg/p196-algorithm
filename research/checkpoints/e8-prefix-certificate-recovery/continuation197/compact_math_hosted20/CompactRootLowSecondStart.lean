import CompactRootPredecessor

/-! The original low-second three-Step start obligation, isolated without
changing its arguments, incoming carries, or proof body. -/
namespace Rec0Rotation.CompactRootLowSecondStart
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem bit_cases (b : Bit) : b=0 ∨ b=1 := by
  have h : b.val=0 ∨ b.val=1 := by have := b.isLt; omega
  rcases h with h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem low_second_start (z : Bit) (p0 p1 p2 : Port)
    (x0 x1 x2 x3 : Nat)
    (hs : Step 0 p0 x0 x1 ⟨z.val,0,5+z.val⟩ ∧
      Step 1 p1 x1 x2 ⟨1,1,0⟩ ∧ Step 2 p2 x2 x3 ⟨1,0,9⟩) :
    x0=9+9*z.val := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases bit_cases z with rfl|rfl
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
    omega

end Rec0Rotation.CompactRootLowSecondStart
