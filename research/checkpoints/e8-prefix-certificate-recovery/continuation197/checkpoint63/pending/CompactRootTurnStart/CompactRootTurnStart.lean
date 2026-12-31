import CompactRootPredecessor

/-! The exact original three-Step start obligation isolated from the unaccepted
Turn merge module. The original carries and every scalar argument are retained. -/
namespace Rec0Rotation.CompactRootTurnStart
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

theorem turn_start (f g : Bit) (p0 p1 p2 : Port)
    (x0 x1 x2 x3 : Nat) (hg : p1.hi=g.val)
    (hs : Step 0 p0 x0 x1 ⟨f.val,1,8+f.val⟩ ∧
      Step 1 p1 x1 x2 ⟨1,0,0⟩ ∧ Step 2 p2 x2 x3 ⟨0,1,0⟩) :
    x0=5*g.val+9*f.val ∧ x1=9+5*g.val ∧ x2=9 := by
  rcases hs with ⟨s0,s1,s2⟩
  have hx2 : x2=9 := by
    rcases p2 with ⟨lo,hi,delay⟩
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at s2
    omega
  have hx1 : x1=9+5*g.val := by
    rcases p1 with ⟨lo,hi,delay⟩
    change hi=g.val at hg
    have qa := Nat.mod_add_div (x1+lo) 10
    have qb := Nat.mod_add_div x1 10
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at s1
    omega
  have hx0 : x0=5*g.val+9*f.val := by
    rcases p0 with ⟨lo,hi,delay⟩
    rcases bit_cases f with rfl|rfl <;> rcases bit_cases g with rfl|rfl
    all_goals
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at s0
      omega
  exact ⟨hx0,hx1,hx2⟩

end Rec0Rotation.CompactRootTurnStart
