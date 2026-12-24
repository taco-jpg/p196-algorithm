import P196.NeutralNineCap.TransparentCycle
import Lean.PrivateName

namespace NeutralNineCap.TransparentHead
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
set_option Elab.async false
set_option maxHeartbeats 2000000

macro "existingHighAppendNine" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentFour
    `NeutralNineCap.TransparentFour.high_append_nine))

/-- The complete two-edge interface makes the head at even times nondecreasing.
Equality is possible only at 0 or 9. No coefficient bound is assumed. -/
theorem head_two_edges (a b d : Nat) (A B D : List Nat) (c k : Nat)
    (h₀ : TransparentStep 1 1 c (a::A) (b::B))
    (h₁ : TransparentStep 0 0 k (b::B) (d::D)) :
    a ≤ d ∧ (a=d → a=0 ∨ a=9) := by
  rcases h₀ with ⟨_,hc,_,hh,hs⟩
  rcases h₁ with ⟨_,hk,_,hh',hs'⟩
  have ha : a ≤ 9 := by
    simp only [hiDigits] at hh
    omega
  have hb := congrArg (fun l : List Nat => l.headD 0) hs
  have hb' : b = (a+1)%10+9 := by
    simpa [wireNextRow,loDigits] using hb.symm
  rw [existingHighAppendNine (b::B) k hk] at hs'
  have hd := congrArg (fun l : List Nat => l.headD 0) hs'
  have hd' : d = b%10+(b+(hiDigits B (1-k)).2)%10 := by
    simpa [wireNextRow,loDigits,hiDigits] using hd.symm
  simp only [hiDigits] at hh'
  omega

#print axioms head_two_edges
end NeutralNineCap.TransparentHead
