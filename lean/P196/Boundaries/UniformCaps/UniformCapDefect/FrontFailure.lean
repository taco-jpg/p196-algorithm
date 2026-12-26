import P196.Boundaries.UniformCaps.UniformCapGluing.Core

/-! A complete original-frame counterexample to extending the zero-front
argument to the nonzero six-cycle. This is an edge, not a returning cap. -/
namespace N76UniformCapDefect
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def firstMismatch (u : Nat) : List Nat → Nat
  | [] => 0
  | a::A => if a=u then firstMismatch u A+1 else 0

/-- Both sources obey the complete phase-zero right-frame acceptance check,
with its actual boundary selectors and required terminal five. -/
theorem phase_zero_gauge_collision :
    Accept (rightFrame (tableFrame 0) 0 2 4) [2,2,2,4] [4,4,4,6] ∧
    Accept (rightFrame (tableFrame 0) 0 2 4) [2,2,11,4] [4,4,4,6] := by
  rw [frame0_eq]
  constructor
  · refine ⟨?_,rfl,rfl,rfl⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨?_,rfl,rfl,rfl⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide

/-- The first unequal cap coefficient retreats from position zero to one
in an actual accepted phase-zero edge. -/
theorem phase_zero_front_retreat :
    Accept (rightFrame (tableFrame 0) 0 2 4) ([2,2]++[11,4]) ([4,4]++[4,6]) ∧
    firstMismatch 2 [11,4]=0 ∧ firstMismatch 4 [4,6]=1 := by
  exact ⟨phase_zero_gauge_collision.2,by decide,by decide⟩

def firstResidueMismatch (u : Nat) : List Nat → Nat
  | [] => 0
  | a::A => if a%9=u%9 then firstResidueMismatch u A+1 else 0

/-- Retaining only coefficient residues modulo nine does not repair the
front argument: an actual neutral column allows that front to retreat. -/
theorem phase_four_residue_front_retreat :
    Accept (rightFrame (tableFrame 4) 1 1 2)
      ([10,10]++[1,9,10]) ([2,2]++[2,11,0]) ∧
    firstResidueMismatch 10 [1,9,10]=1 ∧
    firstResidueMismatch 2 [2,11,0]=2 := by
  rw [frame4_eq]
  refine ⟨⟨?_,rfl,rfl,rfl⟩,by decide,by decide⟩
  intro x hx
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (rfl | rfl) | (rfl | rfl | rfl) <;> decide

#print axioms phase_four_residue_front_retreat
#print axioms phase_zero_gauge_collision
#print axioms phase_zero_front_retreat
end N76UniformCapDefect
