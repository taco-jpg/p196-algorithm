import P196.W20ScalarT240.Terminal61EightElevenFifteenAlgebra
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal61EightElevenFifteenRefined
open ColumnNormalization Terminal76Boundary Terminal61EightElevenFifteen
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem low63 (z : Nat) (hz : z≤1) : (norm [7,14,11,5,9] z).2=0 := by
  have h : z=0 ∨ z=1 := by omega
  rcases h with rfl | rfl <;> decide +kernel

theorem low64_twelve (z : Nat) (hz : z≤1) : (norm [15,9,3,12,9] z).2=1 := by
  have h : z=0 ∨ z=1 := by omega
  rcases h with rfl | rfl <;> decide +kernel

theorem low64_thirteen (z : Nat) (hz : z≤1) : (norm [15,9,3,13,9] z).2=1 := by
  have h : z=0 ∨ z=1 := by omega
  rcases h with rfl | rfl <;> decide +kernel

theorem seven_row63 : ∀ b : Fin 2,
    row63 7 (1 : Fin 2) b=[7,14,11,5,9] := by
  decide +kernel

theorem seven_conditions (x : Nat) (a b c d e : Fin 2)
    (h : Result x a b c d e) (hx : x=7) :
    a.val=1 ∧ c.val=1 ∧ row64 x a b c=[15,9,3,12,9] ∧
    ((d.val=0 ∧ e.val=1 ∧ row65 x a b c d=[5,13,6,2]) ∨
     (d.val=1 ∧ row65 x a b c d=[5,13,6,3])) := by
  unfold Result at h
  rcases h with h | h | h | h | h | h
  · exact h.2
  all_goals omega

theorem seven_three_conditions (x : Nat) (a b c d e : Fin 2)
    (h : Result x a b c d e) (q : row65 x a b c d=[5,13,7,3]) :
    c.val=1 ∧ d.val=0 ∧ row64 x a b c=[15,9,3,13,9] := by
  unfold Result at h
  rcases h with h | h | h | h | h | h
  · rcases h with ⟨_,_,_,_,p | p⟩
    · simp_all
    · simp_all
  · simp_all
  · simp_all
  · exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
  · rcases h with ⟨_,p | p⟩ <;> simp_all
  · simp_all

def RefinedResult (x : Nat) (a b c d e : Fin 2) : Prop :=
  Result x a b c d e ∧
  (x=7 → d.val=1 → e.val=0) ∧
  (row65 x a b c d=[5,13,7,3] → e.val=1)

#print axioms low63
#print axioms low64_twelve
#print axioms low64_thirteen
#print axioms seven_row63
#print axioms seven_conditions
#print axioms seven_three_conditions
end W20ScalarT240.Terminal61EightElevenFifteenRefined
