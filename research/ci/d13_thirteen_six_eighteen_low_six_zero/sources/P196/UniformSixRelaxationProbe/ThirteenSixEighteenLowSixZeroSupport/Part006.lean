import P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem step_384 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([7] : List Nat) →
    x2.val ∈ ([1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([9,10,12,13] : List Nat) →
    x2.val ∈ ([1,2,3,4,5,6,11,12,13,14,15,16] : List Nat) := by
  decide +kernel

theorem step_385 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 2),
    x0.val ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) →
    x2.val ∈ ([1] : List Nat) →
    ((x0.val+x1.val)%10+(x0.val+x2.val)%10) ∈ ([1,2,3,4,5,6,11,12,13,14,15,16] : List Nat) →
    x0.val ∈ ([10,11,12,15,16,17] : List Nat) := by
  decide +kernel

theorem step_386 : ∀ (x0 : Fin 19) (x1 : Fin 2) (x2 : Fin 19) (x3 : Fin 2),
    x0.val ∈ ([9] : List Nat) →
    x1.val ∈ ([1] : List Nat) →
    x3.val ∈ ([0] : List Nat) →
    ((x0.val+x1.val)%10+(x2.val+x3.val)%10) ∈ ([10,11,12,15,16,17] : List Nat) →
    False := by
  intro x0 x1 x2 x3 h0 h1 h3 h4
  have bound2 : x2.val < 19 := x2.isLt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h3 h4
  rcases h4 with h4 | h4 | h4 | h4 | h4 | h4 <;> omega

#print axioms step_384
#print axioms step_385
#print axioms step_386
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate
