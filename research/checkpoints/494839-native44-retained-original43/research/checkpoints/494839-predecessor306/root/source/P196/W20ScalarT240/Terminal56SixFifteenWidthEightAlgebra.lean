import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal56SixFifteenWidthEight
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def high56 (v : Fin 19) : List Nat :=
  (step 55 [7,6,3,5,7,v.val] 1).take 6

def HighExitGate (v : Fin 19) : Prop :=
  v.val≤14 → (v.val+1)/10=1 →
  ((high56 v).getD 5 0=3 ∨ (high56 v).getD 5 0=4 ∨
    (high56 v).getD 5 0=8) → v.val=11

private noncomputable instance (v : Fin 19) : Decidable (HighExitGate v) := by
  unfold HighExitGate
  infer_instance

theorem high_exit_source (v : Fin 19) : HighExitGate v := by
  have closed : ∀ w : Fin 19, HighExitGate w := by decide +kernel
  exact closed v

def LowExitGate (v : Fin 19) : Prop :=
  v.val≤14 → (v.val+0)/10=1 →
  ((step 55 [7,6,3,5,7,v.val,4] 0).take 7).getD 6 0=9

private noncomputable instance (v : Fin 19) : Decidable (LowExitGate v) := by
  unfold LowExitGate
  infer_instance

theorem low_exit_last55 (v : Fin 19) : LowExitGate v := by
  have closed : ∀ w : Fin 19, LowExitGate w := by decide +kernel
  exact closed v

theorem zero_last56 :
    ((step 56 [14,12,6,10,15,3,14] 1).take 6).getD 5 0=8 := by
  rfl

theorem eighty_last56 :
    ((step 56 [14,12,6,10,15,3,2] 0).take 6).getD 5 0=5 := by
  rfl

theorem selected_values (y k a : Nat)
    (p : (y,k,a)∈[(3,0,1),(4,0,0),(8,0,1)]) : y=3 ∨ y=4 ∨ y=8 := by
  simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at p
  rcases p with h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr h.1)

theorem selected_three (y k a : Nat)
    (p : (y,k,a)∈[(3,0,1),(4,0,0),(8,0,1)]) (hy : y=3) : a=1 := by
  simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at p
  rcases p with h | h | h
  · exact h.2.2
  · omega
  · omega

#print axioms high_exit_source
#print axioms low_exit_last55
#print axioms zero_last56
#print axioms eighty_last56
#print axioms selected_values
#print axioms selected_three
end W20ScalarT240.Terminal56SixFifteenWidthEight
