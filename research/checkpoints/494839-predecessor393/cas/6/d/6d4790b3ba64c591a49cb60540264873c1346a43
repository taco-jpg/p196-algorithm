import P196.W20ScalarT240.Terminal56SixFourHigh59Algebra

namespace W20ScalarT240.Terminal56SixFifteenFourClosed
open Terminal56SixFourHigh59
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def Small57Gate (u : Fin 19) (f h : Fin 2) : Prop :=
  (u.val+f.val)/10=0 →
  (row57six u f h).getD 5 0≤9 →
  u.val≤6

private noncomputable instance (u : Fin 19) (f h : Fin 2) :
    Decidable (Small57Gate u f h) := by
  unfold Small57Gate
  infer_instance

private theorem small57_checked : ∀ u : Fin 19, ∀ f h : Fin 2,
    Small57Gate u f h := by
  decide +kernel

theorem seventh_upper_of_small57 (u : Fin 19) (f h : Fin 2)
    (cut55 : (u.val+f.val)/10=0)
    (small57 : (row57six u f h).getD 5 0≤9) : u.val≤6 :=
  small57_checked u f h cut55 small57

theorem selected_not_four (y k a : Nat)
    (selected : (y,k,a)∈[(3,0,1),(4,0,0),(8,0,1)])
    (hn : y≠4) : (y=3 ∨ y=8) ∧ k=0 ∧ a=1 := by
  simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at selected
  rcases selected with selected | selected | selected <;> omega

#print axioms seventh_upper_of_small57
#print axioms selected_not_four
end W20ScalarT240.Terminal56SixFifteenFourClosed
