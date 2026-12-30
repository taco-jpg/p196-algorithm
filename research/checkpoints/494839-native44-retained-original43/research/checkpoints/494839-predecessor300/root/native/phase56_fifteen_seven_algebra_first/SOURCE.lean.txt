import P196.W20ScalarT240.Terminal56FifteenProfileAlgebra
import P196.W20ScalarT240.Terminal56SixProfileAlgebra

namespace W20ScalarT240.Terminal56FifteenSeven
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row57 (w : Nat) (x : Fin 19) (e : Fin 2) : List Nat :=
  (step 56 [14,12,15,w,x.val] e.val).take 4

/-- This projects the accepted four-column inverse without repeating its gate. -/
theorem moving_seven (w d z : Nat)
    (h : Terminal56FifteenProfile.MovingSelection w d z) (hz : z=7) :
    w=1 ∨ w=10 := by
  simp only [Terminal56FifteenProfile.MovingSelection,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

/-- The new fifth source column retains its independent actual cut5. -/
theorem one_upper : ∀ x : Fin 19, ∀ e : Fin 2,
    (row57 1 x e).getD 3 0≤11 := by
  decide +kernel

theorem ten_upper : ∀ x : Fin 19, ∀ e : Fin 2,
    (row57 10 x e).getD 3 0≤10 := by
  decide +kernel

theorem fourth_upper (w : Nat) (x : Fin 19) (e : Fin 2)
    (hw : w=1 ∨ w=10) : (row57 w x e).getD 3 0≤11 := by
  rcases hw with rfl | rfl
  · exact one_upper x e
  · exact Nat.le_trans (ten_upper x e) (by decide : 10≤11)

/-- The old full57 selection is only intersected with the new upper bound. -/
theorem small_of_port (y a : Nat) (h : Terminal56SixProfile.Port y a)
    (hy : y≤11) : y∈[3,4,7,8] ∧ y<10 := by
  simp only [Terminal56SixProfile.Port,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp_all

#print axioms moving_seven
#print axioms one_upper
#print axioms ten_upper
#print axioms fourth_upper
#print axioms small_of_port
end W20ScalarT240.Terminal56FifteenSeven
