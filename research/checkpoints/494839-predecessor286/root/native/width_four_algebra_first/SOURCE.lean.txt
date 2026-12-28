import P196.W20ScalarT240.Terminal49FourthFutureAlgebra

namespace W20ScalarT240.Terminal49WidthFour
open Terminal49FourthFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem boundary_two_rows : ∀ u v : Fin 2, ∀ x : Fin 19,
    (row50 u v x 16 1).getD 3 0=14 →
    (row51 u v x 16 1 1).getD 3 0=10 → x.val=12 ∨ x.val=17 := by
  decide +kernel

theorem fourth_cover_boundary (u v x z : Nat)
    (h : FourthCover u v x 16 1 z) : x≠12 ∧ x≠17 := by
  simp only [FourthCover,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,
    Nat.reduceEqDiff,true_and,false_and,and_false,false_or,or_false] at h
  omega

theorem boundary_four_excluded (u v : Fin 2) (x : Fin 19) (z : Nat)
    (h : FourthCover u.val v.val x.val 16 1 z)
    (q50 : (row50 u v x 16 1).getD 3 0=14)
    (q51 : (row51 u v x 16 1 1).getD 3 0=10) : False := by
  have hne := fourth_cover_boundary u.val v.val x.val z h
  rcases boundary_two_rows u v x q50 q51 with h12 | h17
  · exact hne.1 h12
  · exact hne.2 h17

#print axioms boundary_two_rows
#print axioms fourth_cover_boundary
#print axioms boundary_four_excluded
end W20ScalarT240.Terminal49WidthFour
