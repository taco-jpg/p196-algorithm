import P196.W20ScalarT240.Terminal57FiveHighMiddleAlgebra

namespace W20ScalarT240.Terminal57FiveThirteenFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem selected_sixteen (v c z : Nat)
    (h : Terminal57FiveHighMiddle.Selection v c z 16) :
    v=13 ∧ c=1 ∧ z=12 := by
  simp only [Terminal57FiveHighMiddle.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  omega

theorem thirteen_one_rows (d : Fin 2) :
    Terminal57FiveHighMiddle.row60 (13 : Fin 19) (1 : Fin 2)=[11,14,3,18,7] ∧
    Terminal57FiveHighMiddle.row61 (13 : Fin 19) (1 : Fin 2) d=[7,8,12,16] := by
  have checked : ∀ d : Fin 2,
      Terminal57FiveHighMiddle.row60 (13 : Fin 19) (1 : Fin 2)=[11,14,3,18,7] ∧
      Terminal57FiveHighMiddle.row61 (13 : Fin 19) (1 : Fin 2) d=[7,8,12,16] := by
    decide +kernel
  exact checked d

theorem source60_fifth_lower (u : Fin 19) (a : Fin 2) :
    7≤((step 60 [11,14,3,18,7,u.val] a.val).take 5).getD 4 0 := by
  have checked : ∀ u : Fin 19, ∀ a : Fin 2,
      7≤((step 60 [11,14,3,18,7,u.val] a.val).take 5).getD 4 0 := by
    decide +kernel
  exact checked u a

theorem selected_thirteen (c z r : Nat)
    (h : Terminal57FiveHighMiddle.Selection 13 c z r) :
    z=12 ∧ ((c=0 ∧ r=15) ∨ (c=1 ∧ r=16)) := by
  simp only [Terminal57FiveHighMiddle.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  omega

theorem thirteen_zero_row (d : Fin 2) :
    Terminal57FiveHighMiddle.row61 (13 : Fin 19) (0 : Fin 2) d=[7,8,12,15] := by
  have checked : ∀ d : Fin 2,
      Terminal57FiveHighMiddle.row61 (13 : Fin 19) (0 : Fin 2) d=[7,8,12,15] := by
    decide +kernel
  exact checked d

#print axioms selected_sixteen
#print axioms thirteen_one_rows
#print axioms source60_fifth_lower
#print axioms selected_thirteen
#print axioms thirteen_zero_row
end W20ScalarT240.Terminal57FiveThirteenFuture
