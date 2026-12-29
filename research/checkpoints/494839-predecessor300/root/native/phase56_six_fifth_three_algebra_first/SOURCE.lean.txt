import P196.W20ScalarT240.Terminal56SixIncomingAlgebra

namespace W20ScalarT240.Terminal56SixFifthThree
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem fourth_checked : ∀ i : Fin 2, ∀ z v : Fin 19, ∀ b : Fin 2,
    (step 54 [5,1+9*i.val,z.val,v.val] b.val).take 4=[7,6,3,5] →
    v.val=3 ∨ v.val=12 := by
  decide +kernel

theorem source_fourth (y : Nat) (z v : Fin 19) (b : Fin 2)
    (hy : y=1 ∨ y=10)
    (hout : (step 54 [5,y,z.val,v.val] b.val).take 4=[7,6,3,5]) :
    v.val=3 ∨ v.val=12 := by
  rcases hy with rfl | rfl
  · exact fourth_checked 0 z v b hout
  · exact fourth_checked 1 z v b hout

theorem reflected_lower (v c : Nat) (hv : v=3 ∨ v=12) (hc : c≤1) :
    2≤(v+c)%10 := by
  rcases hv with rfl | rfl <;> omega

theorem fifth_one : ∀ u : Fin 19, ∀ c : Fin 2,
    (u.val+c.val)/10=0 →
    ((step 55 [7,6,3,5,u.val] c.val).take 5).getD 4 0=3 →
    u.val=1 := by
  decide +kernel

theorem selected_fifths (x : Nat) (hx : x∈[3,6,7,12,15,16]) (hthree : x≠3) :
    x∈[6,7,12,15,16] := by
  simpa only [List.mem_cons,hthree,false_or] using hx

#print axioms source_fourth
#print axioms reflected_lower
#print axioms fifth_one
#print axioms selected_fifths
end W20ScalarT240.Terminal56SixFifthThree
