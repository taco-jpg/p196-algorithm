import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal57TwoClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 57 [8,2,10,x.val] a.val).take 4

def row59 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 58 (row58 x a) b.val).take 4

def row60 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 x a b) c.val).take 4

def row61 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 x a b c) d.val).take 3

/-- The two gates are the same actual57/59 cut3s viewed through cut4. -/
theorem certificate : ∀ (x : Fin 19) (a b c d : Fin 2),
    (x.val+a.val)/10=0 →
    ((row59 x a b).getD 3 0+c.val)/10=1 →
    (row61 x a b c d).getD 2 0∈[2,3,4] := by
  decide +kernel

theorem third_upper (x : Fin 19) (a b c d : Fin 2)
    (h57 : (x.val+a.val)/10=0)
    (h59 : ((row59 x a b).getD 3 0+c.val)/10=1) :
    (row61 x a b c d).getD 2 0≤4 := by
  have h := certificate x a b c d h57 h59
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

#print axioms certificate
#print axioms third_upper
end W20ScalarT240.Terminal57TwoClosed
