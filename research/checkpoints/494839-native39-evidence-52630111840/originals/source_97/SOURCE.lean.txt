import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal60SixNineClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row61 (r : Fin 19) (s : Fin 2) : List Nat :=
  (step 60 [11,14,10,7,16,9,r.val] s.val).take 6
def row62 (r : Fin 19) (s a : Fin 2) : List Nat :=
  (step 61 (row61 r s) a.val).take 6
def row63 (r : Fin 19) (s a b : Fin 2) : List Nat :=
  (step 62 (row62 r s a) b.val).take 6

/-- New three-edge same-row implication. The two zero quotients
force sixth61=9 and the next actual sixth63=13. -/
private theorem checked : ∀ r : Fin 19, ∀ s a b : Fin 2,
    (r.val+s.val)/10=0 →
    (row61 r s).take 5=[7,6,8,14,6] ∧
    ((((row61 r s).getD 5 0)+a.val)/10=0 →
      (row63 r s a b).getD 5 0=13) := by
  decide +kernel

theorem source61 (r : Fin 19) (s : Fin 2)
    (first : (r.val+s.val)/10=0) :
    (row61 r s).take 5=[7,6,8,14,6] :=
  (checked r s 0 0 first).1

theorem forced63 (r : Fin 19) (s a b : Fin 2)
    (first : (r.val+s.val)/10=0)
    (second : ((row61 r s).getD 5 0+a.val)/10=0) :
    (row63 r s a b).getD 5 0=13 :=
  (checked r s a b first).2 second

#print axioms source61
#print axioms forced63
end W20ScalarT240.Terminal60SixNineClosed
