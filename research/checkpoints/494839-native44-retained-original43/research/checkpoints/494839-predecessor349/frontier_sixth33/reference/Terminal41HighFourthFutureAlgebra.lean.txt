import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal41HighFourthFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row42 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 41 [2,4,5,z.val] a.val).take 4
def row43 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 42 (row42 z a) b.val).take 4
def row44 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 43 (row43 z a b) c.val).take 4
def row45 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 44 (row44 z a b c) d.val).take 3

def Port (z a c y x : Nat) : Prop :=
  (z,a,c,y,x)∈[(9,1,0,1,4),(9,1,0,2,6),(9,1,1,2,7),(10,0,0,2,6),(10,0,1,2,7),(11,0,1,4,2),(11,1,0,5,3),(11,1,1,5,4),(12,0,1,6,6),(12,1,0,7,7),(14,1,0,1,4),(14,1,0,2,6),(14,1,1,2,7),(15,1,1,4,2),(16,0,0,5,3),(16,0,1,5,4),(16,1,1,6,6),(17,0,0,7,7)]

private instance (z a c y x : Nat) : Decidable (Port z a c y x) := by
  unfold Port
  infer_instance

private theorem checked : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    (z.val+a.val)/10=1 →
    ((row43 z a b).getD 3 0+c.val)/10=0 →
    (row42 z a).take 3=[4,8,11] →
    (row43 z a b).take 3=[11,12,10] →
    (row44 z a b c).take 3=[3,6,1] →
    (row45 z a b c d).take 2=[9,7] →
    (row45 z a b c d).getD 2 0∈[2,3,4,6,7] →
    Port z.val a.val c.val ((row43 z a b).getD 3 0)
      ((row45 z a b c d).getD 2 0) := by decide +kernel

theorem certificate : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    (z.val+a.val)/10=1 →
    ((row43 z a b).getD 3 0+c.val)/10=0 →
    (row42 z a).take 3=[4,8,11] →
    (row43 z a b).take 3=[11,12,10] →
    (row44 z a b c).take 3=[3,6,1] →
    (row45 z a b c d).take 2=[9,7] →
    (row45 z a b c d).getD 2 0∈[2,3,4,6,7] →
    Port z.val a.val c.val ((row43 z a b).getD 3 0)
      ((row45 z a b c d).getD 2 0) := checked

theorem source_values (z a c y x : Nat) (p : Port z a c y x) :
    z∈[9,10,11,12,14,15,16,17] := by
  simp only [Port,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms certificate
#print axioms source_values
end W20ScalarT240.Terminal41HighFourthFuture
