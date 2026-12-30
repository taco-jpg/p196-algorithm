import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal21TripleFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row22 (C : Fin 2) (r : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5+2*C.val,r.val] a.val).take 3
def row23 (C : Fin 2) (r : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (row22 C r a) b.val).take 3
def row24 (C : Fin 2) (r : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (row23 C r a b) c.val).take 3
def row25 (C : Fin 2) (r : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (row24 C r a b c) d.val).take 2

def Entry (r a : Nat) : Prop :=
  (r=11 ∧ a=0) ∨ (r=13 ∧ a=0) ∨ (r=13 ∧ a=1) ∨
  (r=15 ∧ a=1) ∨ (r=17 ∧ a=1) ∨ (r=18 ∧ a=0)

def RowsProfile (q22 q23 q24 q25 : List Nat) (C r a c d : Nat) : Prop :=
  C=0 ∧ Entry r a ∧ q22=[18,11,2*(r%10)+a] ∧
  ((q23=[16,11,4] ∧ c=0 ∧ q24=[14,3,9] ∧ d=0) ∨
   (q23=[16,11,8] ∧ c=1 ∧ q24=[14,3,18]) ∨
   (q23=[16,11,9] ∧ c=0 ∧ q24=[14,3,9] ∧ d=0)) ∧
  q25=[8,12]

private instance (r a : Nat) : Decidable (Entry r a) := by
  unfold Entry
  infer_instance

private instance (q22 q23 q24 q25 : List Nat) (C r a c d : Nat) :
    Decidable (RowsProfile q22 q23 q24 q25 C r a c d) := by
  unfold RowsProfile
  infer_instance

def Gate (C : Fin 2) (r : Fin 19) (a b c d : Fin 2) : Prop :=
  (r.val+a.val)/10=1 →
  ((row23 C r a b).getD 2 0+c.val)/10=C.val →
  (row25 C r a b c d=[8,12] ∨ row25 C r a b c d=[8,17]) →
  RowsProfile (row22 C r a) (row23 C r a b) (row24 C r a b c)
    (row25 C r a b c d) C.val r.val a.val c.val d.val

private instance (C : Fin 2) (r : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate C r a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ C : Fin 2, ∀ r : Fin 19, ∀ a b c d : Fin 2,
    Gate C r a b c d := by
  decide +kernel

#print axioms certificate
end W20ScalarT240.Terminal21TripleFuture
