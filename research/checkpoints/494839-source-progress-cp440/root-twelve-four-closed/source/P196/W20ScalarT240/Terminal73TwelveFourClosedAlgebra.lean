import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal73TwelveFourClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row74 (a : Fin 2) : List Nat :=
  (step 73 [11,12,12,4,0] a.val).take 5
def row75 (a b : Fin 2) : List Nat :=
  (step 74 (row74 a) b.val).take 5
def row76 (a b c : Fin 2) : List Nat :=
  (step 75 (row75 a b) c.val).take 5
def row77 (a b c d : Fin 2) : List Nat :=
  (step 76 (row76 a b c) d.val).take 4
def row78 (a b c d e : Fin 2) : List Nat :=
  (step 77 (row77 a b c d) e.val).take 4
def row79 (a b c d e f : Fin 2) : List Nat :=
  (step 78 (row78 a b c d e) f.val).take 4
def row80 (a b c d e f g : Fin 2) : List Nat :=
  (step 79 (row79 a b c d e f) g.val).take 4

/-- Each quotient uses its own actual row and its distinct next-depth inlet. -/
def Gate (a b c d e f g : Fin 2) : Prop :=
  (0+a.val)/10=0 ∧
  ((row74 a).getD 4 0+b.val)/10=0 ∧
  ((row75 a b).getD 4 0+c.val)/10=0 ∧
  ((row76 a b c).getD 4 0+d.val)/10=1 ∧
  ((row77 a b c d).getD 3 0+e.val)/10=0 ∧
  ((row79 a b c d e f).getD 3 0+g.val)/10=1 ∧
  (row75 a b).take 4=[10,10,11,14] ∧
  (row76 a b c).take 4=[1,2,4,9] ∧
  (row77 a b c d).take 3=[3,6,14] ∧
  (row78 a b c d e).take 3=[7,13,8] ∧
  (row79 a b c d e f).take 3=[8,11,12] ∧
  (row80 a b c d e f g).take 3=[17,3,6] ∧
  (row80 a b c d e f g).getD 3 0∈[0,1,2,10,11]

private noncomputable instance (a b c d e f g : Fin 2) :
    Decidable (Gate a b c d e f g → False) := by
  unfold Gate
  infer_instance

/-- Fresh128-cell fifth-column implication; no prior finite certificate is rerun. -/
theorem fifth_zero_closed : ∀ a b c d e f g : Fin 2,
    Gate a b c d e f g → False := by
  decide +kernel

#print axioms fifth_zero_closed
end W20ScalarT240.Terminal73TwelveFourClosed
