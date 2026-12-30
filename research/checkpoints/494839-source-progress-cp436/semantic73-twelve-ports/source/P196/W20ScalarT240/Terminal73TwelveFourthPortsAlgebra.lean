import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal73TwelveFourthPorts
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row74 (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 73 [11,12,12,w.val] a.val).take 4
def row75 (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 74 (row74 w a) b.val).take 4
def row76 (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 75 (row75 w a b) c.val).take 4
def row77 (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 76 (row76 w a b c) d.val).take 3
def row78 (w : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 77 (row77 w a b c d) e.val).take 3
def row79 (w : Fin 19) (a b c d e f : Fin 2) : List Nat :=
  (step 78 (row78 w a b c d e) f.val).take 3
def row80 (w : Fin 19) (a b c d e f g : Fin 2) : List Nat :=
  (step 79 (row79 w a b c d e f) g.val).take 3

def SourcePort (w a b : Nat) : Prop :=
  ((w=4 ∨ w=9) ∧ a=0 ∧ b=0) ∨ (w=8 ∧ a=1)

def ForwardPort (w : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  SourcePort w.val a.val b.val ∧
  row75 w a b=[10,10,11,14] ∧ row76 w a b c=[1,2,4,9] ∧
  c.val=0 ∧ e.val=0 ∧ g.val=d.val ∧
  row77 w a b c d=[3,6,13+d.val] ∧
  row78 w a b c d e=[7,13,6+2*d.val] ∧
  row79 w a b c d e f=[8,11,10+2*d.val] ∧
  row80 w a b c d e f g=[17,3,1+5*d.val]

def Gate (w : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  ((row75 w a b).getD 2 0+((row75 w a b).getD 3 0+c.val)/10)/10=1 ∧
  ((row80 w a b c d e f g).take 2=[17,3] ∨
    (row80 w a b c d e f g).take 2=[17,12]) ∧
  (row80 w a b c d e f g).getD 2 0∈[1,6,10,15]

private noncomputable instance (w : Fin 19) (a b c d e f g : Fin 2) :
    Decidable (Gate w a b c d e f g → ForwardPort w a b c d e f g) := by
  unfold Gate ForwardPort SourcePort
  infer_instance

-- Fresh third73twelve fourth-column scope:19 × 128 cells.
private theorem twelve_cells : ∀ w : Fin 19, ∀ a b c d e f g : Fin 2,
    Gate w a b c d e f g → ForwardPort w a b c d e f g := by
  decide +kernel

theorem certificate (w : Fin 19) (a b c d e f g : Fin 2)
    (gate : Gate w a b c d e f g) : ForwardPort w a b c d e f g :=
  twelve_cells w a b c d e f g gate

theorem low75_one (l : Nat) (hl : l≤1) :
    (norm [10,10,11,14] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem low76_zero (l : Nat) (hl : l≤1) :
    (norm [1,2,4,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

-- Local negative control for the withdrawn head78-only proposal.
-- This is a finite prefix identity, never a caps witness.
theorem head_only_control :
    (row78 (4 : Fin 19) 0 0 0 0 0).getD 0 0=7 := by
  decide +kernel

-- Explicit omitted high-cut branch: local gates, never a caps witness.
theorem high_cut_control :
    Gate (4 : Fin 19) 0 0 0 1 0 0 1 ∧
    row80 (4 : Fin 19) 0 0 0 1 0 0 1=[17,3,6] := by
  unfold Gate
  decide +kernel

#print axioms certificate
#print axioms low75_one
#print axioms low76_zero
#print axioms head_only_control
#print axioms high_cut_control
end W20ScalarT240.Terminal73TwelveFourthPorts
