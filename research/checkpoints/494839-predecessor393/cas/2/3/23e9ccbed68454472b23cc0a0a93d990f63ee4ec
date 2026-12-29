import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal29TripleFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row30 (h : Fin 2) (r : Fin 19) (a : Fin 2) : List Nat :=
  (step 29 [17,16-5*h.val,r.val] a.val).take 3
def row31 (h : Fin 2) (r : Fin 19) (a b : Fin 2) : List Nat :=
  (step 30 (row30 h r a) b.val).take 3
def row32 (h : Fin 2) (r : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 31 (row31 h r a b) c.val).take 3
def row33 (h : Fin 2) (r : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 32 (row32 h r a b c) d.val).take 2

def PairChoice (q33 : List Nat) : Prop :=
  q33=[10,1] ∨ q33=[10,3] ∨ q33=[10,5] ∨ q33=[10,7]

def TailProfile (h r a : Nat) (q31 q32 q33 : List Nat) : Prop :=
  (((r=10*h+2 ∧ a=0) ∨ (r=10*h+6 ∧ a=1)) ∧
    q31=[8,10,9] ∧ q32=[18,1,0] ∧ q33=[10,1]) ∨
  (((r=10*h+2 ∧ a=1) ∨ (r=10*h+7 ∧ a=0)) ∧
    q31=[8,10,10] ∧ q32=[18,1,2] ∧ q33=[10,3]) ∨
  (((r=10*h+3 ∧ a=0) ∨ (r=10*h+7 ∧ a=1)) ∧
    q31=[8,10,11] ∧ q32=[18,1,4] ∧ q33=[10,5]) ∨
  (((r=10*h+3 ∧ a=1) ∨ (r=10*h+8 ∧ a=0)) ∧
    q31=[8,10,12] ∧ q32=[18,1,6] ∧ q33=[10,7])

def RowsProfile (h r a c : Nat) (q30 q31 q32 q33 : List Nat) : Prop :=
  c=1 ∧ q30=[15,13-9*h,(r+1)%10+(r+a)%10] ∧
    TailProfile h r a q31 q32 q33

private instance (q : List Nat) : Decidable (PairChoice q) := by
  unfold PairChoice
  infer_instance
private instance (h r a : Nat) (q31 q32 q33 : List Nat) :
    Decidable (TailProfile h r a q31 q32 q33) := by
  unfold TailProfile
  infer_instance
private instance (h r a c : Nat) (q30 q31 q32 q33 : List Nat) :
    Decidable (RowsProfile h r a c q30 q31 q32 q33) := by
  unfold RowsProfile
  infer_instance

def Gate (h : Fin 2) (r : Fin 19) (a b c d : Fin 2) : Prop :=
  (r.val+a.val)/10=h.val →
  ((row31 h r a b).getD 2 0+c.val)/10=1 →
  PairChoice (row33 h r a b c d) →
  RowsProfile h.val r.val a.val c.val
    (row30 h r a) (row31 h r a b) (row32 h r a b c) (row33 h r a b c d)

private instance (h : Fin 2) (r : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate h r a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ h : Fin 2, ∀ r : Fin 19, ∀ a b c d : Fin 2,
    Gate h r a b c d := by
  decide +kernel

theorem profile_relative_cover (h r a c : Nat) (q30 q31 q32 q33 : List Nat)
    (p : RowsProfile h r a c q30 q31 q32 q33) :
    r=10*h+2 ∨ r=10*h+3 ∨ r=10*h+6 ∨ r=10*h+7 ∨ r=10*h+8 := by
  rcases p.2.2 with p | p | p | p <;> rcases p.1 with p | p <;> omega

#print axioms certificate
#print axioms profile_relative_cover
end W20ScalarT240.Terminal29TripleFuture
