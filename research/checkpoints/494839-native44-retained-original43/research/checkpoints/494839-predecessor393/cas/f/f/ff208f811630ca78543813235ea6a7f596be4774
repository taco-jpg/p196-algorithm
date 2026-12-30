import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal73PairFrom72
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row73 (z : Fin 19) (d : Fin 2) : List Nat :=
  (step 72 [7,13,z.val] d.val).take 2
def row74 (z : Fin 19) (d a : Fin 2) : List Nat :=
  (step 73 (row73 z d) a.val).take 2
def row75 (z : Fin 19) (d a b : Fin 2) : List Nat :=
  (step 74 (row74 z d a) b.val).take 2
def row76 (z : Fin 19) (d a b c : Fin 2) : List Nat :=
  (step 75 (row75 z d a b) c.val).take 2
def row77 (z : Fin 19) (d a b c e : Fin 2) : List Nat :=
  (step 76 (row76 z d a b c) e.val).take 1

def Profile (a c : Nat) (q73 q74 q75 q76 q77 : List Nat) : Prop :=
  q73=[11,12] ∧ q74=[4,6] ∧ q75=[10,10] ∧
  q76=[1,2] ∧ q77=[3] ∧ a=1 ∧ c=1

private instance (a c : Nat) (q73 q74 q75 q76 q77 : List Nat) :
    Decidable (Profile a c q73 q74 q75 q76 q77) := by
  unfold Profile
  infer_instance

private def Gate (z : Fin 19) (d a b c e : Fin 2) : Prop :=
  (row74 z d a).getD 0 0=4 →
  (row75 z d a b).getD 0 0=10 →
  (row76 z d a b c).getD 0 0=1 →
  (row77 z d a b c e).getD 0 0=3 →
  Profile a.val c.val (row73 z d) (row74 z d a)
    (row75 z d a b) (row76 z d a b c) (row77 z d a b c e)

private noncomputable instance (z : Fin 19) (d a b c e : Fin 2) :
    Decidable (Gate z d a b c e) := by
  unfold Gate
  infer_instance

private theorem checked_zero : ∀ z : Fin 19, ∀ a b c e : Fin 2,
    Gate z 0 a b c e := by
  decide +kernel

private theorem checked_one : ∀ z : Fin 19, ∀ a b c e : Fin 2,
    Gate z 1 a b c e := by
  decide +kernel

/-- Only the established72 pair, its next actual coefficient, and the
four later heads are consumed. All five suffix bits remain distinct. -/
theorem certificate (z : Fin 19) (d a b c e : Fin 2)
    (h74 : (row74 z d a).getD 0 0=4)
    (h75 : (row75 z d a b).getD 0 0=10)
    (h76 : (row76 z d a b c).getD 0 0=1)
    (h77 : (row77 z d a b c e).getD 0 0=3) :
    Profile a.val c.val (row73 z d) (row74 z d a)
      (row75 z d a b) (row76 z d a b c) (row77 z d a b c e) := by
  have hd : d.val=0 ∨ d.val=1 := by have h := d.isLt; omega
  rcases hd with hd | hd
  · have eqd : d=(0 : Fin 2) := Fin.ext hd
    subst d
    exact checked_zero z a b c e h74 h75 h76 h77
  · have eqd : d=(1 : Fin 2) := Fin.ext hd
    subst d
    exact checked_one z a b c e h74 h75 h76 h77

#print axioms certificate
end W20ScalarT240.Terminal73PairFrom72
