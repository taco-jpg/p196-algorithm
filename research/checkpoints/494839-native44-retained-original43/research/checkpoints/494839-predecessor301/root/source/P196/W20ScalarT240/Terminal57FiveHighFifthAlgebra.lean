import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal57FiveHighFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Fresh fifth-column transport from the phase57 third-five source.
The four inlets are the independent phase57,58,59,60 cut5 carries. -/
def row58 (w : Nat) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 57 [8,9,5,w,x.val] a.val).take 5
def row59 (w : Nat) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 58 (row58 w x a) b.val).take 5
def row60 (w : Nat) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 w x a b) c.val).take 5
def row61 (w : Nat) (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 w x a b c) d.val).take 4

private def Gate (w A : Nat) (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=A →
  ((row59 w x a b).getD 4 0+c.val)/10=0 →
  ((row60 w x a b c).getD 4 0+d.val)/10=0 →
  c.val=0 ∧ d.val=0 ∧
    row59 w x a b=[15,16,11,9,9] ∧
    row60 w x a b c=[11,14,3,9,9] ∧
    row61 w x a b c d=[7,8,12,18]

private noncomputable instance (w A : Nat) (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate w A x a b c d) := by
  unfold Gate
  infer_instance

private theorem thirteen_gate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate 13 1 x a b c d := by
  decide +kernel

private theorem eighteen_gate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate 18 0 x a b c d := by
  decide +kernel

/-- The two actual cut4-zero equations force the same complete phase61 prefix.
No phase61 suffix carry is introduced or identified with an earlier inlet. -/
theorem fifth_certificate (w : Nat) (x : Fin 19) (a b c d : Fin 2)
    (entry : (w=13 ∧ (x.val+a.val)/10=1) ∨
      (w=18 ∧ (x.val+a.val)/10=0))
    (middle : ((row59 w x a b).getD 4 0+c.val)/10=0)
    (last : ((row60 w x a b c).getD 4 0+d.val)/10=0) :
    c.val=0 ∧ d.val=0 ∧
      row59 w x a b=[15,16,11,9,9] ∧
      row60 w x a b c=[11,14,3,9,9] ∧
      row61 w x a b c d=[7,8,12,18] := by
  rcases entry with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact thirteen_gate x a b c d h middle last
  · exact eighteen_gate x a b c d h middle last

#print axioms fifth_certificate
end W20ScalarT240.Terminal57FiveHighFifth
