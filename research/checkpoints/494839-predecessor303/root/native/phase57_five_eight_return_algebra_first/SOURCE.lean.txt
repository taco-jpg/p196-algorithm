import P196.W20ScalarT240.Terminal57FiveHighFifthAlgebra

namespace W20ScalarT240.Terminal57FiveEightReturn
open Terminal57FiveHighFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The four new cut5 inlets remain independent. The later fourth cover is
an explicit premise; the actual adapter supplies it on the same phase61 row. -/
def Profile (w x a b c : Nat) (q58 q59 q60 q61 : List Nat) : Prop :=
  w=10 ∧ x=14 ∧ a=0 ∧ b=1 ∧
  q58=[16,18,11,1,9] ∧ q59=[15,16,11,3,11] ∧
  q60=[11,14,3,8,2+c] ∧ q61=[7,8,11,10+c]

private def Gate (w A : Nat) (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=A →
  ((row59 w x a b).getD 4 0+c.val)/10=1 →
  (row61 w x a b c d).getD 3 0∈[10,11,14,15] →
  Profile w x.val a.val b.val c.val
    (row58 w x a) (row59 w x a b) (row60 w x a b c) (row61 w x a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (w A : Nat) (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate w A x a b c d) := by
  unfold Gate Profile
  infer_instance

private theorem ten_gate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate 10 1 x a b c d := by
  decide +kernel

private theorem fifteen_gate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate 15 0 x a b c d := by
  decide +kernel

theorem certificate (w : Nat) (x : Fin 19) (a b c d : Fin 2)
    (entry : (w=10 ∧ (x.val+a.val)/10=1) ∨
      (w=15 ∧ (x.val+a.val)/10=0))
    (middle : ((row59 w x a b).getD 4 0+c.val)/10=1)
    (later : (row61 w x a b c d).getD 3 0∈[10,11,14,15]) :
    Profile w x.val a.val b.val c.val
      (row58 w x a) (row59 w x a b) (row60 w x a b c) (row61 w x a b c d) := by
  rcases entry with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact ten_gate x a b c d h middle later
  · exact fifteen_gate x a b c d h middle later

theorem source_values (w x a b c : Nat) (q58 q59 q60 q61 : List Nat)
    (h : Profile w x a b c q58 q59 q60 q61) :
    w=10 ∧ x=14 ∧ a=0 ∧ b=1 := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

#print axioms certificate
#print axioms source_values
end W20ScalarT240.Terminal57FiveEightReturn
