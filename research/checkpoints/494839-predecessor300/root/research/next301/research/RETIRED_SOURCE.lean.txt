import P196.W20ScalarT240.Terminal57NineOneAlgebra

namespace W20ScalarT240.Terminal57NineOneDead
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (w : Nat) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 57 [8,9,1,w,x.val] a.val).take 5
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

private theorem three_gate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate 3 1 x a b c d := by decide +kernel
private theorem eight_gate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate 8 0 x a b c d := by decide +kernel

theorem fifth_certificate (w : Nat) (x : Fin 19) (a b c d : Fin 2)
    (entry : (w=3 ∧ (x.val+a.val)/10=1) ∨
      (w=8 ∧ (x.val+a.val)/10=0))
    (middle : ((row59 w x a b).getD 4 0+c.val)/10=0)
    (last : ((row60 w x a b c).getD 4 0+d.val)/10=0) :
    c.val=0 ∧ d.val=0 ∧
      row59 w x a b=[15,16,11,9,9] ∧
      row60 w x a b c=[11,14,3,9,9] ∧
      row61 w x a b c d=[7,8,12,18] := by
  rcases entry with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact three_gate x a b c d h middle last
  · exact eight_gate x a b c d h middle last

def cascade62 (a : Fin 2) : List Nat :=
  (step 61 [7,8,12,18] a.val).take 4
def cascade63 (a b : Fin 2) : List Nat :=
  (step 62 (cascade62 a) b.val).take 4
def cascade64 (a b c : Fin 2) : List Nat :=
  (step 63 (cascade63 a b) c.val).take 3

theorem cascade_certificate : ∀ a b c : Fin 2,
    cascade64 a b c=[15,9,10] := by
  decide +kernel

theorem remaining (w a c v z : Nat)
    (h : Terminal57NineOne.Selection w a c v z)
    (not_bad : ¬ ((w=3 ∧ a=1) ∨ (w=8 ∧ a=0))) :
    w∈[0,1,3,5,7] ∧ (w=3 → a=0) := by
  simp only [Terminal57NineOne.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all

#print axioms fifth_certificate
#print axioms cascade_certificate
#print axioms remaining
end W20ScalarT240.Terminal57NineOneDead
