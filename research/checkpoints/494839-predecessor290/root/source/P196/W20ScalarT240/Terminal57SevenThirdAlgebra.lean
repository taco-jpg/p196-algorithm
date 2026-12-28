import P196.W20ScalarT240.Terminal61TwoAlgebra

namespace W20ScalarT240.Terminal57SevenThird
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 57 [8,7,x.val] a.val).take 3
def row59 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 58 (row58 x a) b.val).take 3
def row60 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 x a b) c.val).take 3
def row61 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 x a b c) d.val).take 2

def Selection (x a b y : Nat) : Prop :=
  (x=0 ∧ a=0 ∧ y=8) ∨
  (x=4 ∧ a=1 ∧ b=0 ∧ y=6) ∨
  (x=4 ∧ a=1 ∧ b=1 ∧ y=8)
private instance (x a b y : Nat) : Decidable (Selection x a b y) := by
  unfold Selection
  infer_instance

def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (row58 x a).getD 0 0=16 →
  (row59 x a b).getD 0 0=15 →
  (row60 x a b c).getD 0 0=11 →
  (row61 x a b c d).getD 0 0=7 →
  (row61 x a b c d).getD 1 0∈[1,4,6,8] →
  Selection x.val a.val b.val ((row61 x a b c d).getD 1 0) ∧
  c.val=1 ∧ (row59 x a b).take 2=[15,12] ∧
  (row60 x a b c).take 2=[11,5] ∧
  (row59 x a b).getD 2 0∈[4,5] ∧
  (row60 x a b c).getD 2 0∈[10,12]
private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate x a b c d := by decide +kernel

theorem certificate (x : Fin 19) (a b c d : Fin 2) : Gate x a b c d :=
  checked x a b c d

theorem selected_values (x a b y : Nat) (h : Selection x a b y) :
    x∈[0,4] ∧ y∈[6,8] := by
  rcases h with ⟨rfl,_,rfl⟩ | ⟨rfl,_,_,rfl⟩ | ⟨rfl,_,_,rfl⟩ <;> decide

#print axioms certificate
#print axioms selected_values
end W20ScalarT240.Terminal57SevenThird
