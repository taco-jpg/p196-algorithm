import P196.W20ScalarT240.Terminal49AfterFive

namespace W20ScalarT240.Terminal49LowSix
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row50 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 49 [10,6,6,9,z.val] a.val).take 5
def row51 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 50 (row50 z a) b.val).take 5
def row52 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 51 (row51 z a b) c.val).take 5
def row53 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 52 (row52 z a b c) d.val).take 4

def Selection (third fourth : Nat) : Prop :=
  (third=10 ∧ fourth∈[12,13,14]) ∨
  (third=11 ∧ fourth∈[5,6,7,8,9,10,11,12,13,14,15])

private noncomputable instance (third fourth : Nat) :
    Decidable (Selection third fourth) := by
  unfold Selection
  infer_instance

private def Gate (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=0 →
  (row53 z a b c d).take 2=[12,14] ∧
  Selection ((row53 z a b c d).getD 2 0)
    ((row53 z a b c d).getD 3 0)

private noncomputable instance (z : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate z a b c d) := by
  unfold Gate
  infer_instance

private theorem finite : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    Gate z a b c d := by
  decide +kernel

theorem certificate (z : Fin 19) (a b c d : Fin 2)
    (cut49 : (z.val+a.val)/10=0) :
    z.val≤9 ∧ (row53 z a b c d).take 2=[12,14] ∧
    Selection ((row53 z a b c d).getD 2 0)
      ((row53 z a b c d).getD 3 0) := by
  exact ⟨by omega,finite z a b c d cut49⟩

#print axioms certificate
end W20ScalarT240.Terminal49LowSix
