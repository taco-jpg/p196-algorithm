import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal69TenFourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row70 (z : Nat) (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 69 [12,10,z,w.val] a.val).take 4
def row71 (z : Nat) (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 70 (row70 z w a) b.val).take 4
def row72 (z : Nat) (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 71 (row71 z w a b) c.val).take 4
def row73 (z : Nat) (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 72 (row72 z w a b c) d.val).take 3

/-- Correlation between the actual source fourth cell and destination third cell. -/
def Selected (z w y : Nat) : Prop :=
  (z=3 ∧ (
    (w=2 ∧ y∈[11,12,13]) ∨
    (w=3 ∧ y∈[14,15,16]) ∨
    (w=4 ∧ y∈[11,12,13,14]) ∨
    (w=6 ∧ y∈[11]) ∨
    (w=7 ∧ y∈[12,13,14,15]) ∨
    (w=8 ∧ y∈[16]) ∨
    (w=9 ∧ y∈[11,12]))) ∨
  (z=5 ∧ (
    (w=9 ∧ y∈[12,13,14,15]) ∨
    (w=10 ∧ y∈[14,15,16]) ∨
    (w=11 ∧ y∈[11,12]) ∨
    (w=12 ∧ y∈[13,14,15,16]) ∨
    (w=14 ∧ y∈[12,13,14,15]) ∨
    (w=15 ∧ y∈[16]) ∨
    (w=16 ∧ y∈[11,12,13,14]) ∨
    (w=17 ∧ y∈[15,16]))) ∨
  (z=7 ∧ (
    (w=12 ∧ y∈[11,12,13]) ∨
    (w=13 ∧ y∈[14,15,16]) ∨
    (w=16 ∧ y∈[11]) ∨
    (w=17 ∧ y∈[12,13,14,15]) ∨
    (w=18 ∧ y∈[16])))

def Allowed (z w : Nat) : Prop :=
  (z=3 ∧ w∈[2,3,4,6,7,8,9]) ∨
  (z=5 ∧ w∈[9,10,11,12,14,15,16,17]) ∨
  (z=7 ∧ w∈[12,13,16,17,18])

private def Gate (z : Nat) (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=(if z=3 then 0 else 1) →
  ((row71 z w a b).getD 3 0+c.val)/10=(if z=5 then 0 else 1) →
  (row73 z w a b c d).take 2=[11,12] →
  11≤(row73 z w a b c d).getD 2 0 →
  (row73 z w a b c d).getD 2 0≤16 →
  Selected z w.val ((row73 z w a b c d).getD 2 0)

private noncomputable instance (z : Nat) (w : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate z w a b c d) := by
  unfold Gate Selected
  infer_instance

private theorem checked_three : ∀ w : Fin 19, ∀ a b c d : Fin 2,
    Gate 3 w a b c d := by
  decide +kernel
private theorem checked_five : ∀ w : Fin 19, ∀ a b c d : Fin 2,
    Gate 5 w a b c d := by
  decide +kernel
private theorem checked_seven : ∀ w : Fin 19, ∀ a b c d : Fin 2,
    Gate 7 w a b c d := by
  decide +kernel

theorem certificate (z : Nat) (w : Fin 19) (a b c d : Fin 2)
    (source : z=3 ∨ z=5 ∨ z=7)
    (first : (w.val+a.val)/10=(if z=3 then 0 else 1))
    (third : ((row71 z w a b).getD 3 0+c.val)/10=(if z=5 then 0 else 1))
    (future : (row73 z w a b c d).take 2=[11,12])
    (lower : 11≤(row73 z w a b c d).getD 2 0)
    (upper : (row73 z w a b c d).getD 2 0≤16) :
    Selected z w.val ((row73 z w a b c d).getD 2 0) := by
  rcases source with rfl | rfl | rfl
  · exact checked_three w a b c d first third future lower upper
  · exact checked_five w a b c d first third future lower upper
  · exact checked_seven w a b c d first third future lower upper

theorem source_values (z w y : Nat) (h : Selected z w y) : Allowed z w := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [Allowed]
  · rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [Allowed]
  · rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [Allowed]

#print axioms certificate
#print axioms source_values
end W20ScalarT240.Terminal69TenFourth
