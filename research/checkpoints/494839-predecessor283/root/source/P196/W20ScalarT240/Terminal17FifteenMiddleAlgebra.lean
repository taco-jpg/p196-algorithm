import P196.W20ScalarT240.Terminal17HighSixthAlgebra

namespace W20ScalarT240.Terminal17FifteenMiddle
open ExceptionalPrefix Terminal76Boundary Terminal17HighSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def MiddleCases (x a c d t e : Nat) : Prop :=
  ((((x=10 ∧ a=0) ∨ (x=14 ∧ a=1)) ∧ c=1 ∧ d=0 ∧ t=3 ∧ e=1)) ∨
  ((((x=11 ∧ a=0) ∨ (x=15 ∧ a=1)) ∧ c=0 ∧ t=7 ∧ e=1)) ∨
  ((((x=11 ∧ a=0) ∨ (x=15 ∧ a=1)) ∧ c=1 ∧ t=8 ∧ e=0))

def MiddleBad (x a b c t e : Nat) : Prop :=
  x=14 ∧ a=0 ∧ b=0 ∧ c=0 ∧ t=8 ∧ e=0

def MiddleGate (x : Fin 19) (a b c d e : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((row19 (3 : Fin 5) x a b).getD 5 0+c.val)/10=0 →
  (((row21 (3 : Fin 5) x a b c d).getD 4 0=7 ∧ e.val=1) ∨
   ((row21 (3 : Fin 5) x a b c d).getD 4 0=3 ∧ e.val=1) ∨
   ((row21 (3 : Fin 5) x a b c d).getD 4 0=8 ∧ e.val=0)) →
  MiddleCases x.val a.val c.val d.val
    ((row21 (3 : Fin 5) x a b c d).getD 4 0) e.val ∨
  MiddleBad x.val a.val b.val c.val
    ((row21 (3 : Fin 5) x a b c d).getD 4 0) e.val

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 19) (a b c d e : Fin 2) :
    Decidable (MiddleGate x a b c d e) := by
  unfold MiddleGate MiddleCases MiddleBad
  infer_instance

private theorem cell_0 : ∀ a b c d e : Fin 2,
    MiddleGate (0 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_1 : ∀ a b c d e : Fin 2,
    MiddleGate (1 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_2 : ∀ a b c d e : Fin 2,
    MiddleGate (2 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_3 : ∀ a b c d e : Fin 2,
    MiddleGate (3 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_4 : ∀ a b c d e : Fin 2,
    MiddleGate (4 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_5 : ∀ a b c d e : Fin 2,
    MiddleGate (5 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_6 : ∀ a b c d e : Fin 2,
    MiddleGate (6 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_7 : ∀ a b c d e : Fin 2,
    MiddleGate (7 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_8 : ∀ a b c d e : Fin 2,
    MiddleGate (8 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_9 : ∀ a b c d e : Fin 2,
    MiddleGate (9 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_10 : ∀ a b c d e : Fin 2,
    MiddleGate (10 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_11 : ∀ a b c d e : Fin 2,
    MiddleGate (11 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_12 : ∀ a b c d e : Fin 2,
    MiddleGate (12 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_13 : ∀ a b c d e : Fin 2,
    MiddleGate (13 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_14 : ∀ a b c d e : Fin 2,
    MiddleGate (14 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_15 : ∀ a b c d e : Fin 2,
    MiddleGate (15 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_16 : ∀ a b c d e : Fin 2,
    MiddleGate (16 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_17 : ∀ a b c d e : Fin 2,
    MiddleGate (17 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_18 : ∀ a b c d e : Fin 2,
    MiddleGate (18 : Fin 19) a b c d e := by
  decide +kernel

theorem middle_certificate (x : Fin 19) (a b c d e : Fin 2) :
    MiddleGate x a b c d e := by
  have values : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have bound := x.isLt
    omega
  rcases values with v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v
  · have eq : x=(0 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_0 a b c d e
  · have eq : x=(1 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_1 a b c d e
  · have eq : x=(2 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_2 a b c d e
  · have eq : x=(3 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_3 a b c d e
  · have eq : x=(4 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_4 a b c d e
  · have eq : x=(5 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_5 a b c d e
  · have eq : x=(6 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_6 a b c d e
  · have eq : x=(7 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_7 a b c d e
  · have eq : x=(8 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_8 a b c d e
  · have eq : x=(9 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_9 a b c d e
  · have eq : x=(10 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_10 a b c d e
  · have eq : x=(11 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_11 a b c d e
  · have eq : x=(12 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_12 a b c d e
  · have eq : x=(13 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_13 a b c d e
  · have eq : x=(14 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_14 a b c d e
  · have eq : x=(15 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_15 a b c d e
  · have eq : x=(16 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_16 a b c d e
  · have eq : x=(17 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_17 a b c d e
  · have eq : x=(18 : Fin 19) := Fin.ext v
    rw [eq]
    exact cell_18 a b c d e

theorem middle_bad_row :
    row18 (3 : Fin 5) (14 : Fin 19) (0 : Fin 2)=[1,15,17,3,12,9] := by
  rfl

theorem middle_cases_cover (x a c d t e : Nat)
    (p : MiddleCases x a c d t e) :
    (x=10 ∧ a=0) ∨ (x=14 ∧ a=1) ∨ (x=11 ∧ a=0) ∨ (x=15 ∧ a=1) := by
  unfold MiddleCases at p
  omega

theorem middle_fourteen_selection (x a c d t e : Nat)
    (p : MiddleCases x a c d t e) (hx : x=14) :
    a=1 ∧ c=1 ∧ d=0 ∧ t=3 ∧ e=1 := by
  unfold MiddleCases at p
  omega

theorem middle_large_carry (x a c d t e : Nat)
    (p : MiddleCases x a c d t e) (hx : x=14 ∨ x=15) : a=1 := by
  unfold MiddleCases at p
  omega

#print axioms middle_certificate
#print axioms middle_bad_row
#print axioms middle_cases_cover
#print axioms middle_fourteen_selection
#print axioms middle_large_carry
end W20ScalarT240.Terminal17FifteenMiddle
