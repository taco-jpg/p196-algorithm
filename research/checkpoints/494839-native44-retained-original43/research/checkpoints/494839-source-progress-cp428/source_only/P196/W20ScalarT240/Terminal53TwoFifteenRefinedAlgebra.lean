import P196.W20ScalarT240.Terminal53TwoFourthAlgebra
import P196.W20ScalarT240.Terminal56FifteenProfileAlgebra

namespace W20ScalarT240.Terminal53TwoFifteenRefined
open Terminal53TwoFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Source53 fourth and four distinct actual cut4 inlets, followed by
the same source56 fourth and destination57 third. -/
def Selection (x a b c d w z : Nat) : Prop :=
  (x=9 ∧ a=1 ∧ b=0 ∧ c=0 ∧ w=10 ∧ z=7) ∨
  (x=11 ∧ a=1 ∧ c=1 ∧ d=0 ∧ w=9 ∧ z=5) ∨
  (x=12 ∧ a=0 ∧ c=1 ∧ w=1 ∧ z=7) ∨
  (x=14 ∧ a=0 ∧ c=1 ∧ d=0 ∧ w=9 ∧ z=5) ∨
  (x=14 ∧ a=1 ∧ b=0 ∧ c=0 ∧ w=10 ∧ z=7) ∨
  (x=16 ∧ a=0 ∧ c=1 ∧ d=0 ∧ w=9 ∧ z=5) ∨
  (x=16 ∧ a=1 ∧ c=1 ∧ w=1 ∧ z=7) ∨
  (x=18 ∧ a=1 ∧ c=1 ∧ d=0 ∧ w=9 ∧ z=5)

def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  Terminal56FifteenProfile.IncomingSelection
    ((row55 x a b).getD 2 0) ((row55 x a b).getD 3 0)
    c.val ((row56 x a b c).getD 3 0) →
  Terminal56FifteenProfile.MovingSelection
    ((row56 x a b c).getD 3 0) d.val ((row57 x a b c d).getD 2 0) →
  Selection x.val a.val b.val c.val d.val
    ((row56 x a b c).getD 3 0) ((row57 x a b c d).getD 2 0)

set_option synthInstance.maxSize 16384 in
private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate Selection Terminal56FifteenProfile.IncomingSelection
    Terminal56FifteenProfile.MovingSelection
  infer_instance

private theorem cell0 : ∀ a b c d : Fin 2, Gate (0 : Fin 19) a b c d := by
  decide +kernel

private theorem cell1 : ∀ a b c d : Fin 2, Gate (1 : Fin 19) a b c d := by
  decide +kernel

private theorem cell2 : ∀ a b c d : Fin 2, Gate (2 : Fin 19) a b c d := by
  decide +kernel

private theorem cell3 : ∀ a b c d : Fin 2, Gate (3 : Fin 19) a b c d := by
  decide +kernel

private theorem cell4 : ∀ a b c d : Fin 2, Gate (4 : Fin 19) a b c d := by
  decide +kernel

private theorem cell5 : ∀ a b c d : Fin 2, Gate (5 : Fin 19) a b c d := by
  decide +kernel

private theorem cell6 : ∀ a b c d : Fin 2, Gate (6 : Fin 19) a b c d := by
  decide +kernel

private theorem cell7 : ∀ a b c d : Fin 2, Gate (7 : Fin 19) a b c d := by
  decide +kernel

private theorem cell8 : ∀ a b c d : Fin 2, Gate (8 : Fin 19) a b c d := by
  decide +kernel

private theorem cell9 : ∀ a b c d : Fin 2, Gate (9 : Fin 19) a b c d := by
  decide +kernel

private theorem cell10 : ∀ a b c d : Fin 2, Gate (10 : Fin 19) a b c d := by
  decide +kernel

private theorem cell11 : ∀ a b c d : Fin 2, Gate (11 : Fin 19) a b c d := by
  decide +kernel

private theorem cell12 : ∀ a b c d : Fin 2, Gate (12 : Fin 19) a b c d := by
  decide +kernel

private theorem cell13 : ∀ a b c d : Fin 2, Gate (13 : Fin 19) a b c d := by
  decide +kernel

private theorem cell14 : ∀ a b c d : Fin 2, Gate (14 : Fin 19) a b c d := by
  decide +kernel

private theorem cell15 : ∀ a b c d : Fin 2, Gate (15 : Fin 19) a b c d := by
  decide +kernel

private theorem cell16 : ∀ a b c d : Fin 2, Gate (16 : Fin 19) a b c d := by
  decide +kernel

private theorem cell17 : ∀ a b c d : Fin 2, Gate (17 : Fin 19) a b c d := by
  decide +kernel

private theorem cell18 : ∀ a b c d : Fin 2, Gate (18 : Fin 19) a b c d := by
  decide +kernel

/-- The new join has 19 small source blocks with 16 independent cut assignments.
The imported source-row definitions and existing classifiers are unchanged. -/
theorem certificate (x : Fin 19) (a b c d : Fin 2) : Gate x a b c d := by
  have cases : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have bound:=x.isLt
    omega
  rcases cases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have hx : x=(0 : Fin 19) := Fin.ext h0
    subst x
    exact cell0 a b c d
  · have hx : x=(1 : Fin 19) := Fin.ext h1
    subst x
    exact cell1 a b c d
  · have hx : x=(2 : Fin 19) := Fin.ext h2
    subst x
    exact cell2 a b c d
  · have hx : x=(3 : Fin 19) := Fin.ext h3
    subst x
    exact cell3 a b c d
  · have hx : x=(4 : Fin 19) := Fin.ext h4
    subst x
    exact cell4 a b c d
  · have hx : x=(5 : Fin 19) := Fin.ext h5
    subst x
    exact cell5 a b c d
  · have hx : x=(6 : Fin 19) := Fin.ext h6
    subst x
    exact cell6 a b c d
  · have hx : x=(7 : Fin 19) := Fin.ext h7
    subst x
    exact cell7 a b c d
  · have hx : x=(8 : Fin 19) := Fin.ext h8
    subst x
    exact cell8 a b c d
  · have hx : x=(9 : Fin 19) := Fin.ext h9
    subst x
    exact cell9 a b c d
  · have hx : x=(10 : Fin 19) := Fin.ext h10
    subst x
    exact cell10 a b c d
  · have hx : x=(11 : Fin 19) := Fin.ext h11
    subst x
    exact cell11 a b c d
  · have hx : x=(12 : Fin 19) := Fin.ext h12
    subst x
    exact cell12 a b c d
  · have hx : x=(13 : Fin 19) := Fin.ext h13
    subst x
    exact cell13 a b c d
  · have hx : x=(14 : Fin 19) := Fin.ext h14
    subst x
    exact cell14 a b c d
  · have hx : x=(15 : Fin 19) := Fin.ext h15
    subst x
    exact cell15 a b c d
  · have hx : x=(16 : Fin 19) := Fin.ext h16
    subst x
    exact cell16 a b c d
  · have hx : x=(17 : Fin 19) := Fin.ext h17
    subst x
    exact cell17 a b c d
  · have hx : x=(18 : Fin 19) := Fin.ext h18
    subst x
    exact cell18 a b c d

theorem selected_values (x a b c d w z : Nat)
    (h : Selection x a b c d w z) : x∈[9,11,12,14,16,18] := by
  rcases h with h | h | h | h | h | h | h | h
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

theorem selected_later (x a b c d w z : Nat)
    (h : Selection x a b c d w z) :
    ((w=1 ∨ w=10) ∧ z=7) ∨ (w=9 ∧ d=0 ∧ z=5) := by
  rcases h with h | h | h | h | h | h | h | h
  all_goals omega

#print axioms certificate
#print axioms selected_values
#print axioms selected_later
end W20ScalarT240.Terminal53TwoFifteenRefined
