import P196.W20ScalarT240.Terminal13FifteenSeventhAlgebra

namespace W20ScalarT240.Terminal13FifteenSource
open Terminal13FifteenSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def EarlySelection (i y e b r : Nat) : Prop :=
  (i=0 ∧ y=9 ∧ e=1 ∧ r=8) ∨
  (i=1 ∧ (y=4 ∨ y=9) ∧ e=0 ∧ r=7+b)

def SourceSelection (x y e b r c u v : Nat) : Prop :=
  (x=13 ∧ y=9 ∧ e=1 ∧ r=8 ∧ c=0 ∧ u=17 ∧ v=15) ∨
  (x=18 ∧ (y=4 ∨ y=9) ∧ e=0 ∧ r=7+b ∧ c=1-b ∧ u=16+b ∧ v=14+b)

private def EarlyGate (i : Fin 2) (y : Fin 19) (e b : Fin 2) : Prop :=
  (y.val+e.val)/10=1-i.val →
  ((row15 i y e b).getD 6 0=7 ∨ (row15 i y e b).getD 6 0=8) →
  EarlySelection i.val y.val e.val b.val ((row15 i y e b).getD 6 0)

private noncomputable instance (i : Fin 2) (y : Fin 19) (e b : Fin 2) :
    Decidable (EarlyGate i y e b) := by
  unfold EarlyGate EarlySelection
  infer_instance

private theorem early_zero : ∀ (y : Fin 19) (e b : Fin 2),
    EarlyGate 0 y e b := by decide +kernel

private theorem early_one : ∀ (y : Fin 19) (e b : Fin 2),
    EarlyGate 1 y e b := by decide +kernel

theorem early_selection (i : Fin 2) (y : Fin 19) (e b : Fin 2)
    (gate : (y.val+e.val)/10=1-i.val)
    (small : (row15 i y e b).getD 6 0=7 ∨ (row15 i y e b).getD 6 0=8) :
    EarlySelection i.val y.val e.val b.val ((row15 i y e b).getD 6 0) := by
  have choices : i.val=0 ∨ i.val=1 := by
    have bound := i.isLt
    omega
  rcases choices with h | h
  · have hi : i=0 := Fin.ext h
    subst i
    exact early_zero y e b gate small
  · have hi : i=1 := Fin.ext h
    subst i
    exact early_one y e b gate small

private theorem selection_join (i y e b r c u v : Nat)
    (early : EarlySelection i y e b r) (late : LateSelection r c u v) :
    SourceSelection (13+5*i) y e b r c u v := by
  rcases early with h | h
  · rcases late with l | l
    · have impossible : False := by omega
      exact impossible.elim
    · exact Or.inl ⟨by omega,h.2.1,h.2.2.1,h.2.2.2,l.2.1,l.2.2.1,l.2.2.2⟩
  · refine Or.inr ⟨by omega,h.2.1,h.2.2.1,h.2.2.2,?_,?_,?_⟩
    all_goals rcases late with l | l <;> omega

theorem source_selection (i : Fin 2) (y : Fin 19) (e b : Fin 2)
    (c u v : Nat) (gate : (y.val+e.val)/10=1-i.val)
    (late : LateSelection ((row15 i y e b).getD 6 0) c u v) :
    SourceSelection (13+5*i.val) y.val e.val b.val
      ((row15 i y e b).getD 6 0) c u v := by
  have small : (row15 i y e b).getD 6 0=7 ∨ (row15 i y e b).getD 6 0=8 := by
    rcases late with l | l
    · exact Or.inl l.1
    · exact Or.inr l.1
  exact selection_join _ _ _ _ _ _ _ _
    (early_selection i y e b gate small) late

theorem source_thirteen (x y e b r c u v : Nat)
    (p : SourceSelection x y e b r c u v) (hx : x=13) :
    y=9 ∧ e=1 ∧ r=8 ∧ c=0 ∧ u=17 ∧ v=15 := by
  rcases p with h | h
  · exact h.2
  · have impossible : False := by omega
    exact impossible.elim

theorem source_eighteen (x y e b r c u v : Nat)
    (p : SourceSelection x y e b r c u v) (hx : x=18) :
    (y=4 ∨ y=9) ∧ e=0 ∧ r=7+b ∧ c=1-b ∧ u=16+b ∧ v=14+b := by
  rcases p with h | h
  · have impossible : False := by omega
    exact impossible.elim
  · exact h.2

#print axioms early_selection
#print axioms source_selection
#print axioms source_thirteen
#print axioms source_eighteen
end W20ScalarT240.Terminal13FifteenSource
