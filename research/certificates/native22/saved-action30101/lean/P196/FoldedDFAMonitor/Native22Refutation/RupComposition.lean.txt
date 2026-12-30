import Std.Tactic.BVDecide.LRAT.Checker

/-!
Semantic composition of separately checked saved RUP steps.
The CNF and proof checker are the existing Std definitions.
-/
namespace Agent104.DFASafety.Native22Refutation.RupComposition
open Std.Sat
open Std.Tactic.BVDecide

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def negUnits (c : CNF.Clause α) : CNF α :=
  c.map fun (v, b) => [(v, !b)]

theorem eval_negUnits (a : α → Bool) (c : CNF.Clause α) :
    CNF.eval a (negUnits c) = !(c.eval a) := by
  induction c with
  | nil => rfl
  | cons lit tail ih =>
    rcases lit with ⟨v, b⟩
    change ((a v == !b || false) && CNF.eval a (negUnits tail)) =
      !((a v == b) || CNF.Clause.eval a tail)
    rw [ih]
    cases b <;> cases a v <;> rfl

def EntailsClause (base : CNF α) (c : CNF.Clause α) : Prop :=
  ∀ a, CNF.Sat a base → c.eval a = true

theorem clause_of_unsat_negUnits (hints : CNF α) (c : CNF.Clause α)
    (h : CNF.Unsat (hints ++ negUnits c)) :
    ∀ a, CNF.Sat a hints → c.eval a = true := by
  intro a ha
  have hb := h a
  change CNF.eval a hints = true at ha
  rw [CNF.eval_append, eval_negUnits, ha] at hb
  cases hv : CNF.Clause.eval a c with
  | false => simp [hv] at hb
  | true => rfl

theorem hints_satisfied {base hints : CNF α}
    (hh : ∀ c ∈ hints, EntailsClause base c) :
    ∀ a, CNF.Sat a base → CNF.Sat a hints := by
  intro a ha
  apply List.all_eq_true.mpr
  intro c hc
  exact hh c hc a ha

theorem entails_of_local_unsat {base hints : CNF α} {c : CNF.Clause α}
    (hh : ∀ d ∈ hints, EntailsClause base d)
    (h : CNF.Unsat (hints ++ negUnits c)) :
    EntailsClause base c := by
  intro a ha
  exact clause_of_unsat_negUnits hints c h a (hints_satisfied hh a ha)

theorem unsat_of_entails_empty {base : CNF α}
    (h : EntailsClause base []) : CNF.Unsat base := by
  intro a
  cases he : CNF.eval a base with
  | false => rfl
  | true =>
    have impossible := h a he
    exact Bool.noConfusion impossible

#print axioms eval_negUnits
#print axioms clause_of_unsat_negUnits
#print axioms hints_satisfied
#print axioms entails_of_local_unsat
#print axioms unsat_of_entails_empty

end Agent104.DFASafety.Native22Refutation.RupComposition
