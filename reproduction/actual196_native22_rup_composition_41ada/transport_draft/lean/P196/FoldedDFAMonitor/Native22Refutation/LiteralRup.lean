import P196.FoldedDFAMonitor.Native22Refutation.RupComposition

namespace Agent104.DFASafety.Native22Refutation.RupComposition
open Std.Sat
open Std.Tactic.BVDecide
open LRAT.Internal
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Literal input to the existing Std formula implementation; no hash-based conversion is used. -/
def literalFormula (clauses : List (DefaultClause n)) : DefaultFormula n :=
  DefaultFormula.ofArray (none :: clauses.map some).toArray

theorem literal_clause_sat (a : PosFin n → Bool) (c : DefaultClause n) :
    Entails.eval a c ↔ CNF.Clause.eval a c.clause = true := by
  change (c.clause.any fun l => decide (a l.1 = l.2)) = true ↔ _
  simp only [CNF.Clause.eval, Bool.beq_eq_decide_eq]

theorem literal_formula_sat (clauses : List (DefaultClause n)) (a : PosFin n → Bool)
    (h : CNF.Sat a (clauses.map DefaultClause.clause)) :
    Entails.eval a (literalFormula clauses) := by
  rw [Formula.sat_iff_forall]
  intro c hc
  have hm : c ∈ clauses := by
    simpa [Formula.toList, literalFormula, DefaultFormula.toList,
      DefaultFormula.ofArray] using hc
  apply (literal_clause_sat a c).mpr
  exact List.all_eq_true.mp h c.clause (List.mem_map.mpr ⟨c, hm, rfl⟩)

theorem literal_rup_unsat (clauses : List (DefaultClause n)) (hints : Array Nat)
    (h : (DefaultFormula.performRupAdd (literalFormula clauses)
      DefaultClause.empty hints).2 = true) :
    CNF.Unsat (clauses.map DefaultClause.clause) := by
  have hu := LRAT.Internal.addEmptyCaseSound (literalFormula clauses)
    (DefaultFormula.readyForRupAdd_ofArray _) hints h
  intro a
  cases he : CNF.eval a (clauses.map DefaultClause.clause) with
  | false => rfl
  | true => exact False.elim (hu a (literal_formula_sat clauses a he))

private def p1 : PosFin 4 := ⟨1, by decide⟩
private def p2 : PosFin 4 := ⟨2, by decide⟩
private def p3 : PosFin 4 := ⟨3, by decide⟩

private def savedClause620 : DefaultClause 4 where
  clause := [(p2, false), (p1, false), (p3, true)]
  nodupkey := by
    intro l
    by_cases h : l = p3
    · subst l
      right
      decide +kernel
    · left
      simp [h]
  nodup := by decide +kernel

/-- Saved hints272/620 plus the negation of saved learned clause19463, densely renamed. -/
def firstLiteralClauses : List (DefaultClause 4) :=
  [DefaultClause.unit (p2, true), savedClause620,
   DefaultClause.unit (p1, true), DefaultClause.unit (p3, false)]

theorem first_literal_rup_check :
    (DefaultFormula.performRupAdd (literalFormula firstLiteralClauses)
      DefaultClause.empty #[1, 2]).2 = true := by
  decide +kernel

theorem first_literal_unsat :
    CNF.Unsat (firstLiteralClauses.map DefaultClause.clause) :=
  literal_rup_unsat firstLiteralClauses #[1, 2] first_literal_rup_check

#print axioms literal_clause_sat
#print axioms literal_formula_sat
#print axioms literal_rup_unsat
#print axioms first_literal_rup_check
#print axioms first_literal_unsat

end Agent104.DFASafety.Native22Refutation.RupComposition
