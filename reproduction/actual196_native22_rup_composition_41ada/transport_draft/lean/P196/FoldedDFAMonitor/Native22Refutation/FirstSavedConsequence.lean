import P196.FoldedDFAMonitor.Native22Refutation.CoreData
import P196.FoldedDFAMonitor.Native22Refutation.LiteralRup

namespace Agent104.DFASafety.Native22Refutation.FirstSavedConsequence
open Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def hint272 : CNF.Clause Nat := [(4893, true)]
def hint620 : CNF.Clause Nat := [(4893, false), (223, false), (5145, true)]
def savedHints : CNF Nat := [hint272, hint620]
def savedLearned : CNF.Clause Nat := [(223, false), (5145, true)]

def toSaved (v : PosFin 4) : Nat :=
  if v.val = 1 then 223 else if v.val = 2 then 4893 else 5145

theorem first_literal_binding :
    CNF.relabel toSaved (firstLiteralClauses.map DefaultClause.clause) =
      savedHints ++ negUnits savedLearned := by
  decide +kernel

private theorem hint272_in_block : hint272 ∈ compactBlock001 := by
  decide +kernel

private theorem hint620_in_block : hint620 ∈ compactBlock002 := by
  decide +kernel

private theorem hint272_in_core : hint272 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, hint272_in_block⟩
  simp only [List.mem_cons]
  exact Or.inr (Or.inl True.intro)

private theorem hint620_in_core : hint620 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock002, ?_, hint620_in_block⟩
  simp only [List.mem_cons]
  exact Or.inr (Or.inr (Or.inl True.intro))

private theorem original_clause_entailed {c : CNF.Clause Nat}
    (hc : c ∈ compactCore) : EntailsClause compactCore c := by
  intro a ha
  exact List.all_eq_true.mp ha c hc

theorem first_saved_local_unsat :
    CNF.Unsat (savedHints ++ negUnits savedLearned) := by
  rw [← first_literal_binding]
  exact CNF.unsat_relabel toSaved first_literal_unsat

/-- The first saved learned clause follows from the exact accepted compact initial core. -/
theorem first_learned_consequence : EntailsClause compactCore savedLearned := by
  apply entails_of_local_unsat (hints := savedHints)
  · intro c hc
    rcases (by simpa only [savedHints, List.mem_cons, List.not_mem_nil, or_false] using hc :
      c = hint272 ∨ c = hint620) with h | h
    · subst c
      exact original_clause_entailed hint272_in_core
    · subst c
      exact original_clause_entailed hint620_in_core
  · exact first_saved_local_unsat

#print axioms first_literal_binding
#print axioms first_saved_local_unsat
#print axioms first_learned_consequence

end Agent104.DFASafety.Native22Refutation.FirstSavedConsequence
