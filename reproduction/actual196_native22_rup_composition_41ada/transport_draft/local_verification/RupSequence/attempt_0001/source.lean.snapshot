import P196.FoldedDFAMonitor.Native22Refutation.RupComposition

/-!
Semantic assembly of separately checked saved RUP additions.
The hypotheses refer to ordinary Std CNFs and strictly earlier clause indices.
No checker or proof-search procedure is introduced here.
-/
namespace Agent104.DFASafety.Native22Refutation.RupComposition
open Std.Sat

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Every clause before `initialCount` is an initial consequence; each later
clause is justified by an already checked local contradiction with earlier hints. -/
theorem rup_sequence_entails
    (base : CNF α) (clause : Nat → CNF.Clause α)
    (initialCount learnedCount : Nat) (hints : Nat → List Nat)
    (hinit : ∀ i, i < initialCount → EntailsClause base (clause i))
    (hprior : ∀ j, j < learnedCount → ∀ k ∈ hints j, k < initialCount + j)
    (hlocal : ∀ j, j < learnedCount →
      CNF.Unsat ((hints j).map clause ++ negUnits (clause (initialCount + j)))) :
    ∀ i, i < initialCount + learnedCount → EntailsClause base (clause i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hbase : i < initialCount
    · exact hinit i hbase
    · have hge : initialCount ≤ i := Nat.le_of_not_gt hbase
      have hj : i - initialCount < learnedCount := by omega
      have heq : initialCount + (i - initialCount) = i := by omega
      apply entails_of_local_unsat (hints := (hints (i - initialCount)).map clause)
      · intro d hd
        rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
        have hklt : k < i := by
          simpa only [heq] using hprior (i - initialCount) hj k hk
        exact ih k hklt (by omega)
      · simpa only [heq] using hlocal (i - initialCount) hj

/-- The saved final empty clause closes the semantic sequence. -/
theorem rup_sequence_unsat
    (base : CNF α) (clause : Nat → CNF.Clause α)
    (initialCount learnedCount : Nat) (hints : Nat → List Nat)
    (hinit : ∀ i, i < initialCount → EntailsClause base (clause i))
    (hprior : ∀ j, j < learnedCount → ∀ k ∈ hints j, k < initialCount + j)
    (hlocal : ∀ j, j < learnedCount →
      CNF.Unsat ((hints j).map clause ++ negUnits (clause (initialCount + j))))
    (lastIndex : Nat) (hlast : lastIndex < initialCount + learnedCount)
    (hempty : clause lastIndex = []) : CNF.Unsat base := by
  have hc := rup_sequence_entails base clause initialCount learnedCount hints
    hinit hprior hlocal lastIndex hlast
  rw [hempty] at hc
  exact unsat_of_entails_empty hc

/-- A checked literal local formula can be transported once to its saved clauses. -/
theorem local_unsat_of_renamed_formula
    (localFormula : CNF β) (rename : β → α) (savedHints : CNF α)
    (savedLearned : CNF.Clause α)
    (hunsat : CNF.Unsat localFormula)
    (hbind : CNF.relabel rename localFormula = savedHints ++ negUnits savedLearned) :
    CNF.Unsat (savedHints ++ negUnits savedLearned) := by
  rw [← hbind]
  exact CNF.unsat_relabel rename hunsat

#print axioms rup_sequence_entails
#print axioms rup_sequence_unsat
#print axioms local_unsat_of_renamed_formula

end Agent104.DFASafety.Native22Refutation.RupComposition
