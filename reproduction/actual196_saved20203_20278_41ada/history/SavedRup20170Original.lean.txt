import P196.FoldedDFAMonitor.Native22Refutation.Pattern19502Reuse
import P196.FoldedDFAMonitor.Native22Refutation.SavedLocalBindings

/-! Exact original saved action20170, learned index707. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20170Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨707, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10957 else if v = 1 then 6009 else
  if v = 2 then 5427 else if v = 3 then 5424 else
  if v = 4 then 5038 else 0

private def flip (v : Nat) : Bool := v == 0

theorem formula_binding :
    checkClausewisePerm
      (signedCNF rename flip Pattern19502Reuse.formula)
      (SavedLocalBindings.localFormula savedIndex) = true := by
  decide +kernel

theorem local_unsat :
    CNF.Unsat (SavedLocalBindings.localFormula savedIndex) :=
  checked_clausewise_perm_unsat formula_binding
    (Pattern19502Reuse.signed_instance rename flip)

theorem hint_indices_exact :
    savedHintIndices savedIndex = [1197, 9594, 1196, 18025] := by
  decide +kernel

theorem hint_indices_initial :
    ∀ k ∈ savedHintIndices savedIndex, k < 19462 := by
  intro k hk
  rw [hint_indices_exact] at hk
  simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> decide

theorem compactCore_entails :
    EntailsClause compactCore (learnedClause savedIndex) := by
  apply entails_of_local_unsat
    (hints := (savedHintIndices savedIndex).map savedClause)
  · intro d hd
    rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
    exact savedClause_initial_entailed ⟨k, hint_indices_initial k hk⟩
  · exact local_unsat

#print axioms formula_binding
#print axioms local_unsat
#print axioms hint_indices_exact
#print axioms hint_indices_initial
#print axioms compactCore_entails
end Agent104.DFASafety.Native22Refutation.SavedRup20170Original
