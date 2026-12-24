import P196.FoldedDFAMonitor.Native22Refutation.InitialClauseTransport
import P196.FoldedDFAMonitor.Native22Refutation.SavedTraceAccess
import P196.FoldedDFAMonitor.Native22Refutation.RupSequence

/-! Exact assembly interface for the saved22 certificate. All local consequence
and earlier-hint obligations remain explicit; this module alone proves no
refutation. Original saved clause IDs are converted to zero-based indices once. -/
namespace Agent104.DFASafety.Native22Refutation.SavedTraceAssembly
open Std.Sat
open InitialClauseTransport SavedTraceAccess RupComposition
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedClause (i : Nat) : CNF.Clause Nat :=
  if h : i < 19462 then initialClause ⟨i, h⟩ else
    if h' : i < 31111 then learnedClause ⟨i - 19462, by omega⟩ else []

theorem savedClause_initial (i : Fin 19462) :
    savedClause i.val = initialClause i := by
  simp only [savedClause, dif_pos i.isLt]

theorem savedClause_learned (j : Fin 11649) :
    savedClause (19462 + j.val) = learnedClause j := by
  have h₁ : ¬ 19462 + j.val < 19462 := by omega
  have h₂ : 19462 + j.val < 31111 := by omega
  simp only [savedClause, dif_neg h₁, dif_pos h₂, Nat.add_sub_cancel_left]

theorem savedClause_final_empty : savedClause 31110 = [] := by
  change savedClause (19462 + (⟨11648, by decide⟩ : Fin 11649).val) = []
  rw [savedClause_learned, final_learned_clause_empty]

theorem savedClause_initial_entailed (i : Fin 19462) :
    EntailsClause compactCore (savedClause i.val) := by
  rw [savedClause_initial]
  exact initialClause_entailed i

def savedHintIndices (j : Fin 11649) : List Nat :=
  (learnedHints j).toList.map (fun id => id - 1)

def hintsPriorAt (j : Fin 11649) : Bool :=
  (learnedHints j).toList.all (fun id => decide (0 < id ∧ id ≤ 19462 + j.val))

theorem hintsPriorAt_sound (j : Fin 11649) (h : hintsPriorAt j = true) :
    ∀ k ∈ savedHintIndices j, k < 19462 + j.val := by
  intro k hk
  rcases List.mem_map.mp hk with ⟨id, hid, rfl⟩
  have hb : 0 < id ∧ id ≤ 19462 + j.val :=
    of_decide_eq_true (List.all_eq_true.mp h id hid)
  omega

private def hintFunction (j : Nat) : List Nat :=
  if h : j < 11649 then savedHintIndices ⟨j, h⟩ else []

/-- Every concrete local formula and its strict earlier-hint binding is still
required. This theorem introduces no assumption that those checks passed. -/
theorem compactCore_unsat_of_saved_local_claims
    (hp : ∀ j : Fin 11649, ∀ k ∈ savedHintIndices j, k < 19462 + j.val)
    (hl : ∀ j : Fin 11649, CNF.Unsat
      ((savedHintIndices j).map savedClause ++ negUnits (learnedClause j))) :
    CNF.Unsat compactCore := by
  have hi : ∀ i, i < 19462 → EntailsClause compactCore (savedClause i) := by
    intro i h
    exact savedClause_initial_entailed ⟨i, h⟩
  have hp' : ∀ j, j < 11649 → ∀ k ∈ hintFunction j, k < 19462 + j := by
    intro j hj k hk
    simp only [hintFunction, dif_pos hj] at hk
    exact hp ⟨j, hj⟩ k hk
  have hl' : ∀ j, j < 11649 →
      CNF.Unsat ((hintFunction j).map savedClause ++
        negUnits (savedClause (19462 + j))) := by
    intro j hj
    simp only [hintFunction, dif_pos hj]
    rw [savedClause_learned ⟨j, hj⟩]
    exact hl ⟨j, hj⟩
  exact rup_sequence_unsat compactCore savedClause 19462 11649 hintFunction
    hi hp' hl' 31110 (by decide) savedClause_final_empty

#print axioms savedClause_initial
#print axioms savedClause_learned
#print axioms savedClause_final_empty
#print axioms savedClause_initial_entailed
#print axioms hintsPriorAt_sound
#print axioms compactCore_unsat_of_saved_local_claims
end Agent104.DFASafety.Native22Refutation.SavedTraceAssembly
