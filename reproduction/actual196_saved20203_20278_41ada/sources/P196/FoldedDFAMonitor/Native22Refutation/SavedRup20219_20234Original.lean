import P196.FoldedDFAMonitor.Native22Refutation.Pattern19502Reuse
import P196.FoldedDFAMonitor.Native22Refutation.SavedLocalBindings

/-! Exact original saved action20219, learned index756. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20219Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨756, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11040 else if v = 1 then 5828 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18106] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20219Original

/-! Exact original saved action20220, learned index757. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20220Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨757, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11052 else if v = 1 then 5019 else
  if v = 2 then 8003 else if v = 3 then 5363 else
  if v = 4 then 6020 else 0

private def flip (v : Nat) : Bool := v == 0 || v == 1 || v == 2 || v == 4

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
    savedHintIndices savedIndex = [5663, 9577, 5662, 18108] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20220Original

/-! Exact original saved action20221, learned index758. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20221Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨758, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11053 else if v = 1 then 5019 else
  if v = 2 then 6845 else if v = 3 then 4982 else
  if v = 4 then 6021 else 0

private def flip (v : Nat) : Bool := v == 0 || v == 1 || v == 2 || v == 4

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
    savedHintIndices savedIndex = [3666, 9578, 3665, 18109] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20221Original

/-! Exact original saved action20222, learned index759. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20222Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨759, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11054 else if v = 1 then 5019 else
  if v = 2 then 6807 else if v = 3 then 4961 else
  if v = 4 then 6022 else 0

private def flip (v : Nat) : Bool := v == 0 || v == 1 || v == 2 || v == 4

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
    savedHintIndices savedIndex = [3595, 9579, 3594, 18110] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20222Original

/-! Exact original saved action20223, learned index760. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20223Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨760, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11055 else if v = 1 then 5019 else
  if v = 2 then 7231 else if v = 3 then 5081 else
  if v = 4 then 6023 else 0

private def flip (v : Nat) : Bool := v == 0 || v == 1 || v == 2 || v == 4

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
    savedHintIndices savedIndex = [4346, 9580, 4345, 18111] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20223Original

/-! Exact original saved action20224, learned index761. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20224Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨761, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11056 else if v = 1 then 5019 else
  if v = 2 then 7332 else if v = 3 then 5047 else
  if v = 4 then 6024 else 0

private def flip (v : Nat) : Bool := v == 0 || v == 1 || v == 2 || v == 4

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
    savedHintIndices savedIndex = [4524, 9581, 4523, 18112] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20224Original

/-! Exact original saved action20225, learned index762. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20225Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨762, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11057 else if v = 1 then 5019 else
  if v = 2 then 7774 else if v = 3 then 5301 else
  if v = 4 then 6025 else 0

private def flip (v : Nat) : Bool := v == 0 || v == 1 || v == 2 || v == 4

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
    savedHintIndices savedIndex = [5289, 9582, 5288, 18113] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20225Original

/-! Exact original saved action20226, learned index763. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20226Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨763, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11058 else if v = 1 then 5019 else
  if v = 2 then 10183 else if v = 3 then 5916 else
  if v = 4 then 6027 else 0

private def flip (v : Nat) : Bool := v == 0 || v == 1 || v == 2 || v == 4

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
    savedHintIndices savedIndex = [9419, 9584, 9418, 18114] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20226Original

/-! Exact original saved action20227, learned index764. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20227Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨764, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11059 else if v = 1 then 5019 else
  if v = 2 then 9030 else if v = 3 then 5496 else
  if v = 4 then 6029 else 0

private def flip (v : Nat) : Bool := v == 0 || v == 1 || v == 2 || v == 4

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
    savedHintIndices savedIndex = [7489, 9586, 7488, 18115] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20227Original

/-! Exact original saved action20228, learned index765. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20228Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨765, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11060 else if v = 1 then 5019 else
  if v = 2 then 9889 else if v = 3 then 5720 else
  if v = 4 then 6030 else 0

private def flip (v : Nat) : Bool := v == 0 || v == 1 || v == 2 || v == 4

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
    savedHintIndices savedIndex = [8924, 9587, 8923, 18116] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20228Original

/-! Exact original saved action20229, learned index766. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20229Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨766, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11061 else if v = 1 then 5019 else
  if v = 2 then 7087 else if v = 3 then 4950 else
  if v = 4 then 6033 else 0

private def flip (v : Nat) : Bool := v == 0 || v == 1 || v == 2 || v == 4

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
    savedHintIndices savedIndex = [4076, 9590, 4075, 18117] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20229Original

/-! Exact original saved action20230, learned index767. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20230Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨767, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11064 else if v = 1 then 5019 else
  if v = 2 then 9637 else if v = 3 then 5641 else
  if v = 4 then 6036 else 0

private def flip (v : Nat) : Bool := v == 0 || v == 1 || v == 2 || v == 4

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
    savedHintIndices savedIndex = [8504, 9593, 8503, 18120] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20230Original

/-! Exact original saved action20231, learned index768. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20231Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨768, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11068 else if v = 1 then 6019 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18124] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20231Original

/-! Exact original saved action20232, learned index769. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20232Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨769, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11079 else if v = 1 then 6034 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18135] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20232Original

/-! Exact original saved action20233, learned index770. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20233Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨770, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11080 else if v = 1 then 6035 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18136] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20233Original

/-! Exact original saved action20234, learned index771. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20234Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨771, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11082 else if v = 1 then 6038 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18138] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20234Original
