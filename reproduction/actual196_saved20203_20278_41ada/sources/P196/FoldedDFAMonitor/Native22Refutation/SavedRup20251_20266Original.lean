import P196.FoldedDFAMonitor.Native22Refutation.Pattern19502Reuse
import P196.FoldedDFAMonitor.Native22Refutation.SavedLocalBindings

/-! Exact original saved action20251, learned index788. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20251Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨788, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11103 else if v = 1 then 5040 else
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
    savedHintIndices savedIndex = [3595, 9579, 3594, 18159] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20251Original

/-! Exact original saved action20252, learned index789. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20252Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨789, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11104 else if v = 1 then 5040 else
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
    savedHintIndices savedIndex = [4346, 9580, 4345, 18160] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20252Original

/-! Exact original saved action20253, learned index790. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20253Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨790, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11105 else if v = 1 then 5040 else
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
    savedHintIndices savedIndex = [4524, 9581, 4523, 18161] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20253Original

/-! Exact original saved action20254, learned index791. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20254Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨791, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11106 else if v = 1 then 5040 else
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
    savedHintIndices savedIndex = [5289, 9582, 5288, 18162] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20254Original

/-! Exact original saved action20255, learned index792. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20255Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨792, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11107 else if v = 1 then 5040 else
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
    savedHintIndices savedIndex = [9419, 9584, 9418, 18163] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20255Original

/-! Exact original saved action20256, learned index793. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20256Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨793, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11108 else if v = 1 then 5040 else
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
    savedHintIndices savedIndex = [7489, 9586, 7488, 18164] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20256Original

/-! Exact original saved action20257, learned index794. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20257Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨794, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11109 else if v = 1 then 5040 else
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
    savedHintIndices savedIndex = [8924, 9587, 8923, 18165] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20257Original

/-! Exact original saved action20258, learned index795. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20258Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨795, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11110 else if v = 1 then 5040 else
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
    savedHintIndices savedIndex = [4076, 9590, 4075, 18166] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20258Original

/-! Exact original saved action20259, learned index796. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20259Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨796, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11113 else if v = 1 then 5040 else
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
    savedHintIndices savedIndex = [8504, 9593, 8503, 18169] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20259Original

/-! Exact original saved action20260, learned index797. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20260Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨797, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11116 else if v = 1 then 5019 else
  if v = 2 then 6846 else if v = 3 then 4982 else
  if v = 4 then 5888 else 0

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
    savedHintIndices savedIndex = [3668, 9578, 3667, 18171] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20260Original

/-! Exact original saved action20261, learned index798. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20261Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨798, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11118 else if v = 1 then 5039 else
  if v = 2 then 6846 else if v = 3 then 4982 else
  if v = 4 then 5888 else 0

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
    savedHintIndices savedIndex = [3668, 9578, 3667, 18173] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20261Original

/-! Exact original saved action20262, learned index799. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20262Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨799, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11119 else if v = 1 then 5040 else
  if v = 2 then 6846 else if v = 3 then 4982 else
  if v = 4 then 5888 else 0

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
    savedHintIndices savedIndex = [3668, 9578, 3667, 18174] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20262Original

/-! Exact original saved action20263, learned index800. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20263Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨800, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11126 else if v = 1 then 5604 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18178] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20263Original

/-! Exact original saved action20264, learned index801. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20264Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨801, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11135 else if v = 1 then 5617 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18187] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20264Original

/-! Exact original saved action20265, learned index802. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20265Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨802, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11138 else if v = 1 then 5621 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18190] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20265Original

/-! Exact original saved action20266, learned index803. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20266Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨803, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11139 else if v = 1 then 5622 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18191] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20266Original
