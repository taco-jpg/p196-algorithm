import P196.FoldedDFAMonitor.Native22Refutation.Pattern19502Reuse
import P196.FoldedDFAMonitor.Native22Refutation.SavedLocalBindings

/-! Exact original saved action20171, learned index708. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20171Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨708, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10960 else if v = 1 then 6012 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18028] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20171Original

/-! Exact original saved action20172, learned index709. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20172Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨709, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10961 else if v = 1 then 6013 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18029] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20172Original

/-! Exact original saved action20173, learned index710. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20173Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨710, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10962 else if v = 1 then 6014 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18030] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20173Original

/-! Exact original saved action20174, learned index711. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20174Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨711, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10963 else if v = 1 then 5039 else
  if v = 2 then 4893 else if v = 3 then 5992 else
  if v = 4 then 5993 else 0

private def flip (v : Nat) : Bool := v == 0 || v == 1 || v == 3 || v == 4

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
    savedHintIndices savedIndex = [271, 2325, 2324, 18031] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20174Original

/-! Exact original saved action20175, learned index712. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20175Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨712, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10964 else if v = 1 then 5039 else
  if v = 2 then 6842 else if v = 3 then 4982 else
  if v = 4 then 5996 else 0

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
    savedHintIndices savedIndex = [3660, 9578, 3659, 18032] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20175Original

/-! Exact original saved action20176, learned index713. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20176Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨713, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10965 else if v = 1 then 5039 else
  if v = 2 then 6804 else if v = 3 then 4961 else
  if v = 4 then 5997 else 0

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
    savedHintIndices savedIndex = [3589, 9579, 3588, 18033] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20176Original

/-! Exact original saved action20177, learned index714. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20177Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨714, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10966 else if v = 1 then 5039 else
  if v = 2 then 10180 else if v = 3 then 5916 else
  if v = 4 then 6002 else 0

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
    savedHintIndices savedIndex = [9413, 9584, 9412, 18034] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20177Original

/-! Exact original saved action20178, learned index715. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20178Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨715, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10967 else if v = 1 then 5039 else
  if v = 2 then 9027 else if v = 3 then 5496 else
  if v = 4 then 6004 else 0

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
    savedHintIndices savedIndex = [7483, 9586, 7482, 18035] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20178Original

/-! Exact original saved action20179, learned index716. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20179Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨716, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10968 else if v = 1 then 5039 else
  if v = 2 then 9886 else if v = 3 then 5720 else
  if v = 4 then 6005 else 0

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
    savedHintIndices savedIndex = [8918, 9587, 8917, 18036] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20179Original

/-! Exact original saved action20180, learned index717. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20180Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨717, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10969 else if v = 1 then 5039 else
  if v = 2 then 7084 else if v = 3 then 4950 else
  if v = 4 then 6008 else 0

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
    savedHintIndices savedIndex = [4070, 9590, 4069, 18037] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20180Original

/-! Exact original saved action20181, learned index718. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20181Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨718, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10970 else if v = 1 then 5039 else
  if v = 2 then 9634 else if v = 3 then 5641 else
  if v = 4 then 6011 else 0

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
    savedHintIndices savedIndex = [8498, 9593, 8497, 18038] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20181Original

/-! Exact original saved action20182, learned index719. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20182Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨719, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10972 else if v = 1 then 5040 else
  if v = 2 then 4893 else if v = 3 then 5992 else
  if v = 4 then 5993 else 0

private def flip (v : Nat) : Bool := v == 0 || v == 1 || v == 3 || v == 4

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
    savedHintIndices savedIndex = [271, 2325, 2324, 18040] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20182Original

/-! Exact original saved action20183, learned index720. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20183Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨720, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10973 else if v = 1 then 5040 else
  if v = 2 then 6842 else if v = 3 then 4982 else
  if v = 4 then 5996 else 0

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
    savedHintIndices savedIndex = [3660, 9578, 3659, 18041] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20183Original

/-! Exact original saved action20184, learned index721. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20184Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨721, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10974 else if v = 1 then 5040 else
  if v = 2 then 6804 else if v = 3 then 4961 else
  if v = 4 then 5997 else 0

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
    savedHintIndices savedIndex = [3589, 9579, 3588, 18042] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20184Original

/-! Exact original saved action20185, learned index722. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20185Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨722, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10975 else if v = 1 then 5040 else
  if v = 2 then 10180 else if v = 3 then 5916 else
  if v = 4 then 6002 else 0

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
    savedHintIndices savedIndex = [9413, 9584, 9412, 18043] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20185Original

/-! Exact original saved action20186, learned index723. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20186Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨723, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 10976 else if v = 1 then 5040 else
  if v = 2 then 9027 else if v = 3 then 5496 else
  if v = 4 then 6004 else 0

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
    savedHintIndices savedIndex = [7483, 9586, 7482, 18044] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20186Original
