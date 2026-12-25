import P196.FoldedDFAMonitor.Native22Refutation.Pattern19502Reuse
import P196.FoldedDFAMonitor.Native22Refutation.SavedLocalBindings

/-! Exact original saved action20203, learned index740. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20203Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨740, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11015 else if v = 1 then 5782 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18081] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20203Original

/-! Exact original saved action20204, learned index741. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20204Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨741, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11016 else if v = 1 then 5783 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18082] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20204Original

/-! Exact original saved action20205, learned index742. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20205Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨742, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11017 else if v = 1 then 5040 else
  if v = 2 then 4893 else if v = 3 then 6015 else
  if v = 4 then 5762 else 0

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
    savedHintIndices savedIndex = [271, 2327, 2326, 18083] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20205Original

/-! Exact original saved action20206, learned index743. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20206Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨743, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11018 else if v = 1 then 5040 else
  if v = 2 then 6843 else if v = 3 then 4982 else
  if v = 4 then 5765 else 0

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
    savedHintIndices savedIndex = [3662, 9578, 3661, 18084] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20206Original

/-! Exact original saved action20207, learned index744. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20207Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨744, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11019 else if v = 1 then 5040 else
  if v = 2 then 6805 else if v = 3 then 4961 else
  if v = 4 then 5766 else 0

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
    savedHintIndices savedIndex = [3591, 9579, 3590, 18085] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20207Original

/-! Exact original saved action20208, learned index745. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20208Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨745, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11020 else if v = 1 then 5040 else
  if v = 2 then 7229 else if v = 3 then 5081 else
  if v = 4 then 5767 else 0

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
    savedHintIndices savedIndex = [4342, 9580, 4341, 18086] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20208Original

/-! Exact original saved action20209, learned index746. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20209Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨746, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11021 else if v = 1 then 5040 else
  if v = 2 then 7330 else if v = 3 then 5047 else
  if v = 4 then 5768 else 0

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
    savedHintIndices savedIndex = [4520, 9581, 4519, 18087] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20209Original

/-! Exact original saved action20210, learned index747. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20210Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨747, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11022 else if v = 1 then 5040 else
  if v = 2 then 10087 else if v = 3 then 5977 else
  if v = 4 then 5770 else 0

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
    savedHintIndices savedIndex = [9260, 9583, 9259, 18088] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20210Original

/-! Exact original saved action20211, learned index748. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20211Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨748, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11023 else if v = 1 then 5040 else
  if v = 2 then 10181 else if v = 3 then 5916 else
  if v = 4 then 5771 else 0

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
    savedHintIndices savedIndex = [9415, 9584, 9414, 18089] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20211Original

/-! Exact original saved action20212, learned index749. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20212Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨749, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11024 else if v = 1 then 5040 else
  if v = 2 then 9028 else if v = 3 then 5496 else
  if v = 4 then 5773 else 0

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
    savedHintIndices savedIndex = [7485, 9586, 7484, 18090] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20212Original

/-! Exact original saved action20213, learned index750. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20213Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨750, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11025 else if v = 1 then 5040 else
  if v = 2 then 9887 else if v = 3 then 5720 else
  if v = 4 then 5774 else 0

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
    savedHintIndices savedIndex = [8920, 9587, 8919, 18091] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20213Original

/-! Exact original saved action20214, learned index751. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20214Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨751, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11026 else if v = 1 then 5040 else
  if v = 2 then 9983 else if v = 3 then 4907 else
  if v = 4 then 5775 else 0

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
    savedHintIndices savedIndex = [9080, 9588, 9079, 18092] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20214Original

/-! Exact original saved action20215, learned index752. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20215Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨752, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11027 else if v = 1 then 5040 else
  if v = 2 then 7647 else if v = 3 then 5219 else
  if v = 4 then 5776 else 0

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
    savedHintIndices savedIndex = [5093, 9589, 5092, 18093] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20215Original

/-! Exact original saved action20216, learned index753. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20216Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨753, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11028 else if v = 1 then 5040 else
  if v = 2 then 7085 else if v = 3 then 4950 else
  if v = 4 then 5777 else 0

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
    savedHintIndices savedIndex = [4072, 9590, 4071, 18094] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20216Original

/-! Exact original saved action20217, learned index754. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20217Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨754, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11029 else if v = 1 then 5040 else
  if v = 2 then 9635 else if v = 3 then 5641 else
  if v = 4 then 5780 else 0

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
    savedHintIndices savedIndex = [8500, 9593, 8499, 18095] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20217Original

/-! Exact original saved action20218, learned index755. Its four original hints
are initial compactCore clauses. Reuse the accepted20087 consequence through
the normalized shape; all original clause IDs and polarities remain explicit. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20218Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def savedIndex : Fin 11649 := ⟨755, by decide⟩

private def rename (v : Nat) : Nat :=
  if v = 0 then 11039 else if v = 1 then 5827 else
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
    savedHintIndices savedIndex = [1197, 9594, 1196, 18105] := by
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
end Agent104.DFASafety.Native22Refutation.SavedRup20218Original
