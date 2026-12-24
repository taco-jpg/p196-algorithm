import Init.Data.List.Sort.Lemmas
import P196.FoldedDFAMonitor.Native22Refutation.LiteralRup
import P196.FoldedDFAMonitor.Native22Refutation.RupComposition
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupBatch19592_19607
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19853
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupRepresentatives19636_19709
import P196.FoldedDFAMonitor.Native22Refutation.SignedRenaming
import Std.Sat.CNF.Relabel

/-! Pending local saved-action consumers. Original namespace bodies are
retained verbatim; the helper is inlined once. Accepted42 targets are
imports or outside this source and are not re-proved. This source remains
uncompiled until its own actual gate succeeds. -/

namespace Agent104.DFASafety.Native22Refutation.RupComposition.ClausePermutationTransport
open Std.Sat
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Sorting is used only to expose literal permutations. -/
def sortedClause (c : CNF.Clause Nat) : CNF.Clause Nat :=
  c.mergeSort (fun x y => decide (x.1 ≤ y.1))

def sortedFormula (f : CNF Nat) : CNF Nat := f.map sortedClause

theorem clause_eval_of_perm (a : Nat → Bool) {c d : CNF.Clause Nat}
    (h : c.Perm d) : c.eval a = d.eval a := by
  exact Agent104.DFASafety.Native22Refutation.RupComposition.eval_clause_perm a h

theorem formula_eval_of_perm (a : Nat → Bool) {f g : CNF Nat}
    (h : f.Perm g) : CNF.eval a f = CNF.eval a g := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [CNF.eval_cons, ih]
  | swap x y tail =>
    simp only [CNF.eval_cons]
    exact Bool.and_left_comm _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sortedFormula_eval (a : Nat → Bool) (f : CNF Nat) :
    CNF.eval a (sortedFormula f) = CNF.eval a f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change (CNF.Clause.eval a (sortedClause c) && CNF.eval a (sortedFormula f)) =
      (CNF.Clause.eval a c && CNF.eval a f)
    unfold sortedClause
    rw [clause_eval_of_perm a (List.mergeSort_perm c _), ih]

theorem eval_eq_of_sorted_perm (a : Nat → Bool) (f g : CNF Nat)
    (h : (sortedFormula f).Perm (sortedFormula g)) :
    CNF.eval a f = CNF.eval a g :=
  (sortedFormula_eval a f).symm.trans
    ((formula_eval_of_perm a h).trans (sortedFormula_eval a g))

theorem unsat_of_sorted_perm (f g : CNF Nat)
    (h : (sortedFormula f).Perm (sortedFormula g)) (hf : CNF.Unsat f) :
    CNF.Unsat g := by
  intro a
  rw [← eval_eq_of_sorted_perm a f g h]
  exact hf a

#print axioms clause_eval_of_perm
#print axioms formula_eval_of_perm
#print axioms sortedFormula_eval
#print axioms eval_eq_of_sorted_perm
#print axioms unsat_of_sorted_perm
end Agent104.DFASafety.Native22Refutation.RupComposition.ClausePermutationTransport

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19848Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19848
def savedHintIds : List Nat := [272, 9591, 10606, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 1, 10607, 10615]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(4950, true)]
def hint002 : CNF.Clause Nat := [(10233, true)]
def hint003 : CNF.Clause Nat := [(4935, false), (4950, false)]
def hint004 : CNF.Clause Nat := [(4936, false), (4950, false)]
def hint005 : CNF.Clause Nat := [(4937, false), (4950, false)]
def hint006 : CNF.Clause Nat := [(4938, false), (4950, false)]
def hint007 : CNF.Clause Nat := [(4939, false), (4950, false)]
def hint008 : CNF.Clause Nat := [(4940, false), (4950, false)]
def hint009 : CNF.Clause Nat := [(4941, false), (4950, false)]
def hint010 : CNF.Clause Nat := [(4942, false), (4950, false)]
def hint011 : CNF.Clause Nat := [(4943, false), (4950, false)]
def hint012 : CNF.Clause Nat := [(4944, false), (4950, false)]
def hint013 : CNF.Clause Nat := [(4945, false), (4950, false)]
def hint014 : CNF.Clause Nat := [(4946, false), (4950, false)]
def hint015 : CNF.Clause Nat := [(4947, false), (4950, false)]
def hint016 : CNF.Clause Nat := [(4948, false), (4950, false)]
def hint017 : CNF.Clause Nat := [(4949, false), (4950, false)]
def hint018 : CNF.Clause Nat := [(4950, false), (4951, false)]
def hint019 : CNF.Clause Nat := [(4950, false), (4952, false)]
def hint020 : CNF.Clause Nat := [(4950, false), (4953, false)]
def hint021 : CNF.Clause Nat := [(4950, false), (4954, false)]
def hint022 : CNF.Clause Nat := [(4950, false), (4955, false)]
def hint023 : CNF.Clause Nat := [(4950, false), (4956, false)]
def hint024 : CNF.Clause Nat := [(4893, false), (0, false), (4935, true)]
def hint025 : CNF.Clause Nat := [(4893, false), (1, false), (4936, true)]
def hint026 : CNF.Clause Nat := [(4893, false), (2, false), (4937, true)]
def hint027 : CNF.Clause Nat := [(4893, false), (3, false), (4938, true)]
def hint028 : CNF.Clause Nat := [(4893, false), (4, false), (4939, true)]
def hint029 : CNF.Clause Nat := [(4893, false), (5, false), (4940, true)]
def hint030 : CNF.Clause Nat := [(4893, false), (6, false), (4941, true)]
def hint031 : CNF.Clause Nat := [(4893, false), (7, false), (4942, true)]
def hint032 : CNF.Clause Nat := [(4893, false), (8, false), (4943, true)]
def hint033 : CNF.Clause Nat := [(4893, false), (9, false), (4944, true)]
def hint034 : CNF.Clause Nat := [(4893, false), (10, false), (4945, true)]
def hint035 : CNF.Clause Nat := [(4893, false), (11, false), (4946, true)]
def hint036 : CNF.Clause Nat := [(4893, false), (12, false), (4947, true)]
def hint037 : CNF.Clause Nat := [(4893, false), (13, false), (4948, true)]
def hint038 : CNF.Clause Nat := [(4893, false), (14, false), (4949, true)]
def hint039 : CNF.Clause Nat := [(4893, false), (16, false), (4951, true)]
def hint040 : CNF.Clause Nat := [(4893, false), (17, false), (4952, true)]
def hint041 : CNF.Clause Nat := [(4893, false), (18, false), (4953, true)]
def hint042 : CNF.Clause Nat := [(4893, false), (19, false), (4954, true)]
def hint043 : CNF.Clause Nat := [(4893, false), (20, false), (4955, true)]
def hint044 : CNF.Clause Nat := [(4893, false), (21, false), (4956, true)]
def hint045 : CNF.Clause Nat := [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (11, true), (12, true), (13, true), (14, true), (15, true), (16, true), (17, true), (18, true), (19, true), (20, true), (21, true)]
def hint046 : CNF.Clause Nat := [(10233, false), (15, false), (10234, true)]
def hint047 : CNF.Clause Nat := [(10234, false), (64, false), (10483, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047]
def savedLearned : CNF.Clause Nat := [(64, false), (10483, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 0 then 0 else
  if v == 1 then 1 else
  if v == 2 then 2 else
  if v == 3 then 3 else
  if v == 4 then 4 else
  if v == 5 then 5 else
  if v == 6 then 6 else
  if v == 7 then 7 else
  if v == 8 then 8 else
  if v == 9 then 9 else
  if v == 10 then 10 else
  if v == 11 then 11 else
  if v == 12 then 12 else
  if v == 13 then 13 else
  if v == 14 then 14 else
  if v == 15 then 15 else
  if v == 16 then 16 else
  if v == 17 then 17 else
  if v == 18 then 18 else
  if v == 19 then 19 else
  if v == 20 then 20 else
  if v == 21 then 21 else
  if v == 3150 then 64 else
  if v == 4893 then 4893 else
  if v == 4935 then 4935 else
  if v == 4936 then 4936 else
  if v == 4937 then 4937 else
  if v == 4938 then 4938 else
  if v == 4939 then 4939 else
  if v == 4940 then 4940 else
  if v == 4941 then 4941 else
  if v == 4942 then 4942 else
  if v == 4943 then 4943 else
  if v == 4944 then 4944 else
  if v == 4945 then 4945 else
  if v == 4946 then 4946 else
  if v == 4947 then 4947 else
  if v == 4948 then 4948 else
  if v == 4949 then 4949 else
  if v == 4950 then 4950 else
  if v == 4951 then 4951 else
  if v == 4952 then 4952 else
  if v == 4953 then 4953 else
  if v == 4954 then 4954 else
  if v == 4955 then 4955 else
  if v == 4956 then 4956 else
  if v == 10210 then 10233 else
  if v == 10214 then 10483 else
  if v == 10226 then 10234 else
  0

theorem localFormula_relabel :
    CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19665Direct.localFormula = localFormula := by
  rfl

theorem saved_local_unsat : CNF.Unsat localFormula := by
  rw [← localFormula_relabel]
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19665Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19848Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19849Direct
open Std.Sat
open Std.Tactic.BVDecide
open LRAT.Internal
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19849
def savedHintIds : List Nat := [10606, 10616]

def hint000 : CNF.Clause Nat := [(10233, true)]
def hint001 : CNF.Clause Nat := [(10233, false), (37, false), (10550, true)]

def savedHints : CNF Nat :=
  [hint000, hint001]
def savedLearned : CNF.Clause Nat := [(37, false), (10550, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : PosFin 4) : Nat :=
  if v.1 == 1 then 37 else
  if v.1 == 2 then 10233 else
  if v.1 == 3 then 10550 else
  0

theorem localFormula_relabel :
    CNF.relabel rename (firstLiteralClauses.map DefaultClause.clause) = localFormula := by
  rfl

theorem saved_local_unsat : CNF.Unsat localFormula := by
  rw [← localFormula_relabel]
  exact CNF.unsat_relabel rename first_literal_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19849Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19850Direct
open Std.Sat
open Std.Tactic.BVDecide
open LRAT.Internal
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19850
def savedHintIds : List Nat := [10606, 10617]

def hint000 : CNF.Clause Nat := [(10233, true)]
def hint001 : CNF.Clause Nat := [(10233, false), (40, false), (10551, true)]

def savedHints : CNF Nat :=
  [hint000, hint001]
def savedLearned : CNF.Clause Nat := [(40, false), (10551, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : PosFin 4) : Nat :=
  if v.1 == 1 then 40 else
  if v.1 == 2 then 10233 else
  if v.1 == 3 then 10551 else
  0

theorem localFormula_relabel :
    CNF.relabel rename (firstLiteralClauses.map DefaultClause.clause) = localFormula := by
  rfl

theorem saved_local_unsat : CNF.Unsat localFormula := by
  rw [← localFormula_relabel]
  exact CNF.unsat_relabel rename first_literal_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19850Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19851Direct
open Std.Sat
open Std.Tactic.BVDecide
open LRAT.Internal
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19851
def savedHintIds : List Nat := [10606, 10618]

def hint000 : CNF.Clause Nat := [(10233, true)]
def hint001 : CNF.Clause Nat := [(10233, false), (42, false), (10552, true)]

def savedHints : CNF Nat :=
  [hint000, hint001]
def savedLearned : CNF.Clause Nat := [(42, false), (10552, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : PosFin 4) : Nat :=
  if v.1 == 1 then 42 else
  if v.1 == 2 then 10233 else
  if v.1 == 3 then 10552 else
  0

theorem localFormula_relabel :
    CNF.relabel rename (firstLiteralClauses.map DefaultClause.clause) = localFormula := by
  rfl

theorem saved_local_unsat : CNF.Unsat localFormula := by
  rw [← localFormula_relabel]
  exact CNF.unsat_relabel rename first_literal_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19851Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19852Direct
open Std.Sat
open Std.Tactic.BVDecide
open LRAT.Internal
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19852
def savedHintIds : List Nat := [10606, 10619]

def hint000 : CNF.Clause Nat := [(10233, true)]
def hint001 : CNF.Clause Nat := [(10233, false), (43, false), (10553, true)]

def savedHints : CNF Nat :=
  [hint000, hint001]
def savedLearned : CNF.Clause Nat := [(43, false), (10553, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : PosFin 4) : Nat :=
  if v.1 == 1 then 43 else
  if v.1 == 2 then 10233 else
  if v.1 == 3 then 10553 else
  0

theorem localFormula_relabel :
    CNF.relabel rename (firstLiteralClauses.map DefaultClause.clause) = localFormula := by
  rfl

theorem saved_local_unsat : CNF.Unsat localFormula := by
  rw [← localFormula_relabel]
  exact CNF.unsat_relabel rename first_literal_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19852Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19861Direct
open Std.Sat
open Std.Tactic.BVDecide
open LRAT.Internal
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19861
def savedHintIds : List Nat := [10606, 10628]

def hint000 : CNF.Clause Nat := [(10233, true)]
def hint001 : CNF.Clause Nat := [(10233, false), (48, false), (10554, true)]

def savedHints : CNF Nat :=
  [hint000, hint001]
def savedLearned : CNF.Clause Nat := [(48, false), (10554, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : PosFin 4) : Nat :=
  if v.1 == 1 then 48 else
  if v.1 == 2 then 10233 else
  if v.1 == 3 then 10554 else
  0

theorem localFormula_relabel :
    CNF.relabel rename (firstLiteralClauses.map DefaultClause.clause) = localFormula := by
  rfl

theorem saved_local_unsat : CNF.Unsat localFormula := by
  rw [← localFormula_relabel]
  exact CNF.unsat_relabel rename first_literal_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19861Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19862Direct
open Std.Sat
open Std.Tactic.BVDecide
open LRAT.Internal
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19862
def savedHintIds : List Nat := [10606, 10629]

def hint000 : CNF.Clause Nat := [(10233, true)]
def hint001 : CNF.Clause Nat := [(10233, false), (62, false), (10555, true)]

def savedHints : CNF Nat :=
  [hint000, hint001]
def savedLearned : CNF.Clause Nat := [(62, false), (10555, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : PosFin 4) : Nat :=
  if v.1 == 1 then 62 else
  if v.1 == 2 then 10233 else
  if v.1 == 3 then 10555 else
  0

theorem localFormula_relabel :
    CNF.relabel rename (firstLiteralClauses.map DefaultClause.clause) = localFormula := by
  rfl

theorem saved_local_unsat : CNF.Unsat localFormula := by
  rw [← localFormula_relabel]
  exact CNF.unsat_relabel rename first_literal_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19862Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19866Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19866
def savedHintIds : List Nat := [272, 9588, 10606, 2023, 2024, 2025, 2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050, 2051, 2052, 2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 2063, 2064, 16, 10637, 10638]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5720, true)]
def hint002 : CNF.Clause Nat := [(10233, true)]
def hint003 : CNF.Clause Nat := [(5708, false), (5720, false)]
def hint004 : CNF.Clause Nat := [(5709, false), (5720, false)]
def hint005 : CNF.Clause Nat := [(5710, false), (5720, false)]
def hint006 : CNF.Clause Nat := [(5711, false), (5720, false)]
def hint007 : CNF.Clause Nat := [(5712, false), (5720, false)]
def hint008 : CNF.Clause Nat := [(5713, false), (5720, false)]
def hint009 : CNF.Clause Nat := [(5714, false), (5720, false)]
def hint010 : CNF.Clause Nat := [(5715, false), (5720, false)]
def hint011 : CNF.Clause Nat := [(5716, false), (5720, false)]
def hint012 : CNF.Clause Nat := [(5717, false), (5720, false)]
def hint013 : CNF.Clause Nat := [(5718, false), (5720, false)]
def hint014 : CNF.Clause Nat := [(5719, false), (5720, false)]
def hint015 : CNF.Clause Nat := [(5720, false), (5721, false)]
def hint016 : CNF.Clause Nat := [(5720, false), (5722, false)]
def hint017 : CNF.Clause Nat := [(5720, false), (5723, false)]
def hint018 : CNF.Clause Nat := [(5720, false), (5724, false)]
def hint019 : CNF.Clause Nat := [(5720, false), (5725, false)]
def hint020 : CNF.Clause Nat := [(5720, false), (5726, false)]
def hint021 : CNF.Clause Nat := [(5720, false), (5727, false)]
def hint022 : CNF.Clause Nat := [(5720, false), (5728, false)]
def hint023 : CNF.Clause Nat := [(5720, false), (5729, false)]
def hint024 : CNF.Clause Nat := [(4893, false), (110, false), (5708, true)]
def hint025 : CNF.Clause Nat := [(4893, false), (111, false), (5709, true)]
def hint026 : CNF.Clause Nat := [(4893, false), (112, false), (5710, true)]
def hint027 : CNF.Clause Nat := [(4893, false), (113, false), (5711, true)]
def hint028 : CNF.Clause Nat := [(4893, false), (114, false), (5712, true)]
def hint029 : CNF.Clause Nat := [(4893, false), (115, false), (5713, true)]
def hint030 : CNF.Clause Nat := [(4893, false), (116, false), (5714, true)]
def hint031 : CNF.Clause Nat := [(4893, false), (117, false), (5715, true)]
def hint032 : CNF.Clause Nat := [(4893, false), (118, false), (5716, true)]
def hint033 : CNF.Clause Nat := [(4893, false), (119, false), (5717, true)]
def hint034 : CNF.Clause Nat := [(4893, false), (120, false), (5718, true)]
def hint035 : CNF.Clause Nat := [(4893, false), (121, false), (5719, true)]
def hint036 : CNF.Clause Nat := [(4893, false), (123, false), (5721, true)]
def hint037 : CNF.Clause Nat := [(4893, false), (124, false), (5722, true)]
def hint038 : CNF.Clause Nat := [(4893, false), (125, false), (5723, true)]
def hint039 : CNF.Clause Nat := [(4893, false), (126, false), (5724, true)]
def hint040 : CNF.Clause Nat := [(4893, false), (127, false), (5725, true)]
def hint041 : CNF.Clause Nat := [(4893, false), (128, false), (5726, true)]
def hint042 : CNF.Clause Nat := [(4893, false), (129, false), (5727, true)]
def hint043 : CNF.Clause Nat := [(4893, false), (130, false), (5728, true)]
def hint044 : CNF.Clause Nat := [(4893, false), (131, false), (5729, true)]
def hint045 : CNF.Clause Nat := [(110, true), (111, true), (112, true), (113, true), (114, true), (115, true), (116, true), (117, true), (118, true), (119, true), (120, true), (121, true), (122, true), (123, true), (124, true), (125, true), (126, true), (127, true), (128, true), (129, true), (130, true), (131, true)]
def hint046 : CNF.Clause Nat := [(10233, false), (122, false), (10558, true)]
def hint047 : CNF.Clause Nat := [(10558, false), (259, false), (10449, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047]
def savedLearned : CNF.Clause Nat := [(259, false), (10449, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 110 then 110 else
  if v == 111 then 111 else
  if v == 112 then 112 else
  if v == 113 then 113 else
  if v == 114 then 114 else
  if v == 115 then 115 else
  if v == 116 then 116 else
  if v == 117 then 117 else
  if v == 118 then 118 else
  if v == 119 then 119 else
  if v == 120 then 120 else
  if v == 121 then 121 else
  if v == 122 then 122 else
  if v == 123 then 123 else
  if v == 124 then 124 else
  if v == 125 then 125 else
  if v == 126 then 126 else
  if v == 127 then 127 else
  if v == 128 then 128 else
  if v == 129 then 129 else
  if v == 130 then 130 else
  if v == 131 then 131 else
  if v == 2691 then 259 else
  if v == 4893 then 4893 else
  if v == 5708 then 5708 else
  if v == 5709 then 5709 else
  if v == 5710 then 5710 else
  if v == 5711 then 5711 else
  if v == 5712 then 5712 else
  if v == 5713 then 5713 else
  if v == 5714 then 5714 else
  if v == 5715 then 5715 else
  if v == 5716 then 5716 else
  if v == 5717 then 5717 else
  if v == 5718 then 5718 else
  if v == 5719 then 5719 else
  if v == 5720 then 5720 else
  if v == 5721 then 5721 else
  if v == 5722 then 5722 else
  if v == 5723 then 5723 else
  if v == 5724 then 5724 else
  if v == 5725 then 5725 else
  if v == 5726 then 5726 else
  if v == 5727 then 5727 else
  if v == 5728 then 5728 else
  if v == 5729 then 5729 else
  if v == 10210 then 10233 else
  if v == 10217 then 10449 else
  if v == 10223 then 10558 else
  0

theorem localFormula_relabel :
    CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19600Direct.localFormula = localFormula := by
  rfl

theorem saved_local_unsat : CNF.Unsat localFormula := by
  rw [← localFormula_relabel]
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19600Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19866Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19867Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19867
def savedHintIds : List Nat := [272, 9588, 10606, 2023, 2024, 2025, 2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050, 2051, 2052, 2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 2063, 2064, 16, 10637, 10639]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5720, true)]
def hint002 : CNF.Clause Nat := [(10233, true)]
def hint003 : CNF.Clause Nat := [(5708, false), (5720, false)]
def hint004 : CNF.Clause Nat := [(5709, false), (5720, false)]
def hint005 : CNF.Clause Nat := [(5710, false), (5720, false)]
def hint006 : CNF.Clause Nat := [(5711, false), (5720, false)]
def hint007 : CNF.Clause Nat := [(5712, false), (5720, false)]
def hint008 : CNF.Clause Nat := [(5713, false), (5720, false)]
def hint009 : CNF.Clause Nat := [(5714, false), (5720, false)]
def hint010 : CNF.Clause Nat := [(5715, false), (5720, false)]
def hint011 : CNF.Clause Nat := [(5716, false), (5720, false)]
def hint012 : CNF.Clause Nat := [(5717, false), (5720, false)]
def hint013 : CNF.Clause Nat := [(5718, false), (5720, false)]
def hint014 : CNF.Clause Nat := [(5719, false), (5720, false)]
def hint015 : CNF.Clause Nat := [(5720, false), (5721, false)]
def hint016 : CNF.Clause Nat := [(5720, false), (5722, false)]
def hint017 : CNF.Clause Nat := [(5720, false), (5723, false)]
def hint018 : CNF.Clause Nat := [(5720, false), (5724, false)]
def hint019 : CNF.Clause Nat := [(5720, false), (5725, false)]
def hint020 : CNF.Clause Nat := [(5720, false), (5726, false)]
def hint021 : CNF.Clause Nat := [(5720, false), (5727, false)]
def hint022 : CNF.Clause Nat := [(5720, false), (5728, false)]
def hint023 : CNF.Clause Nat := [(5720, false), (5729, false)]
def hint024 : CNF.Clause Nat := [(4893, false), (110, false), (5708, true)]
def hint025 : CNF.Clause Nat := [(4893, false), (111, false), (5709, true)]
def hint026 : CNF.Clause Nat := [(4893, false), (112, false), (5710, true)]
def hint027 : CNF.Clause Nat := [(4893, false), (113, false), (5711, true)]
def hint028 : CNF.Clause Nat := [(4893, false), (114, false), (5712, true)]
def hint029 : CNF.Clause Nat := [(4893, false), (115, false), (5713, true)]
def hint030 : CNF.Clause Nat := [(4893, false), (116, false), (5714, true)]
def hint031 : CNF.Clause Nat := [(4893, false), (117, false), (5715, true)]
def hint032 : CNF.Clause Nat := [(4893, false), (118, false), (5716, true)]
def hint033 : CNF.Clause Nat := [(4893, false), (119, false), (5717, true)]
def hint034 : CNF.Clause Nat := [(4893, false), (120, false), (5718, true)]
def hint035 : CNF.Clause Nat := [(4893, false), (121, false), (5719, true)]
def hint036 : CNF.Clause Nat := [(4893, false), (123, false), (5721, true)]
def hint037 : CNF.Clause Nat := [(4893, false), (124, false), (5722, true)]
def hint038 : CNF.Clause Nat := [(4893, false), (125, false), (5723, true)]
def hint039 : CNF.Clause Nat := [(4893, false), (126, false), (5724, true)]
def hint040 : CNF.Clause Nat := [(4893, false), (127, false), (5725, true)]
def hint041 : CNF.Clause Nat := [(4893, false), (128, false), (5726, true)]
def hint042 : CNF.Clause Nat := [(4893, false), (129, false), (5727, true)]
def hint043 : CNF.Clause Nat := [(4893, false), (130, false), (5728, true)]
def hint044 : CNF.Clause Nat := [(4893, false), (131, false), (5729, true)]
def hint045 : CNF.Clause Nat := [(110, true), (111, true), (112, true), (113, true), (114, true), (115, true), (116, true), (117, true), (118, true), (119, true), (120, true), (121, true), (122, true), (123, true), (124, true), (125, true), (126, true), (127, true), (128, true), (129, true), (130, true), (131, true)]
def hint046 : CNF.Clause Nat := [(10233, false), (122, false), (10558, true)]
def hint047 : CNF.Clause Nat := [(10558, false), (262, false), (10450, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047]
def savedLearned : CNF.Clause Nat := [(262, false), (10450, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 110 then 110 else
  if v == 111 then 111 else
  if v == 112 then 112 else
  if v == 113 then 113 else
  if v == 114 then 114 else
  if v == 115 then 115 else
  if v == 116 then 116 else
  if v == 117 then 117 else
  if v == 118 then 118 else
  if v == 119 then 119 else
  if v == 120 then 120 else
  if v == 121 then 121 else
  if v == 122 then 122 else
  if v == 123 then 123 else
  if v == 124 then 124 else
  if v == 125 then 125 else
  if v == 126 then 126 else
  if v == 127 then 127 else
  if v == 128 then 128 else
  if v == 129 then 129 else
  if v == 130 then 130 else
  if v == 131 then 131 else
  if v == 2691 then 262 else
  if v == 4893 then 4893 else
  if v == 5708 then 5708 else
  if v == 5709 then 5709 else
  if v == 5710 then 5710 else
  if v == 5711 then 5711 else
  if v == 5712 then 5712 else
  if v == 5713 then 5713 else
  if v == 5714 then 5714 else
  if v == 5715 then 5715 else
  if v == 5716 then 5716 else
  if v == 5717 then 5717 else
  if v == 5718 then 5718 else
  if v == 5719 then 5719 else
  if v == 5720 then 5720 else
  if v == 5721 then 5721 else
  if v == 5722 then 5722 else
  if v == 5723 then 5723 else
  if v == 5724 then 5724 else
  if v == 5725 then 5725 else
  if v == 5726 then 5726 else
  if v == 5727 then 5727 else
  if v == 5728 then 5728 else
  if v == 5729 then 5729 else
  if v == 10210 then 10233 else
  if v == 10217 then 10450 else
  if v == 10223 then 10558 else
  0

theorem localFormula_relabel :
    CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19600Direct.localFormula = localFormula := by
  rfl

theorem saved_local_unsat : CNF.Unsat localFormula := by
  rw [← localFormula_relabel]
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19600Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19867Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19868Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19868
def savedHintIds : List Nat := [272, 9588, 10606, 2023, 2024, 2025, 2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050, 2051, 2052, 2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 2063, 2064, 16, 10637, 10640]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5720, true)]
def hint002 : CNF.Clause Nat := [(10233, true)]
def hint003 : CNF.Clause Nat := [(5708, false), (5720, false)]
def hint004 : CNF.Clause Nat := [(5709, false), (5720, false)]
def hint005 : CNF.Clause Nat := [(5710, false), (5720, false)]
def hint006 : CNF.Clause Nat := [(5711, false), (5720, false)]
def hint007 : CNF.Clause Nat := [(5712, false), (5720, false)]
def hint008 : CNF.Clause Nat := [(5713, false), (5720, false)]
def hint009 : CNF.Clause Nat := [(5714, false), (5720, false)]
def hint010 : CNF.Clause Nat := [(5715, false), (5720, false)]
def hint011 : CNF.Clause Nat := [(5716, false), (5720, false)]
def hint012 : CNF.Clause Nat := [(5717, false), (5720, false)]
def hint013 : CNF.Clause Nat := [(5718, false), (5720, false)]
def hint014 : CNF.Clause Nat := [(5719, false), (5720, false)]
def hint015 : CNF.Clause Nat := [(5720, false), (5721, false)]
def hint016 : CNF.Clause Nat := [(5720, false), (5722, false)]
def hint017 : CNF.Clause Nat := [(5720, false), (5723, false)]
def hint018 : CNF.Clause Nat := [(5720, false), (5724, false)]
def hint019 : CNF.Clause Nat := [(5720, false), (5725, false)]
def hint020 : CNF.Clause Nat := [(5720, false), (5726, false)]
def hint021 : CNF.Clause Nat := [(5720, false), (5727, false)]
def hint022 : CNF.Clause Nat := [(5720, false), (5728, false)]
def hint023 : CNF.Clause Nat := [(5720, false), (5729, false)]
def hint024 : CNF.Clause Nat := [(4893, false), (110, false), (5708, true)]
def hint025 : CNF.Clause Nat := [(4893, false), (111, false), (5709, true)]
def hint026 : CNF.Clause Nat := [(4893, false), (112, false), (5710, true)]
def hint027 : CNF.Clause Nat := [(4893, false), (113, false), (5711, true)]
def hint028 : CNF.Clause Nat := [(4893, false), (114, false), (5712, true)]
def hint029 : CNF.Clause Nat := [(4893, false), (115, false), (5713, true)]
def hint030 : CNF.Clause Nat := [(4893, false), (116, false), (5714, true)]
def hint031 : CNF.Clause Nat := [(4893, false), (117, false), (5715, true)]
def hint032 : CNF.Clause Nat := [(4893, false), (118, false), (5716, true)]
def hint033 : CNF.Clause Nat := [(4893, false), (119, false), (5717, true)]
def hint034 : CNF.Clause Nat := [(4893, false), (120, false), (5718, true)]
def hint035 : CNF.Clause Nat := [(4893, false), (121, false), (5719, true)]
def hint036 : CNF.Clause Nat := [(4893, false), (123, false), (5721, true)]
def hint037 : CNF.Clause Nat := [(4893, false), (124, false), (5722, true)]
def hint038 : CNF.Clause Nat := [(4893, false), (125, false), (5723, true)]
def hint039 : CNF.Clause Nat := [(4893, false), (126, false), (5724, true)]
def hint040 : CNF.Clause Nat := [(4893, false), (127, false), (5725, true)]
def hint041 : CNF.Clause Nat := [(4893, false), (128, false), (5726, true)]
def hint042 : CNF.Clause Nat := [(4893, false), (129, false), (5727, true)]
def hint043 : CNF.Clause Nat := [(4893, false), (130, false), (5728, true)]
def hint044 : CNF.Clause Nat := [(4893, false), (131, false), (5729, true)]
def hint045 : CNF.Clause Nat := [(110, true), (111, true), (112, true), (113, true), (114, true), (115, true), (116, true), (117, true), (118, true), (119, true), (120, true), (121, true), (122, true), (123, true), (124, true), (125, true), (126, true), (127, true), (128, true), (129, true), (130, true), (131, true)]
def hint046 : CNF.Clause Nat := [(10233, false), (122, false), (10558, true)]
def hint047 : CNF.Clause Nat := [(10558, false), (263, false), (10451, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047]
def savedLearned : CNF.Clause Nat := [(263, false), (10451, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 110 then 110 else
  if v == 111 then 111 else
  if v == 112 then 112 else
  if v == 113 then 113 else
  if v == 114 then 114 else
  if v == 115 then 115 else
  if v == 116 then 116 else
  if v == 117 then 117 else
  if v == 118 then 118 else
  if v == 119 then 119 else
  if v == 120 then 120 else
  if v == 121 then 121 else
  if v == 122 then 122 else
  if v == 123 then 123 else
  if v == 124 then 124 else
  if v == 125 then 125 else
  if v == 126 then 126 else
  if v == 127 then 127 else
  if v == 128 then 128 else
  if v == 129 then 129 else
  if v == 130 then 130 else
  if v == 131 then 131 else
  if v == 2691 then 263 else
  if v == 4893 then 4893 else
  if v == 5708 then 5708 else
  if v == 5709 then 5709 else
  if v == 5710 then 5710 else
  if v == 5711 then 5711 else
  if v == 5712 then 5712 else
  if v == 5713 then 5713 else
  if v == 5714 then 5714 else
  if v == 5715 then 5715 else
  if v == 5716 then 5716 else
  if v == 5717 then 5717 else
  if v == 5718 then 5718 else
  if v == 5719 then 5719 else
  if v == 5720 then 5720 else
  if v == 5721 then 5721 else
  if v == 5722 then 5722 else
  if v == 5723 then 5723 else
  if v == 5724 then 5724 else
  if v == 5725 then 5725 else
  if v == 5726 then 5726 else
  if v == 5727 then 5727 else
  if v == 5728 then 5728 else
  if v == 5729 then 5729 else
  if v == 10210 then 10233 else
  if v == 10217 then 10451 else
  if v == 10223 then 10558 else
  0

theorem localFormula_relabel :
    CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19600Direct.localFormula = localFormula := by
  rfl

theorem saved_local_unsat : CNF.Unsat localFormula := by
  rw [← localFormula_relabel]
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19600Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19868Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19898Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
open ClausePermutationTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19898
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 11447]

def hint000 : CNF.Clause Nat := [(5081, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint003 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint004 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint005 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint006 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint008 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint009 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint010 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint024 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint025 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint026 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint027 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint028 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint029 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint030 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint031 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint032 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint033 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint034 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint035 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint036 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint037 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint038 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint039 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint040 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint041 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint042 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint043 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint044 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint045 : CNF.Clause Nat := [(10278, false), (1678, false), (10878, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10278, false), (10878, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 1673 else
  if v == 67 then 1674 else
  if v == 68 then 1675 else
  if v == 69 then 1676 else
  if v == 70 then 1677 else
  if v == 71 then 1679 else
  if v == 72 then 1680 else
  if v == 73 then 1681 else
  if v == 74 then 1682 else
  if v == 75 then 1683 else
  if v == 76 then 1684 else
  if v == 77 then 1678 else
  if v == 78 then 1685 else
  if v == 79 then 1686 else
  if v == 80 then 1687 else
  if v == 81 then 1688 else
  if v == 82 then 1689 else
  if v == 83 then 1690 else
  if v == 84 then 1691 else
  if v == 85 then 1692 else
  if v == 86 then 1693 else
  if v == 87 then 1694 else
  if v == 4893 then 5047 else
  if v == 5485 then 5076 else
  if v == 5486 then 5077 else
  if v == 5487 then 5078 else
  if v == 5488 then 5079 else
  if v == 5489 then 5080 else
  if v == 5490 then 5082 else
  if v == 5491 then 5083 else
  if v == 5492 then 5084 else
  if v == 5493 then 5085 else
  if v == 5494 then 5086 else
  if v == 5495 then 5087 else
  if v == 5496 then 5081 else
  if v == 5497 then 5088 else
  if v == 5498 then 5089 else
  if v == 5499 then 5090 else
  if v == 5500 then 5091 else
  if v == 5501 then 5092 else
  if v == 5502 then 5093 else
  if v == 5503 then 5094 else
  if v == 5504 then 5095 else
  if v == 5505 then 5096 else
  if v == 5506 then 5097 else
  if v == 10313 then 10878 else
  if v == 10550 then 10278 else
  0

theorem localFormula_relabel_perm :
    (sortedFormula (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula)).Perm (sortedFormula localFormula) := by
  simp [sortedFormula, sortedClause, CNF.relabel,
    CNF.Clause.relabel, negUnits, rename,
    localFormula, savedHints, savedLearned,
    hint000, hint001, hint002,
    hint003, hint004, hint005,
    hint006, hint007, hint008,
    hint009, hint010, hint011,
    hint012, hint013, hint014,
    hint015, hint016, hint017,
    hint018, hint019, hint020,
    hint021, hint022, hint023,
    hint024, hint025, hint026,
    hint027, hint028, hint029,
    hint030, hint031, hint032,
    hint033, hint034, hint035,
    hint036, hint037, hint038,
    hint039, hint040, hint041,
    hint042, hint043, hint044,
    hint045, SavedStep19853Direct.localFormula, SavedStep19853Direct.savedHints,
    SavedStep19853Direct.savedLearned, SavedStep19853Direct.hint000, SavedStep19853Direct.hint001,
    SavedStep19853Direct.hint002, SavedStep19853Direct.hint003, SavedStep19853Direct.hint004,
    SavedStep19853Direct.hint005, SavedStep19853Direct.hint006, SavedStep19853Direct.hint007,
    SavedStep19853Direct.hint008, SavedStep19853Direct.hint009, SavedStep19853Direct.hint010,
    SavedStep19853Direct.hint011, SavedStep19853Direct.hint012, SavedStep19853Direct.hint013,
    SavedStep19853Direct.hint014, SavedStep19853Direct.hint015, SavedStep19853Direct.hint016,
    SavedStep19853Direct.hint017, SavedStep19853Direct.hint018, SavedStep19853Direct.hint019,
    SavedStep19853Direct.hint020, SavedStep19853Direct.hint021, SavedStep19853Direct.hint022,
    SavedStep19853Direct.hint023, SavedStep19853Direct.hint024, SavedStep19853Direct.hint025,
    SavedStep19853Direct.hint026, SavedStep19853Direct.hint027, SavedStep19853Direct.hint028,
    SavedStep19853Direct.hint029, SavedStep19853Direct.hint030, SavedStep19853Direct.hint031,
    SavedStep19853Direct.hint032, SavedStep19853Direct.hint033, SavedStep19853Direct.hint034,
    SavedStep19853Direct.hint035, SavedStep19853Direct.hint036, SavedStep19853Direct.hint037,
    SavedStep19853Direct.hint038, SavedStep19853Direct.hint039, SavedStep19853Direct.hint040,
    SavedStep19853Direct.hint041, SavedStep19853Direct.hint042, SavedStep19853Direct.hint043,
    SavedStep19853Direct.hint044, SavedStep19853Direct.hint045, List.mergeSort,
    List.merge] <;> decide +kernel

theorem localFormula_eval_eq (a : Nat → Bool) :
    CNF.eval a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) = CNF.eval a localFormula :=
  eval_eq_of_sorted_perm a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm

theorem saved_local_unsat : CNF.Unsat localFormula :=
  unsat_of_sorted_perm (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm
    (CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat)

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel_perm
#print axioms localFormula_eval_eq
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19898Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19899Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
open ClausePermutationTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19899
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 11448]

def hint000 : CNF.Clause Nat := [(5081, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint003 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint004 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint005 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint006 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint008 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint009 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint010 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint024 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint025 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint026 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint027 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint028 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint029 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint030 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint031 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint032 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint033 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint034 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint035 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint036 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint037 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint038 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint039 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint040 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint041 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint042 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint043 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint044 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint045 : CNF.Clause Nat := [(10279, false), (1678, false), (10884, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10279, false), (10884, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 1673 else
  if v == 67 then 1674 else
  if v == 68 then 1675 else
  if v == 69 then 1676 else
  if v == 70 then 1677 else
  if v == 71 then 1679 else
  if v == 72 then 1680 else
  if v == 73 then 1681 else
  if v == 74 then 1682 else
  if v == 75 then 1683 else
  if v == 76 then 1684 else
  if v == 77 then 1678 else
  if v == 78 then 1685 else
  if v == 79 then 1686 else
  if v == 80 then 1687 else
  if v == 81 then 1688 else
  if v == 82 then 1689 else
  if v == 83 then 1690 else
  if v == 84 then 1691 else
  if v == 85 then 1692 else
  if v == 86 then 1693 else
  if v == 87 then 1694 else
  if v == 4893 then 5047 else
  if v == 5485 then 5076 else
  if v == 5486 then 5077 else
  if v == 5487 then 5078 else
  if v == 5488 then 5079 else
  if v == 5489 then 5080 else
  if v == 5490 then 5082 else
  if v == 5491 then 5083 else
  if v == 5492 then 5084 else
  if v == 5493 then 5085 else
  if v == 5494 then 5086 else
  if v == 5495 then 5087 else
  if v == 5496 then 5081 else
  if v == 5497 then 5088 else
  if v == 5498 then 5089 else
  if v == 5499 then 5090 else
  if v == 5500 then 5091 else
  if v == 5501 then 5092 else
  if v == 5502 then 5093 else
  if v == 5503 then 5094 else
  if v == 5504 then 5095 else
  if v == 5505 then 5096 else
  if v == 5506 then 5097 else
  if v == 10313 then 10884 else
  if v == 10550 then 10279 else
  0

theorem localFormula_relabel_perm :
    (sortedFormula (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula)).Perm (sortedFormula localFormula) := by
  simp [sortedFormula, sortedClause, CNF.relabel,
    CNF.Clause.relabel, negUnits, rename,
    localFormula, savedHints, savedLearned,
    hint000, hint001, hint002,
    hint003, hint004, hint005,
    hint006, hint007, hint008,
    hint009, hint010, hint011,
    hint012, hint013, hint014,
    hint015, hint016, hint017,
    hint018, hint019, hint020,
    hint021, hint022, hint023,
    hint024, hint025, hint026,
    hint027, hint028, hint029,
    hint030, hint031, hint032,
    hint033, hint034, hint035,
    hint036, hint037, hint038,
    hint039, hint040, hint041,
    hint042, hint043, hint044,
    hint045, SavedStep19853Direct.localFormula, SavedStep19853Direct.savedHints,
    SavedStep19853Direct.savedLearned, SavedStep19853Direct.hint000, SavedStep19853Direct.hint001,
    SavedStep19853Direct.hint002, SavedStep19853Direct.hint003, SavedStep19853Direct.hint004,
    SavedStep19853Direct.hint005, SavedStep19853Direct.hint006, SavedStep19853Direct.hint007,
    SavedStep19853Direct.hint008, SavedStep19853Direct.hint009, SavedStep19853Direct.hint010,
    SavedStep19853Direct.hint011, SavedStep19853Direct.hint012, SavedStep19853Direct.hint013,
    SavedStep19853Direct.hint014, SavedStep19853Direct.hint015, SavedStep19853Direct.hint016,
    SavedStep19853Direct.hint017, SavedStep19853Direct.hint018, SavedStep19853Direct.hint019,
    SavedStep19853Direct.hint020, SavedStep19853Direct.hint021, SavedStep19853Direct.hint022,
    SavedStep19853Direct.hint023, SavedStep19853Direct.hint024, SavedStep19853Direct.hint025,
    SavedStep19853Direct.hint026, SavedStep19853Direct.hint027, SavedStep19853Direct.hint028,
    SavedStep19853Direct.hint029, SavedStep19853Direct.hint030, SavedStep19853Direct.hint031,
    SavedStep19853Direct.hint032, SavedStep19853Direct.hint033, SavedStep19853Direct.hint034,
    SavedStep19853Direct.hint035, SavedStep19853Direct.hint036, SavedStep19853Direct.hint037,
    SavedStep19853Direct.hint038, SavedStep19853Direct.hint039, SavedStep19853Direct.hint040,
    SavedStep19853Direct.hint041, SavedStep19853Direct.hint042, SavedStep19853Direct.hint043,
    SavedStep19853Direct.hint044, SavedStep19853Direct.hint045, List.mergeSort,
    List.merge] <;> decide +kernel

theorem localFormula_eval_eq (a : Nat → Bool) :
    CNF.eval a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) = CNF.eval a localFormula :=
  eval_eq_of_sorted_perm a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm

theorem saved_local_unsat : CNF.Unsat localFormula :=
  unsat_of_sorted_perm (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm
    (CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat)

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel_perm
#print axioms localFormula_eval_eq
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19899Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19900Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
open ClausePermutationTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19900
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 11449]

def hint000 : CNF.Clause Nat := [(5081, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint003 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint004 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint005 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint006 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint008 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint009 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint010 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint024 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint025 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint026 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint027 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint028 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint029 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint030 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint031 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint032 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint033 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint034 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint035 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint036 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint037 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint038 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint039 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint040 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint041 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint042 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint043 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint044 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint045 : CNF.Clause Nat := [(10280, false), (1678, false), (10885, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10280, false), (10885, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 1673 else
  if v == 67 then 1674 else
  if v == 68 then 1675 else
  if v == 69 then 1676 else
  if v == 70 then 1677 else
  if v == 71 then 1679 else
  if v == 72 then 1680 else
  if v == 73 then 1681 else
  if v == 74 then 1682 else
  if v == 75 then 1683 else
  if v == 76 then 1684 else
  if v == 77 then 1678 else
  if v == 78 then 1685 else
  if v == 79 then 1686 else
  if v == 80 then 1687 else
  if v == 81 then 1688 else
  if v == 82 then 1689 else
  if v == 83 then 1690 else
  if v == 84 then 1691 else
  if v == 85 then 1692 else
  if v == 86 then 1693 else
  if v == 87 then 1694 else
  if v == 4893 then 5047 else
  if v == 5485 then 5076 else
  if v == 5486 then 5077 else
  if v == 5487 then 5078 else
  if v == 5488 then 5079 else
  if v == 5489 then 5080 else
  if v == 5490 then 5082 else
  if v == 5491 then 5083 else
  if v == 5492 then 5084 else
  if v == 5493 then 5085 else
  if v == 5494 then 5086 else
  if v == 5495 then 5087 else
  if v == 5496 then 5081 else
  if v == 5497 then 5088 else
  if v == 5498 then 5089 else
  if v == 5499 then 5090 else
  if v == 5500 then 5091 else
  if v == 5501 then 5092 else
  if v == 5502 then 5093 else
  if v == 5503 then 5094 else
  if v == 5504 then 5095 else
  if v == 5505 then 5096 else
  if v == 5506 then 5097 else
  if v == 10313 then 10885 else
  if v == 10550 then 10280 else
  0

theorem localFormula_relabel_perm :
    (sortedFormula (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula)).Perm (sortedFormula localFormula) := by
  simp [sortedFormula, sortedClause, CNF.relabel,
    CNF.Clause.relabel, negUnits, rename,
    localFormula, savedHints, savedLearned,
    hint000, hint001, hint002,
    hint003, hint004, hint005,
    hint006, hint007, hint008,
    hint009, hint010, hint011,
    hint012, hint013, hint014,
    hint015, hint016, hint017,
    hint018, hint019, hint020,
    hint021, hint022, hint023,
    hint024, hint025, hint026,
    hint027, hint028, hint029,
    hint030, hint031, hint032,
    hint033, hint034, hint035,
    hint036, hint037, hint038,
    hint039, hint040, hint041,
    hint042, hint043, hint044,
    hint045, SavedStep19853Direct.localFormula, SavedStep19853Direct.savedHints,
    SavedStep19853Direct.savedLearned, SavedStep19853Direct.hint000, SavedStep19853Direct.hint001,
    SavedStep19853Direct.hint002, SavedStep19853Direct.hint003, SavedStep19853Direct.hint004,
    SavedStep19853Direct.hint005, SavedStep19853Direct.hint006, SavedStep19853Direct.hint007,
    SavedStep19853Direct.hint008, SavedStep19853Direct.hint009, SavedStep19853Direct.hint010,
    SavedStep19853Direct.hint011, SavedStep19853Direct.hint012, SavedStep19853Direct.hint013,
    SavedStep19853Direct.hint014, SavedStep19853Direct.hint015, SavedStep19853Direct.hint016,
    SavedStep19853Direct.hint017, SavedStep19853Direct.hint018, SavedStep19853Direct.hint019,
    SavedStep19853Direct.hint020, SavedStep19853Direct.hint021, SavedStep19853Direct.hint022,
    SavedStep19853Direct.hint023, SavedStep19853Direct.hint024, SavedStep19853Direct.hint025,
    SavedStep19853Direct.hint026, SavedStep19853Direct.hint027, SavedStep19853Direct.hint028,
    SavedStep19853Direct.hint029, SavedStep19853Direct.hint030, SavedStep19853Direct.hint031,
    SavedStep19853Direct.hint032, SavedStep19853Direct.hint033, SavedStep19853Direct.hint034,
    SavedStep19853Direct.hint035, SavedStep19853Direct.hint036, SavedStep19853Direct.hint037,
    SavedStep19853Direct.hint038, SavedStep19853Direct.hint039, SavedStep19853Direct.hint040,
    SavedStep19853Direct.hint041, SavedStep19853Direct.hint042, SavedStep19853Direct.hint043,
    SavedStep19853Direct.hint044, SavedStep19853Direct.hint045, List.mergeSort,
    List.merge] <;> decide +kernel

theorem localFormula_eval_eq (a : Nat → Bool) :
    CNF.eval a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) = CNF.eval a localFormula :=
  eval_eq_of_sorted_perm a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm

theorem saved_local_unsat : CNF.Unsat localFormula :=
  unsat_of_sorted_perm (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm
    (CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat)

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel_perm
#print axioms localFormula_eval_eq
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19900Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19901Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
open ClausePermutationTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19901
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 11450]

def hint000 : CNF.Clause Nat := [(5081, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint003 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint004 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint005 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint006 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint008 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint009 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint010 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint024 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint025 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint026 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint027 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint028 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint029 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint030 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint031 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint032 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint033 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint034 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint035 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint036 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint037 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint038 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint039 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint040 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint041 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint042 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint043 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint044 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint045 : CNF.Clause Nat := [(10281, false), (1678, false), (10888, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10281, false), (10888, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 1673 else
  if v == 67 then 1674 else
  if v == 68 then 1675 else
  if v == 69 then 1676 else
  if v == 70 then 1677 else
  if v == 71 then 1679 else
  if v == 72 then 1680 else
  if v == 73 then 1681 else
  if v == 74 then 1682 else
  if v == 75 then 1683 else
  if v == 76 then 1684 else
  if v == 77 then 1678 else
  if v == 78 then 1685 else
  if v == 79 then 1686 else
  if v == 80 then 1687 else
  if v == 81 then 1688 else
  if v == 82 then 1689 else
  if v == 83 then 1690 else
  if v == 84 then 1691 else
  if v == 85 then 1692 else
  if v == 86 then 1693 else
  if v == 87 then 1694 else
  if v == 4893 then 5047 else
  if v == 5485 then 5076 else
  if v == 5486 then 5077 else
  if v == 5487 then 5078 else
  if v == 5488 then 5079 else
  if v == 5489 then 5080 else
  if v == 5490 then 5082 else
  if v == 5491 then 5083 else
  if v == 5492 then 5084 else
  if v == 5493 then 5085 else
  if v == 5494 then 5086 else
  if v == 5495 then 5087 else
  if v == 5496 then 5081 else
  if v == 5497 then 5088 else
  if v == 5498 then 5089 else
  if v == 5499 then 5090 else
  if v == 5500 then 5091 else
  if v == 5501 then 5092 else
  if v == 5502 then 5093 else
  if v == 5503 then 5094 else
  if v == 5504 then 5095 else
  if v == 5505 then 5096 else
  if v == 5506 then 5097 else
  if v == 10313 then 10888 else
  if v == 10550 then 10281 else
  0

theorem localFormula_relabel_perm :
    (sortedFormula (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula)).Perm (sortedFormula localFormula) := by
  simp [sortedFormula, sortedClause, CNF.relabel,
    CNF.Clause.relabel, negUnits, rename,
    localFormula, savedHints, savedLearned,
    hint000, hint001, hint002,
    hint003, hint004, hint005,
    hint006, hint007, hint008,
    hint009, hint010, hint011,
    hint012, hint013, hint014,
    hint015, hint016, hint017,
    hint018, hint019, hint020,
    hint021, hint022, hint023,
    hint024, hint025, hint026,
    hint027, hint028, hint029,
    hint030, hint031, hint032,
    hint033, hint034, hint035,
    hint036, hint037, hint038,
    hint039, hint040, hint041,
    hint042, hint043, hint044,
    hint045, SavedStep19853Direct.localFormula, SavedStep19853Direct.savedHints,
    SavedStep19853Direct.savedLearned, SavedStep19853Direct.hint000, SavedStep19853Direct.hint001,
    SavedStep19853Direct.hint002, SavedStep19853Direct.hint003, SavedStep19853Direct.hint004,
    SavedStep19853Direct.hint005, SavedStep19853Direct.hint006, SavedStep19853Direct.hint007,
    SavedStep19853Direct.hint008, SavedStep19853Direct.hint009, SavedStep19853Direct.hint010,
    SavedStep19853Direct.hint011, SavedStep19853Direct.hint012, SavedStep19853Direct.hint013,
    SavedStep19853Direct.hint014, SavedStep19853Direct.hint015, SavedStep19853Direct.hint016,
    SavedStep19853Direct.hint017, SavedStep19853Direct.hint018, SavedStep19853Direct.hint019,
    SavedStep19853Direct.hint020, SavedStep19853Direct.hint021, SavedStep19853Direct.hint022,
    SavedStep19853Direct.hint023, SavedStep19853Direct.hint024, SavedStep19853Direct.hint025,
    SavedStep19853Direct.hint026, SavedStep19853Direct.hint027, SavedStep19853Direct.hint028,
    SavedStep19853Direct.hint029, SavedStep19853Direct.hint030, SavedStep19853Direct.hint031,
    SavedStep19853Direct.hint032, SavedStep19853Direct.hint033, SavedStep19853Direct.hint034,
    SavedStep19853Direct.hint035, SavedStep19853Direct.hint036, SavedStep19853Direct.hint037,
    SavedStep19853Direct.hint038, SavedStep19853Direct.hint039, SavedStep19853Direct.hint040,
    SavedStep19853Direct.hint041, SavedStep19853Direct.hint042, SavedStep19853Direct.hint043,
    SavedStep19853Direct.hint044, SavedStep19853Direct.hint045, List.mergeSort,
    List.merge] <;> decide +kernel

theorem localFormula_eval_eq (a : Nat → Bool) :
    CNF.eval a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) = CNF.eval a localFormula :=
  eval_eq_of_sorted_perm a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm

theorem saved_local_unsat : CNF.Unsat localFormula :=
  unsat_of_sorted_perm (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm
    (CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat)

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel_perm
#print axioms localFormula_eval_eq
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19901Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19902Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
open ClausePermutationTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19902
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 11451]

def hint000 : CNF.Clause Nat := [(5081, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint003 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint004 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint005 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint006 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint008 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint009 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint010 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint024 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint025 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint026 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint027 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint028 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint029 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint030 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint031 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint032 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint033 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint034 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint035 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint036 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint037 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint038 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint039 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint040 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint041 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint042 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint043 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint044 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint045 : CNF.Clause Nat := [(10282, false), (1678, false), (10891, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10282, false), (10891, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 1673 else
  if v == 67 then 1674 else
  if v == 68 then 1675 else
  if v == 69 then 1676 else
  if v == 70 then 1677 else
  if v == 71 then 1679 else
  if v == 72 then 1680 else
  if v == 73 then 1681 else
  if v == 74 then 1682 else
  if v == 75 then 1683 else
  if v == 76 then 1684 else
  if v == 77 then 1678 else
  if v == 78 then 1685 else
  if v == 79 then 1686 else
  if v == 80 then 1687 else
  if v == 81 then 1688 else
  if v == 82 then 1689 else
  if v == 83 then 1690 else
  if v == 84 then 1691 else
  if v == 85 then 1692 else
  if v == 86 then 1693 else
  if v == 87 then 1694 else
  if v == 4893 then 5047 else
  if v == 5485 then 5076 else
  if v == 5486 then 5077 else
  if v == 5487 then 5078 else
  if v == 5488 then 5079 else
  if v == 5489 then 5080 else
  if v == 5490 then 5082 else
  if v == 5491 then 5083 else
  if v == 5492 then 5084 else
  if v == 5493 then 5085 else
  if v == 5494 then 5086 else
  if v == 5495 then 5087 else
  if v == 5496 then 5081 else
  if v == 5497 then 5088 else
  if v == 5498 then 5089 else
  if v == 5499 then 5090 else
  if v == 5500 then 5091 else
  if v == 5501 then 5092 else
  if v == 5502 then 5093 else
  if v == 5503 then 5094 else
  if v == 5504 then 5095 else
  if v == 5505 then 5096 else
  if v == 5506 then 5097 else
  if v == 10313 then 10891 else
  if v == 10550 then 10282 else
  0

theorem localFormula_relabel_perm :
    (sortedFormula (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula)).Perm (sortedFormula localFormula) := by
  simp [sortedFormula, sortedClause, CNF.relabel,
    CNF.Clause.relabel, negUnits, rename,
    localFormula, savedHints, savedLearned,
    hint000, hint001, hint002,
    hint003, hint004, hint005,
    hint006, hint007, hint008,
    hint009, hint010, hint011,
    hint012, hint013, hint014,
    hint015, hint016, hint017,
    hint018, hint019, hint020,
    hint021, hint022, hint023,
    hint024, hint025, hint026,
    hint027, hint028, hint029,
    hint030, hint031, hint032,
    hint033, hint034, hint035,
    hint036, hint037, hint038,
    hint039, hint040, hint041,
    hint042, hint043, hint044,
    hint045, SavedStep19853Direct.localFormula, SavedStep19853Direct.savedHints,
    SavedStep19853Direct.savedLearned, SavedStep19853Direct.hint000, SavedStep19853Direct.hint001,
    SavedStep19853Direct.hint002, SavedStep19853Direct.hint003, SavedStep19853Direct.hint004,
    SavedStep19853Direct.hint005, SavedStep19853Direct.hint006, SavedStep19853Direct.hint007,
    SavedStep19853Direct.hint008, SavedStep19853Direct.hint009, SavedStep19853Direct.hint010,
    SavedStep19853Direct.hint011, SavedStep19853Direct.hint012, SavedStep19853Direct.hint013,
    SavedStep19853Direct.hint014, SavedStep19853Direct.hint015, SavedStep19853Direct.hint016,
    SavedStep19853Direct.hint017, SavedStep19853Direct.hint018, SavedStep19853Direct.hint019,
    SavedStep19853Direct.hint020, SavedStep19853Direct.hint021, SavedStep19853Direct.hint022,
    SavedStep19853Direct.hint023, SavedStep19853Direct.hint024, SavedStep19853Direct.hint025,
    SavedStep19853Direct.hint026, SavedStep19853Direct.hint027, SavedStep19853Direct.hint028,
    SavedStep19853Direct.hint029, SavedStep19853Direct.hint030, SavedStep19853Direct.hint031,
    SavedStep19853Direct.hint032, SavedStep19853Direct.hint033, SavedStep19853Direct.hint034,
    SavedStep19853Direct.hint035, SavedStep19853Direct.hint036, SavedStep19853Direct.hint037,
    SavedStep19853Direct.hint038, SavedStep19853Direct.hint039, SavedStep19853Direct.hint040,
    SavedStep19853Direct.hint041, SavedStep19853Direct.hint042, SavedStep19853Direct.hint043,
    SavedStep19853Direct.hint044, SavedStep19853Direct.hint045, List.mergeSort,
    List.merge] <;> decide +kernel

theorem localFormula_eval_eq (a : Nat → Bool) :
    CNF.eval a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) = CNF.eval a localFormula :=
  eval_eq_of_sorted_perm a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm

theorem saved_local_unsat : CNF.Unsat localFormula :=
  unsat_of_sorted_perm (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm
    (CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat)

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel_perm
#print axioms localFormula_eval_eq
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19902Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19903Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
open ClausePermutationTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19903
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 11452]

def hint000 : CNF.Clause Nat := [(5081, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint003 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint004 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint005 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint006 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint008 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint009 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint010 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint024 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint025 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint026 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint027 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint028 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint029 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint030 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint031 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint032 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint033 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint034 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint035 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint036 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint037 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint038 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint039 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint040 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint041 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint042 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint043 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint044 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint045 : CNF.Clause Nat := [(10283, false), (1678, false), (10893, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10283, false), (10893, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 1673 else
  if v == 67 then 1674 else
  if v == 68 then 1675 else
  if v == 69 then 1676 else
  if v == 70 then 1677 else
  if v == 71 then 1679 else
  if v == 72 then 1680 else
  if v == 73 then 1681 else
  if v == 74 then 1682 else
  if v == 75 then 1683 else
  if v == 76 then 1684 else
  if v == 77 then 1678 else
  if v == 78 then 1685 else
  if v == 79 then 1686 else
  if v == 80 then 1687 else
  if v == 81 then 1688 else
  if v == 82 then 1689 else
  if v == 83 then 1690 else
  if v == 84 then 1691 else
  if v == 85 then 1692 else
  if v == 86 then 1693 else
  if v == 87 then 1694 else
  if v == 4893 then 5047 else
  if v == 5485 then 5076 else
  if v == 5486 then 5077 else
  if v == 5487 then 5078 else
  if v == 5488 then 5079 else
  if v == 5489 then 5080 else
  if v == 5490 then 5082 else
  if v == 5491 then 5083 else
  if v == 5492 then 5084 else
  if v == 5493 then 5085 else
  if v == 5494 then 5086 else
  if v == 5495 then 5087 else
  if v == 5496 then 5081 else
  if v == 5497 then 5088 else
  if v == 5498 then 5089 else
  if v == 5499 then 5090 else
  if v == 5500 then 5091 else
  if v == 5501 then 5092 else
  if v == 5502 then 5093 else
  if v == 5503 then 5094 else
  if v == 5504 then 5095 else
  if v == 5505 then 5096 else
  if v == 5506 then 5097 else
  if v == 10313 then 10893 else
  if v == 10550 then 10283 else
  0

theorem localFormula_relabel_perm :
    (sortedFormula (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula)).Perm (sortedFormula localFormula) := by
  simp [sortedFormula, sortedClause, CNF.relabel,
    CNF.Clause.relabel, negUnits, rename,
    localFormula, savedHints, savedLearned,
    hint000, hint001, hint002,
    hint003, hint004, hint005,
    hint006, hint007, hint008,
    hint009, hint010, hint011,
    hint012, hint013, hint014,
    hint015, hint016, hint017,
    hint018, hint019, hint020,
    hint021, hint022, hint023,
    hint024, hint025, hint026,
    hint027, hint028, hint029,
    hint030, hint031, hint032,
    hint033, hint034, hint035,
    hint036, hint037, hint038,
    hint039, hint040, hint041,
    hint042, hint043, hint044,
    hint045, SavedStep19853Direct.localFormula, SavedStep19853Direct.savedHints,
    SavedStep19853Direct.savedLearned, SavedStep19853Direct.hint000, SavedStep19853Direct.hint001,
    SavedStep19853Direct.hint002, SavedStep19853Direct.hint003, SavedStep19853Direct.hint004,
    SavedStep19853Direct.hint005, SavedStep19853Direct.hint006, SavedStep19853Direct.hint007,
    SavedStep19853Direct.hint008, SavedStep19853Direct.hint009, SavedStep19853Direct.hint010,
    SavedStep19853Direct.hint011, SavedStep19853Direct.hint012, SavedStep19853Direct.hint013,
    SavedStep19853Direct.hint014, SavedStep19853Direct.hint015, SavedStep19853Direct.hint016,
    SavedStep19853Direct.hint017, SavedStep19853Direct.hint018, SavedStep19853Direct.hint019,
    SavedStep19853Direct.hint020, SavedStep19853Direct.hint021, SavedStep19853Direct.hint022,
    SavedStep19853Direct.hint023, SavedStep19853Direct.hint024, SavedStep19853Direct.hint025,
    SavedStep19853Direct.hint026, SavedStep19853Direct.hint027, SavedStep19853Direct.hint028,
    SavedStep19853Direct.hint029, SavedStep19853Direct.hint030, SavedStep19853Direct.hint031,
    SavedStep19853Direct.hint032, SavedStep19853Direct.hint033, SavedStep19853Direct.hint034,
    SavedStep19853Direct.hint035, SavedStep19853Direct.hint036, SavedStep19853Direct.hint037,
    SavedStep19853Direct.hint038, SavedStep19853Direct.hint039, SavedStep19853Direct.hint040,
    SavedStep19853Direct.hint041, SavedStep19853Direct.hint042, SavedStep19853Direct.hint043,
    SavedStep19853Direct.hint044, SavedStep19853Direct.hint045, List.mergeSort,
    List.merge] <;> decide +kernel

theorem localFormula_eval_eq (a : Nat → Bool) :
    CNF.eval a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) = CNF.eval a localFormula :=
  eval_eq_of_sorted_perm a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm

theorem saved_local_unsat : CNF.Unsat localFormula :=
  unsat_of_sorted_perm (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm
    (CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat)

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel_perm
#print axioms localFormula_eval_eq
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19903Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19904Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
open ClausePermutationTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19904
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 11453]

def hint000 : CNF.Clause Nat := [(5081, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint003 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint004 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint005 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint006 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint008 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint009 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint010 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint024 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint025 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint026 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint027 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint028 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint029 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint030 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint031 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint032 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint033 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint034 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint035 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint036 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint037 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint038 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint039 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint040 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint041 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint042 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint043 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint044 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint045 : CNF.Clause Nat := [(10284, false), (1678, false), (10896, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10284, false), (10896, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 1673 else
  if v == 67 then 1674 else
  if v == 68 then 1675 else
  if v == 69 then 1676 else
  if v == 70 then 1677 else
  if v == 71 then 1679 else
  if v == 72 then 1680 else
  if v == 73 then 1681 else
  if v == 74 then 1682 else
  if v == 75 then 1683 else
  if v == 76 then 1684 else
  if v == 77 then 1678 else
  if v == 78 then 1685 else
  if v == 79 then 1686 else
  if v == 80 then 1687 else
  if v == 81 then 1688 else
  if v == 82 then 1689 else
  if v == 83 then 1690 else
  if v == 84 then 1691 else
  if v == 85 then 1692 else
  if v == 86 then 1693 else
  if v == 87 then 1694 else
  if v == 4893 then 5047 else
  if v == 5485 then 5076 else
  if v == 5486 then 5077 else
  if v == 5487 then 5078 else
  if v == 5488 then 5079 else
  if v == 5489 then 5080 else
  if v == 5490 then 5082 else
  if v == 5491 then 5083 else
  if v == 5492 then 5084 else
  if v == 5493 then 5085 else
  if v == 5494 then 5086 else
  if v == 5495 then 5087 else
  if v == 5496 then 5081 else
  if v == 5497 then 5088 else
  if v == 5498 then 5089 else
  if v == 5499 then 5090 else
  if v == 5500 then 5091 else
  if v == 5501 then 5092 else
  if v == 5502 then 5093 else
  if v == 5503 then 5094 else
  if v == 5504 then 5095 else
  if v == 5505 then 5096 else
  if v == 5506 then 5097 else
  if v == 10313 then 10896 else
  if v == 10550 then 10284 else
  0

theorem localFormula_relabel_perm :
    (sortedFormula (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula)).Perm (sortedFormula localFormula) := by
  simp [sortedFormula, sortedClause, CNF.relabel,
    CNF.Clause.relabel, negUnits, rename,
    localFormula, savedHints, savedLearned,
    hint000, hint001, hint002,
    hint003, hint004, hint005,
    hint006, hint007, hint008,
    hint009, hint010, hint011,
    hint012, hint013, hint014,
    hint015, hint016, hint017,
    hint018, hint019, hint020,
    hint021, hint022, hint023,
    hint024, hint025, hint026,
    hint027, hint028, hint029,
    hint030, hint031, hint032,
    hint033, hint034, hint035,
    hint036, hint037, hint038,
    hint039, hint040, hint041,
    hint042, hint043, hint044,
    hint045, SavedStep19853Direct.localFormula, SavedStep19853Direct.savedHints,
    SavedStep19853Direct.savedLearned, SavedStep19853Direct.hint000, SavedStep19853Direct.hint001,
    SavedStep19853Direct.hint002, SavedStep19853Direct.hint003, SavedStep19853Direct.hint004,
    SavedStep19853Direct.hint005, SavedStep19853Direct.hint006, SavedStep19853Direct.hint007,
    SavedStep19853Direct.hint008, SavedStep19853Direct.hint009, SavedStep19853Direct.hint010,
    SavedStep19853Direct.hint011, SavedStep19853Direct.hint012, SavedStep19853Direct.hint013,
    SavedStep19853Direct.hint014, SavedStep19853Direct.hint015, SavedStep19853Direct.hint016,
    SavedStep19853Direct.hint017, SavedStep19853Direct.hint018, SavedStep19853Direct.hint019,
    SavedStep19853Direct.hint020, SavedStep19853Direct.hint021, SavedStep19853Direct.hint022,
    SavedStep19853Direct.hint023, SavedStep19853Direct.hint024, SavedStep19853Direct.hint025,
    SavedStep19853Direct.hint026, SavedStep19853Direct.hint027, SavedStep19853Direct.hint028,
    SavedStep19853Direct.hint029, SavedStep19853Direct.hint030, SavedStep19853Direct.hint031,
    SavedStep19853Direct.hint032, SavedStep19853Direct.hint033, SavedStep19853Direct.hint034,
    SavedStep19853Direct.hint035, SavedStep19853Direct.hint036, SavedStep19853Direct.hint037,
    SavedStep19853Direct.hint038, SavedStep19853Direct.hint039, SavedStep19853Direct.hint040,
    SavedStep19853Direct.hint041, SavedStep19853Direct.hint042, SavedStep19853Direct.hint043,
    SavedStep19853Direct.hint044, SavedStep19853Direct.hint045, List.mergeSort,
    List.merge] <;> decide +kernel

theorem localFormula_eval_eq (a : Nat → Bool) :
    CNF.eval a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) = CNF.eval a localFormula :=
  eval_eq_of_sorted_perm a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm

theorem saved_local_unsat : CNF.Unsat localFormula :=
  unsat_of_sorted_perm (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm
    (CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat)

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel_perm
#print axioms localFormula_eval_eq
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19904Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19905Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
open ClausePermutationTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19905
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 11454]

def hint000 : CNF.Clause Nat := [(5081, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint003 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint004 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint005 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint006 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint008 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint009 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint010 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint024 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint025 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint026 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint027 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint028 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint029 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint030 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint031 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint032 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint033 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint034 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint035 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint036 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint037 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint038 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint039 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint040 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint041 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint042 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint043 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint044 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint045 : CNF.Clause Nat := [(10285, false), (1678, false), (10899, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10285, false), (10899, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 1673 else
  if v == 67 then 1674 else
  if v == 68 then 1675 else
  if v == 69 then 1676 else
  if v == 70 then 1677 else
  if v == 71 then 1679 else
  if v == 72 then 1680 else
  if v == 73 then 1681 else
  if v == 74 then 1682 else
  if v == 75 then 1683 else
  if v == 76 then 1684 else
  if v == 77 then 1678 else
  if v == 78 then 1685 else
  if v == 79 then 1686 else
  if v == 80 then 1687 else
  if v == 81 then 1688 else
  if v == 82 then 1689 else
  if v == 83 then 1690 else
  if v == 84 then 1691 else
  if v == 85 then 1692 else
  if v == 86 then 1693 else
  if v == 87 then 1694 else
  if v == 4893 then 5047 else
  if v == 5485 then 5076 else
  if v == 5486 then 5077 else
  if v == 5487 then 5078 else
  if v == 5488 then 5079 else
  if v == 5489 then 5080 else
  if v == 5490 then 5082 else
  if v == 5491 then 5083 else
  if v == 5492 then 5084 else
  if v == 5493 then 5085 else
  if v == 5494 then 5086 else
  if v == 5495 then 5087 else
  if v == 5496 then 5081 else
  if v == 5497 then 5088 else
  if v == 5498 then 5089 else
  if v == 5499 then 5090 else
  if v == 5500 then 5091 else
  if v == 5501 then 5092 else
  if v == 5502 then 5093 else
  if v == 5503 then 5094 else
  if v == 5504 then 5095 else
  if v == 5505 then 5096 else
  if v == 5506 then 5097 else
  if v == 10313 then 10899 else
  if v == 10550 then 10285 else
  0

theorem localFormula_relabel_perm :
    (sortedFormula (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula)).Perm (sortedFormula localFormula) := by
  simp [sortedFormula, sortedClause, CNF.relabel,
    CNF.Clause.relabel, negUnits, rename,
    localFormula, savedHints, savedLearned,
    hint000, hint001, hint002,
    hint003, hint004, hint005,
    hint006, hint007, hint008,
    hint009, hint010, hint011,
    hint012, hint013, hint014,
    hint015, hint016, hint017,
    hint018, hint019, hint020,
    hint021, hint022, hint023,
    hint024, hint025, hint026,
    hint027, hint028, hint029,
    hint030, hint031, hint032,
    hint033, hint034, hint035,
    hint036, hint037, hint038,
    hint039, hint040, hint041,
    hint042, hint043, hint044,
    hint045, SavedStep19853Direct.localFormula, SavedStep19853Direct.savedHints,
    SavedStep19853Direct.savedLearned, SavedStep19853Direct.hint000, SavedStep19853Direct.hint001,
    SavedStep19853Direct.hint002, SavedStep19853Direct.hint003, SavedStep19853Direct.hint004,
    SavedStep19853Direct.hint005, SavedStep19853Direct.hint006, SavedStep19853Direct.hint007,
    SavedStep19853Direct.hint008, SavedStep19853Direct.hint009, SavedStep19853Direct.hint010,
    SavedStep19853Direct.hint011, SavedStep19853Direct.hint012, SavedStep19853Direct.hint013,
    SavedStep19853Direct.hint014, SavedStep19853Direct.hint015, SavedStep19853Direct.hint016,
    SavedStep19853Direct.hint017, SavedStep19853Direct.hint018, SavedStep19853Direct.hint019,
    SavedStep19853Direct.hint020, SavedStep19853Direct.hint021, SavedStep19853Direct.hint022,
    SavedStep19853Direct.hint023, SavedStep19853Direct.hint024, SavedStep19853Direct.hint025,
    SavedStep19853Direct.hint026, SavedStep19853Direct.hint027, SavedStep19853Direct.hint028,
    SavedStep19853Direct.hint029, SavedStep19853Direct.hint030, SavedStep19853Direct.hint031,
    SavedStep19853Direct.hint032, SavedStep19853Direct.hint033, SavedStep19853Direct.hint034,
    SavedStep19853Direct.hint035, SavedStep19853Direct.hint036, SavedStep19853Direct.hint037,
    SavedStep19853Direct.hint038, SavedStep19853Direct.hint039, SavedStep19853Direct.hint040,
    SavedStep19853Direct.hint041, SavedStep19853Direct.hint042, SavedStep19853Direct.hint043,
    SavedStep19853Direct.hint044, SavedStep19853Direct.hint045, List.mergeSort,
    List.merge] <;> decide +kernel

theorem localFormula_eval_eq (a : Nat → Bool) :
    CNF.eval a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) = CNF.eval a localFormula :=
  eval_eq_of_sorted_perm a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm

theorem saved_local_unsat : CNF.Unsat localFormula :=
  unsat_of_sorted_perm (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm
    (CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat)

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel_perm
#print axioms localFormula_eval_eq
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19905Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19906Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
open ClausePermutationTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19906
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 11455]

def hint000 : CNF.Clause Nat := [(5081, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint003 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint004 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint005 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint006 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint008 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint009 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint010 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint024 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint025 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint026 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint027 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint028 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint029 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint030 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint031 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint032 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint033 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint034 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint035 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint036 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint037 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint038 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint039 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint040 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint041 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint042 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint043 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint044 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint045 : CNF.Clause Nat := [(10286, false), (1678, false), (10901, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10286, false), (10901, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 1673 else
  if v == 67 then 1674 else
  if v == 68 then 1675 else
  if v == 69 then 1676 else
  if v == 70 then 1677 else
  if v == 71 then 1679 else
  if v == 72 then 1680 else
  if v == 73 then 1681 else
  if v == 74 then 1682 else
  if v == 75 then 1683 else
  if v == 76 then 1684 else
  if v == 77 then 1678 else
  if v == 78 then 1685 else
  if v == 79 then 1686 else
  if v == 80 then 1687 else
  if v == 81 then 1688 else
  if v == 82 then 1689 else
  if v == 83 then 1690 else
  if v == 84 then 1691 else
  if v == 85 then 1692 else
  if v == 86 then 1693 else
  if v == 87 then 1694 else
  if v == 4893 then 5047 else
  if v == 5485 then 5076 else
  if v == 5486 then 5077 else
  if v == 5487 then 5078 else
  if v == 5488 then 5079 else
  if v == 5489 then 5080 else
  if v == 5490 then 5082 else
  if v == 5491 then 5083 else
  if v == 5492 then 5084 else
  if v == 5493 then 5085 else
  if v == 5494 then 5086 else
  if v == 5495 then 5087 else
  if v == 5496 then 5081 else
  if v == 5497 then 5088 else
  if v == 5498 then 5089 else
  if v == 5499 then 5090 else
  if v == 5500 then 5091 else
  if v == 5501 then 5092 else
  if v == 5502 then 5093 else
  if v == 5503 then 5094 else
  if v == 5504 then 5095 else
  if v == 5505 then 5096 else
  if v == 5506 then 5097 else
  if v == 10313 then 10901 else
  if v == 10550 then 10286 else
  0

theorem localFormula_relabel_perm :
    (sortedFormula (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula)).Perm (sortedFormula localFormula) := by
  simp [sortedFormula, sortedClause, CNF.relabel,
    CNF.Clause.relabel, negUnits, rename,
    localFormula, savedHints, savedLearned,
    hint000, hint001, hint002,
    hint003, hint004, hint005,
    hint006, hint007, hint008,
    hint009, hint010, hint011,
    hint012, hint013, hint014,
    hint015, hint016, hint017,
    hint018, hint019, hint020,
    hint021, hint022, hint023,
    hint024, hint025, hint026,
    hint027, hint028, hint029,
    hint030, hint031, hint032,
    hint033, hint034, hint035,
    hint036, hint037, hint038,
    hint039, hint040, hint041,
    hint042, hint043, hint044,
    hint045, SavedStep19853Direct.localFormula, SavedStep19853Direct.savedHints,
    SavedStep19853Direct.savedLearned, SavedStep19853Direct.hint000, SavedStep19853Direct.hint001,
    SavedStep19853Direct.hint002, SavedStep19853Direct.hint003, SavedStep19853Direct.hint004,
    SavedStep19853Direct.hint005, SavedStep19853Direct.hint006, SavedStep19853Direct.hint007,
    SavedStep19853Direct.hint008, SavedStep19853Direct.hint009, SavedStep19853Direct.hint010,
    SavedStep19853Direct.hint011, SavedStep19853Direct.hint012, SavedStep19853Direct.hint013,
    SavedStep19853Direct.hint014, SavedStep19853Direct.hint015, SavedStep19853Direct.hint016,
    SavedStep19853Direct.hint017, SavedStep19853Direct.hint018, SavedStep19853Direct.hint019,
    SavedStep19853Direct.hint020, SavedStep19853Direct.hint021, SavedStep19853Direct.hint022,
    SavedStep19853Direct.hint023, SavedStep19853Direct.hint024, SavedStep19853Direct.hint025,
    SavedStep19853Direct.hint026, SavedStep19853Direct.hint027, SavedStep19853Direct.hint028,
    SavedStep19853Direct.hint029, SavedStep19853Direct.hint030, SavedStep19853Direct.hint031,
    SavedStep19853Direct.hint032, SavedStep19853Direct.hint033, SavedStep19853Direct.hint034,
    SavedStep19853Direct.hint035, SavedStep19853Direct.hint036, SavedStep19853Direct.hint037,
    SavedStep19853Direct.hint038, SavedStep19853Direct.hint039, SavedStep19853Direct.hint040,
    SavedStep19853Direct.hint041, SavedStep19853Direct.hint042, SavedStep19853Direct.hint043,
    SavedStep19853Direct.hint044, SavedStep19853Direct.hint045, List.mergeSort,
    List.merge] <;> decide +kernel

theorem localFormula_eval_eq (a : Nat → Bool) :
    CNF.eval a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) = CNF.eval a localFormula :=
  eval_eq_of_sorted_perm a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm

theorem saved_local_unsat : CNF.Unsat localFormula :=
  unsat_of_sorted_perm (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm
    (CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat)

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel_perm
#print axioms localFormula_eval_eq
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19906Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19907Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
open ClausePermutationTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19907
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 11456]

def hint000 : CNF.Clause Nat := [(5081, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint003 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint004 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint005 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint006 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint008 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint009 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint010 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint024 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint025 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint026 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint027 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint028 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint029 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint030 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint031 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint032 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint033 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint034 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint035 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint036 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint037 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint038 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint039 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint040 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint041 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint042 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint043 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint044 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint045 : CNF.Clause Nat := [(10287, false), (1678, false), (10905, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10287, false), (10905, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 1673 else
  if v == 67 then 1674 else
  if v == 68 then 1675 else
  if v == 69 then 1676 else
  if v == 70 then 1677 else
  if v == 71 then 1679 else
  if v == 72 then 1680 else
  if v == 73 then 1681 else
  if v == 74 then 1682 else
  if v == 75 then 1683 else
  if v == 76 then 1684 else
  if v == 77 then 1678 else
  if v == 78 then 1685 else
  if v == 79 then 1686 else
  if v == 80 then 1687 else
  if v == 81 then 1688 else
  if v == 82 then 1689 else
  if v == 83 then 1690 else
  if v == 84 then 1691 else
  if v == 85 then 1692 else
  if v == 86 then 1693 else
  if v == 87 then 1694 else
  if v == 4893 then 5047 else
  if v == 5485 then 5076 else
  if v == 5486 then 5077 else
  if v == 5487 then 5078 else
  if v == 5488 then 5079 else
  if v == 5489 then 5080 else
  if v == 5490 then 5082 else
  if v == 5491 then 5083 else
  if v == 5492 then 5084 else
  if v == 5493 then 5085 else
  if v == 5494 then 5086 else
  if v == 5495 then 5087 else
  if v == 5496 then 5081 else
  if v == 5497 then 5088 else
  if v == 5498 then 5089 else
  if v == 5499 then 5090 else
  if v == 5500 then 5091 else
  if v == 5501 then 5092 else
  if v == 5502 then 5093 else
  if v == 5503 then 5094 else
  if v == 5504 then 5095 else
  if v == 5505 then 5096 else
  if v == 5506 then 5097 else
  if v == 10313 then 10905 else
  if v == 10550 then 10287 else
  0

theorem localFormula_relabel_perm :
    (sortedFormula (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula)).Perm (sortedFormula localFormula) := by
  simp [sortedFormula, sortedClause, CNF.relabel,
    CNF.Clause.relabel, negUnits, rename,
    localFormula, savedHints, savedLearned,
    hint000, hint001, hint002,
    hint003, hint004, hint005,
    hint006, hint007, hint008,
    hint009, hint010, hint011,
    hint012, hint013, hint014,
    hint015, hint016, hint017,
    hint018, hint019, hint020,
    hint021, hint022, hint023,
    hint024, hint025, hint026,
    hint027, hint028, hint029,
    hint030, hint031, hint032,
    hint033, hint034, hint035,
    hint036, hint037, hint038,
    hint039, hint040, hint041,
    hint042, hint043, hint044,
    hint045, SavedStep19853Direct.localFormula, SavedStep19853Direct.savedHints,
    SavedStep19853Direct.savedLearned, SavedStep19853Direct.hint000, SavedStep19853Direct.hint001,
    SavedStep19853Direct.hint002, SavedStep19853Direct.hint003, SavedStep19853Direct.hint004,
    SavedStep19853Direct.hint005, SavedStep19853Direct.hint006, SavedStep19853Direct.hint007,
    SavedStep19853Direct.hint008, SavedStep19853Direct.hint009, SavedStep19853Direct.hint010,
    SavedStep19853Direct.hint011, SavedStep19853Direct.hint012, SavedStep19853Direct.hint013,
    SavedStep19853Direct.hint014, SavedStep19853Direct.hint015, SavedStep19853Direct.hint016,
    SavedStep19853Direct.hint017, SavedStep19853Direct.hint018, SavedStep19853Direct.hint019,
    SavedStep19853Direct.hint020, SavedStep19853Direct.hint021, SavedStep19853Direct.hint022,
    SavedStep19853Direct.hint023, SavedStep19853Direct.hint024, SavedStep19853Direct.hint025,
    SavedStep19853Direct.hint026, SavedStep19853Direct.hint027, SavedStep19853Direct.hint028,
    SavedStep19853Direct.hint029, SavedStep19853Direct.hint030, SavedStep19853Direct.hint031,
    SavedStep19853Direct.hint032, SavedStep19853Direct.hint033, SavedStep19853Direct.hint034,
    SavedStep19853Direct.hint035, SavedStep19853Direct.hint036, SavedStep19853Direct.hint037,
    SavedStep19853Direct.hint038, SavedStep19853Direct.hint039, SavedStep19853Direct.hint040,
    SavedStep19853Direct.hint041, SavedStep19853Direct.hint042, SavedStep19853Direct.hint043,
    SavedStep19853Direct.hint044, SavedStep19853Direct.hint045, List.mergeSort,
    List.merge] <;> decide +kernel

theorem localFormula_eval_eq (a : Nat → Bool) :
    CNF.eval a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) = CNF.eval a localFormula :=
  eval_eq_of_sorted_perm a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm

theorem saved_local_unsat : CNF.Unsat localFormula :=
  unsat_of_sorted_perm (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm
    (CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat)

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel_perm
#print axioms localFormula_eval_eq
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19907Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19908Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
open ClausePermutationTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19908
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 11457]

def hint000 : CNF.Clause Nat := [(5081, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint003 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint004 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint005 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint006 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint008 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint009 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint010 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint024 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint025 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint026 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint027 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint028 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint029 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint030 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint031 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint032 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint033 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint034 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint035 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint036 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint037 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint038 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint039 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint040 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint041 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint042 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint043 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint044 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint045 : CNF.Clause Nat := [(10288, false), (1678, false), (10909, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10288, false), (10909, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 1673 else
  if v == 67 then 1674 else
  if v == 68 then 1675 else
  if v == 69 then 1676 else
  if v == 70 then 1677 else
  if v == 71 then 1679 else
  if v == 72 then 1680 else
  if v == 73 then 1681 else
  if v == 74 then 1682 else
  if v == 75 then 1683 else
  if v == 76 then 1684 else
  if v == 77 then 1678 else
  if v == 78 then 1685 else
  if v == 79 then 1686 else
  if v == 80 then 1687 else
  if v == 81 then 1688 else
  if v == 82 then 1689 else
  if v == 83 then 1690 else
  if v == 84 then 1691 else
  if v == 85 then 1692 else
  if v == 86 then 1693 else
  if v == 87 then 1694 else
  if v == 4893 then 5047 else
  if v == 5485 then 5076 else
  if v == 5486 then 5077 else
  if v == 5487 then 5078 else
  if v == 5488 then 5079 else
  if v == 5489 then 5080 else
  if v == 5490 then 5082 else
  if v == 5491 then 5083 else
  if v == 5492 then 5084 else
  if v == 5493 then 5085 else
  if v == 5494 then 5086 else
  if v == 5495 then 5087 else
  if v == 5496 then 5081 else
  if v == 5497 then 5088 else
  if v == 5498 then 5089 else
  if v == 5499 then 5090 else
  if v == 5500 then 5091 else
  if v == 5501 then 5092 else
  if v == 5502 then 5093 else
  if v == 5503 then 5094 else
  if v == 5504 then 5095 else
  if v == 5505 then 5096 else
  if v == 5506 then 5097 else
  if v == 10313 then 10909 else
  if v == 10550 then 10288 else
  0

theorem localFormula_relabel_perm :
    (sortedFormula (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula)).Perm (sortedFormula localFormula) := by
  simp [sortedFormula, sortedClause, CNF.relabel,
    CNF.Clause.relabel, negUnits, rename,
    localFormula, savedHints, savedLearned,
    hint000, hint001, hint002,
    hint003, hint004, hint005,
    hint006, hint007, hint008,
    hint009, hint010, hint011,
    hint012, hint013, hint014,
    hint015, hint016, hint017,
    hint018, hint019, hint020,
    hint021, hint022, hint023,
    hint024, hint025, hint026,
    hint027, hint028, hint029,
    hint030, hint031, hint032,
    hint033, hint034, hint035,
    hint036, hint037, hint038,
    hint039, hint040, hint041,
    hint042, hint043, hint044,
    hint045, SavedStep19853Direct.localFormula, SavedStep19853Direct.savedHints,
    SavedStep19853Direct.savedLearned, SavedStep19853Direct.hint000, SavedStep19853Direct.hint001,
    SavedStep19853Direct.hint002, SavedStep19853Direct.hint003, SavedStep19853Direct.hint004,
    SavedStep19853Direct.hint005, SavedStep19853Direct.hint006, SavedStep19853Direct.hint007,
    SavedStep19853Direct.hint008, SavedStep19853Direct.hint009, SavedStep19853Direct.hint010,
    SavedStep19853Direct.hint011, SavedStep19853Direct.hint012, SavedStep19853Direct.hint013,
    SavedStep19853Direct.hint014, SavedStep19853Direct.hint015, SavedStep19853Direct.hint016,
    SavedStep19853Direct.hint017, SavedStep19853Direct.hint018, SavedStep19853Direct.hint019,
    SavedStep19853Direct.hint020, SavedStep19853Direct.hint021, SavedStep19853Direct.hint022,
    SavedStep19853Direct.hint023, SavedStep19853Direct.hint024, SavedStep19853Direct.hint025,
    SavedStep19853Direct.hint026, SavedStep19853Direct.hint027, SavedStep19853Direct.hint028,
    SavedStep19853Direct.hint029, SavedStep19853Direct.hint030, SavedStep19853Direct.hint031,
    SavedStep19853Direct.hint032, SavedStep19853Direct.hint033, SavedStep19853Direct.hint034,
    SavedStep19853Direct.hint035, SavedStep19853Direct.hint036, SavedStep19853Direct.hint037,
    SavedStep19853Direct.hint038, SavedStep19853Direct.hint039, SavedStep19853Direct.hint040,
    SavedStep19853Direct.hint041, SavedStep19853Direct.hint042, SavedStep19853Direct.hint043,
    SavedStep19853Direct.hint044, SavedStep19853Direct.hint045, List.mergeSort,
    List.merge] <;> decide +kernel

theorem localFormula_eval_eq (a : Nat → Bool) :
    CNF.eval a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) = CNF.eval a localFormula :=
  eval_eq_of_sorted_perm a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm

theorem saved_local_unsat : CNF.Unsat localFormula :=
  unsat_of_sorted_perm (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm
    (CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat)

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel_perm
#print axioms localFormula_eval_eq
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19908Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19909Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
open ClausePermutationTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19909
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 11458]

def hint000 : CNF.Clause Nat := [(5081, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint003 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint004 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint005 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint006 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint008 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint009 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint010 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint024 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint025 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint026 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint027 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint028 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint029 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint030 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint031 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint032 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint033 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint034 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint035 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint036 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint037 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint038 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint039 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint040 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint041 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint042 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint043 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint044 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint045 : CNF.Clause Nat := [(10289, false), (1678, false), (10911, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10289, false), (10911, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 1673 else
  if v == 67 then 1674 else
  if v == 68 then 1675 else
  if v == 69 then 1676 else
  if v == 70 then 1677 else
  if v == 71 then 1679 else
  if v == 72 then 1680 else
  if v == 73 then 1681 else
  if v == 74 then 1682 else
  if v == 75 then 1683 else
  if v == 76 then 1684 else
  if v == 77 then 1678 else
  if v == 78 then 1685 else
  if v == 79 then 1686 else
  if v == 80 then 1687 else
  if v == 81 then 1688 else
  if v == 82 then 1689 else
  if v == 83 then 1690 else
  if v == 84 then 1691 else
  if v == 85 then 1692 else
  if v == 86 then 1693 else
  if v == 87 then 1694 else
  if v == 4893 then 5047 else
  if v == 5485 then 5076 else
  if v == 5486 then 5077 else
  if v == 5487 then 5078 else
  if v == 5488 then 5079 else
  if v == 5489 then 5080 else
  if v == 5490 then 5082 else
  if v == 5491 then 5083 else
  if v == 5492 then 5084 else
  if v == 5493 then 5085 else
  if v == 5494 then 5086 else
  if v == 5495 then 5087 else
  if v == 5496 then 5081 else
  if v == 5497 then 5088 else
  if v == 5498 then 5089 else
  if v == 5499 then 5090 else
  if v == 5500 then 5091 else
  if v == 5501 then 5092 else
  if v == 5502 then 5093 else
  if v == 5503 then 5094 else
  if v == 5504 then 5095 else
  if v == 5505 then 5096 else
  if v == 5506 then 5097 else
  if v == 10313 then 10911 else
  if v == 10550 then 10289 else
  0

theorem localFormula_relabel_perm :
    (sortedFormula (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula)).Perm (sortedFormula localFormula) := by
  simp [sortedFormula, sortedClause, CNF.relabel,
    CNF.Clause.relabel, negUnits, rename,
    localFormula, savedHints, savedLearned,
    hint000, hint001, hint002,
    hint003, hint004, hint005,
    hint006, hint007, hint008,
    hint009, hint010, hint011,
    hint012, hint013, hint014,
    hint015, hint016, hint017,
    hint018, hint019, hint020,
    hint021, hint022, hint023,
    hint024, hint025, hint026,
    hint027, hint028, hint029,
    hint030, hint031, hint032,
    hint033, hint034, hint035,
    hint036, hint037, hint038,
    hint039, hint040, hint041,
    hint042, hint043, hint044,
    hint045, SavedStep19853Direct.localFormula, SavedStep19853Direct.savedHints,
    SavedStep19853Direct.savedLearned, SavedStep19853Direct.hint000, SavedStep19853Direct.hint001,
    SavedStep19853Direct.hint002, SavedStep19853Direct.hint003, SavedStep19853Direct.hint004,
    SavedStep19853Direct.hint005, SavedStep19853Direct.hint006, SavedStep19853Direct.hint007,
    SavedStep19853Direct.hint008, SavedStep19853Direct.hint009, SavedStep19853Direct.hint010,
    SavedStep19853Direct.hint011, SavedStep19853Direct.hint012, SavedStep19853Direct.hint013,
    SavedStep19853Direct.hint014, SavedStep19853Direct.hint015, SavedStep19853Direct.hint016,
    SavedStep19853Direct.hint017, SavedStep19853Direct.hint018, SavedStep19853Direct.hint019,
    SavedStep19853Direct.hint020, SavedStep19853Direct.hint021, SavedStep19853Direct.hint022,
    SavedStep19853Direct.hint023, SavedStep19853Direct.hint024, SavedStep19853Direct.hint025,
    SavedStep19853Direct.hint026, SavedStep19853Direct.hint027, SavedStep19853Direct.hint028,
    SavedStep19853Direct.hint029, SavedStep19853Direct.hint030, SavedStep19853Direct.hint031,
    SavedStep19853Direct.hint032, SavedStep19853Direct.hint033, SavedStep19853Direct.hint034,
    SavedStep19853Direct.hint035, SavedStep19853Direct.hint036, SavedStep19853Direct.hint037,
    SavedStep19853Direct.hint038, SavedStep19853Direct.hint039, SavedStep19853Direct.hint040,
    SavedStep19853Direct.hint041, SavedStep19853Direct.hint042, SavedStep19853Direct.hint043,
    SavedStep19853Direct.hint044, SavedStep19853Direct.hint045, List.mergeSort,
    List.merge] <;> decide +kernel

theorem localFormula_eval_eq (a : Nat → Bool) :
    CNF.eval a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) = CNF.eval a localFormula :=
  eval_eq_of_sorted_perm a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm

theorem saved_local_unsat : CNF.Unsat localFormula :=
  unsat_of_sorted_perm (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm
    (CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat)

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel_perm
#print axioms localFormula_eval_eq
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19909Direct

