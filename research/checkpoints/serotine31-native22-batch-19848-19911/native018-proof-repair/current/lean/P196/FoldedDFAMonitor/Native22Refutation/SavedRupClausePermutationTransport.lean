import P196.FoldedDFAMonitor.Native22Refutation.RupComposition
import P196.FoldedDFAMonitor.Native22Refutation.SignedRenaming
import Std.Sat.CNF.Relabel
import Init.Data.List.Sort.Lemmas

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
