import P196.FoldedDFAMonitor.Native22Refutation.RupComposition
import Init.Data.List.Perm

/-! Semantic transport for reusing the same checked saved-RUP formula pattern.
Variable renaming, polarity changes, and permutations of literals require no
new proof checker. Each concrete formula binding remains a separate obligation. -/
namespace Agent104.DFASafety.Native22Refutation.RupComposition
open Std.Sat

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

#eval do IO.println "signed transport imports ready"; (← IO.getStdout).flush

def signedLiteral (rename : α → β) (flip : α → Bool) (lit : Literal α) : Literal β :=
  (rename lit.1, lit.2 ^^ flip lit.1)

def signedClause (rename : α → β) (flip : α → Bool) (c : CNF.Clause α) : CNF.Clause β :=
  c.map (signedLiteral rename flip)

def signedCNF (rename : α → β) (flip : α → Bool) (f : CNF α) : CNF β :=
  f.map (signedClause rename flip)

theorem eval_signedClause (rename : α → β) (flip : α → Bool)
    (a : β → Bool) (c : CNF.Clause α) :
    CNF.Clause.eval a (signedClause rename flip c) =
      CNF.Clause.eval (fun v => a (rename v) ^^ flip v) c := by
  induction c with
  | nil => rfl
  | cons lit tail ih =>
    rcases lit with ⟨v, polarity⟩
    change ((a (rename v) == (polarity ^^ flip v)) ||
      CNF.Clause.eval a (signedClause rename flip tail)) =
      (((a (rename v) ^^ flip v) == polarity) ||
      CNF.Clause.eval (fun w => a (rename w) ^^ flip w) tail)
    rw [ih]
    cases a (rename v) <;> cases polarity <;> cases flip v <;> rfl

theorem eval_signedCNF (rename : α → β) (flip : α → Bool)
    (a : β → Bool) (f : CNF α) :
    CNF.eval a (signedCNF rename flip f) =
      CNF.eval (fun v => a (rename v) ^^ flip v) f := by
  induction f with
  | nil => rfl
  | cons c tail ih =>
    change (CNF.Clause.eval a (signedClause rename flip c) &&
      CNF.eval a (signedCNF rename flip tail)) =
      (CNF.Clause.eval (fun v => a (rename v) ^^ flip v) c &&
      CNF.eval (fun v => a (rename v) ^^ flip v) tail)
    rw [eval_signedClause, ih]

theorem unsat_signedCNF (rename : α → β) (flip : α → Bool)
    {f : CNF α} (hu : CNF.Unsat f) : CNF.Unsat (signedCNF rename flip f) := by
  intro a
  rw [eval_signedCNF]
  exact hu _

theorem eval_clause_perm (a : α → Bool) {c d : CNF.Clause α}
    (h : List.Perm c d) : CNF.Clause.eval a c = CNF.Clause.eval a d := by
  induction h with
  | nil => rfl
  | cons lit h ih => simp only [CNF.Clause.eval_cons, ih]
  | swap x y tail => exact Bool.or_left_comm _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem unsat_of_clausewise_perm {left right : CNF α}
    (h : ∀ c ∈ left, ∃ d ∈ right, List.Perm c d)
    (hu : CNF.Unsat left) : CNF.Unsat right := by
  intro a
  cases hr : CNF.eval a right with
  | false => rfl
  | true =>
    have hl : CNF.eval a left = true := by
      apply List.all_eq_true.mpr
      intro c hc
      rcases h c hc with ⟨d, hd, hperm⟩
      rw [eval_clause_perm a hperm]
      exact List.all_eq_true.mp hr d hd
    have impossible := hu a
    rw [hl] at impossible
    exact Bool.noConfusion impossible

theorem unsat_of_mapped_clause_perms (indices : List ι)
    (left right : ι → CNF.Clause α)
    (h : ∀ i ∈ indices, List.Perm (left i) (right i))
    (hu : CNF.Unsat (indices.map left)) : CNF.Unsat (indices.map right) := by
  apply unsat_of_clausewise_perm (hu := hu)
  intro c hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact ⟨right i, List.mem_map.mpr ⟨i, hi, rfl⟩, h i hi⟩

#print axioms eval_signedClause
#print axioms eval_signedCNF
#print axioms unsat_signedCNF
#print axioms eval_clause_perm
#print axioms unsat_of_clausewise_perm
#print axioms unsat_of_mapped_clause_perms

end Agent104.DFASafety.Native22Refutation.RupComposition
