import P196.FoldedDFAMonitor.Native22Refutation.SignedRenaming
import P196.FoldedDFAMonitor.Native22Refutation.LiteralRup

/-! The normalized shape of saved addition19463 reuses its already checked local
RUP theorem. No propagation or new checker reduction occurs in this module. -/
namespace Agent104.DFASafety.Native22Refutation.RupComposition
open Std.Sat
open Std.Tactic.BVDecide
open LRAT.Internal

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def firstPatternRename (i : PosFin 4) : Nat :=
  if i.1 = 1 then 0 else if i.1 = 2 then 2 else 1

private def firstPatternFlip (i : PosFin 4) : Bool := i.1 == 1

def firstPatternFormula : CNF Nat :=
  [[(2, true)], [(0, true), (1, true), (2, false)],
   [(0, false)], [(1, false)]]

theorem first_pattern_signed_binding :
    signedCNF firstPatternRename firstPatternFlip
      (firstLiteralClauses.map DefaultClause.clause) =
    [[(2, true)], [(2, false), (0, true), (1, true)],
     [(0, false)], [(1, false)]] := by
  decide +kernel

theorem first_pattern_unsat : CNF.Unsat firstPatternFormula := by
  have hu := unsat_signedCNF firstPatternRename firstPatternFlip first_literal_unsat
  rw [first_pattern_signed_binding] at hu
  apply unsat_of_clausewise_perm (hu := hu)
  intro c hc
  simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨[(2, true)], by simp [firstPatternFormula], by decide +kernel⟩
  · exact ⟨[(0, true), (1, true), (2, false)],
      by simp [firstPatternFormula], by decide +kernel⟩
  · exact ⟨[(0, false)], by simp [firstPatternFormula], by decide +kernel⟩
  · exact ⟨[(1, false)], by simp [firstPatternFormula], by decide +kernel⟩

theorem first_pattern_signed_instance
    (rename : Nat → α) (flip : Nat → Bool) :
    CNF.Unsat (signedCNF rename flip firstPatternFormula) :=
  unsat_signedCNF rename flip first_pattern_unsat

#print axioms first_pattern_signed_binding
#print axioms first_pattern_unsat
#print axioms first_pattern_signed_instance

end Agent104.DFASafety.Native22Refutation.RupComposition
