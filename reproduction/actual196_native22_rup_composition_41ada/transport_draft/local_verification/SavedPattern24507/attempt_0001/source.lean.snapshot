import P196.FoldedDFAMonitor.Native22Refutation.Pattern24507
import P196.FoldedDFAMonitor.Native22Refutation.FiniteClauseBinding
import P196.FoldedDFAMonitor.Native22Refutation.SavedLocalBindings

namespace Agent104.DFASafety.Native22Refutation.SavedPattern24507
open Std.Sat
open RupComposition SavedLocalBindings
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Exact saved signed_dense_to_saved vector:
[-10811,-1301,5428,-8059,5385,5425,-5021,5039,-10325]. -/
def rename : Nat → Nat
  | 0 => 10810
  | 1 => 1300
  | 2 => 5427
  | 3 => 8058
  | 4 => 5384
  | 5 => 5424
  | 6 => 5020
  | 7 => 5038
  | 8 => 10324
  | _ => 0

def flip (i : Nat) : Bool :=
  decide (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 6 ∨ i = 8)

/-- Saved action24507 is learned index5044. This is a literal-permutation
binding to the actual trace, not a new RUP or solver execution. -/
theorem actual_formula_binding :
    checkClausewisePerm
      (signedCNF rename flip Pattern24507.patternFormula)
      (localFormula ⟨5044, by decide⟩) = true := by
  decide +kernel

theorem actual_local_unsat :
    CNF.Unsat (localFormula ⟨5044, by decide⟩) :=
  checked_clausewise_perm_unsat actual_formula_binding
    (Pattern24507.signed_pattern_unsat rename flip)

#print axioms actual_formula_binding
#print axioms actual_local_unsat
end Agent104.DFASafety.Native22Refutation.SavedPattern24507
