import P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103Local37
import P196.FoldedDFAMonitor.Native22Refutation.FiniteClauseBinding

/-! Normalize the already accepted saved20087 local formula to the recorded
five-variable shape19502. This is signed literal transport only: the existing
UNSAT theorem supplies the proof, with no new RUP or SAT reduction. -/
namespace Agent104.DFASafety.Native22Refutation.Pattern19502Reuse
open Std.Sat
open RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def formula : CNF Nat :=
  [[(2, true)], [(3, true)],
   [(2, false), (3, false), (4, true)],
   [(0, true), (1, true), (4, false)],
   [(0, false)], [(1, false)]]

private def donorRename (v : Nat) : Nat :=
  if v = 10235 then 0 else if v = 5019 then 1 else
  if v = 8058 then 2 else if v = 5384 then 3 else
  if v = 5020 then 4 else 0

private def donorFlip (v : Nat) : Bool :=
  v == 10235 || v == 5019 || v == 8058 || v == 5020

theorem donor_formula_binding :
    checkClausewisePerm
      (signedCNF donorRename donorFlip SavedStep20087Direct.localFormula)
      formula = true := by
  decide +kernel

theorem formula_unsat : CNF.Unsat formula :=
  checked_clausewise_perm_unsat donor_formula_binding
    (unsat_signedCNF donorRename donorFlip SavedStep20087Direct.saved_local_unsat)

theorem signed_instance {α : Type} (rename : Nat → α) (flip : Nat → Bool) :
    CNF.Unsat (signedCNF rename flip formula) :=
  unsat_signedCNF rename flip formula_unsat

#print axioms donor_formula_binding
#print axioms formula_unsat
#print axioms signed_instance
end Agent104.DFASafety.Native22Refutation.Pattern19502Reuse
