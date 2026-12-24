import P196.FoldedDFAMonitor.Native22Refutation.FirstPatternReuse
import P196.FoldedDFAMonitor.Native22Refutation.Pattern24507Instances.Core

/-! Reuses the accepted first-pattern proof and the existing saved-instance
record. Every selected action still needs its own actual-formula binding. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances
open Std.Sat
open RupComposition SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceRename instanceFlip instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def checkInstance (x : SavedInstance) : Bool :=
  checkClausewisePerm
    (signedCNF (instanceRename x) (instanceFlip x) firstPatternFormula)
    (localFormula x.index)

theorem checked_instance_unsat (x : SavedInstance)
    (hc : checkInstance x = true) : CNF.Unsat (localFormula x.index) :=
  checked_clausewise_perm_unsat hc
    (first_pattern_signed_instance (instanceRename x) (instanceFlip x))

def checkInstances (xs : List SavedInstance) : Bool := xs.all checkInstance

theorem checked_instances_unsat (xs : List SavedInstance)
    (hc : checkInstances xs = true) :
    ∀ x ∈ xs, CNF.Unsat (localFormula x.index) := by
  intro x hx
  exact checked_instance_unsat x (List.all_eq_true.mp hc x hx)

theorem checked_indices_unsat (xs : List SavedInstance)
    (hc : checkInstances xs = true) :
    ∀ j ∈ instanceIndices xs, CNF.Unsat (localFormula j) := by
  intro j hj
  rcases List.mem_map.mp hj with ⟨x, hx, rfl⟩
  exact checked_instances_unsat xs hc x hx

#print axioms checked_instance_unsat
#print axioms checked_instances_unsat
#print axioms checked_indices_unsat
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances
