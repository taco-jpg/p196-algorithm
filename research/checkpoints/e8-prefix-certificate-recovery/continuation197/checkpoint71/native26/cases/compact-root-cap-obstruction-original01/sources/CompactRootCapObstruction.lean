import CompactRootCapFramework
import CompactRootCoreCases
import CompactRootCapASteps
import CompactRootTurnCapStep

/-! Finite closure of the six original Core families.
The path corollary retains the supplied profiles and columns and the
original zeroDonorProfile. No terminal-center condition is inferred. -/
namespace Rec0Rotation.CompactRootCapObstruction
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactRootCapFramework
set_option autoImplicit false
set_option Elab.async false

/-- Every original Core family is safe at every finite path length. -/
theorem all_core_safe :
    ∀ (n : Nat) (p : Time80 → Port), Core p → Safe p n := by
  apply core_safe_from_step
  intro n hs p hc
  cases hc with
  | root f =>
      exact CompactRootCoreCases.root_step n f hs
  | branchZero =>
      exact CompactRootCapASteps.branch_zero_step n hs
  | branchOne =>
      exact CompactRootCoreCases.branch_one_step n hs
  | fourth v =>
      exact CompactRootCoreCases.fourth_step n v hs
  | turn f =>
      exact CompactRootTurnCapStep.turn_safe_of_shorter n hs f
  | merge =>
      exact CompactRootCapASteps.merge_step n hs

/-- The same finite outward Link path starting at a Core cannot end
at the original donor profile, including a path of length zero. -/
theorem no_finite_core_to_donor_path
    (n : Nat) (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat)
    (hcore : Core (P 0)) (hpath : Path n P X) :
    liftEighty (P n) ≠ zeroDonorProfile := by
  exact all_core_safe n (P 0) hcore P X rfl hpath

#print axioms all_core_safe
#print axioms no_finite_core_to_donor_path
end Rec0Rotation.CompactRootCapObstruction
