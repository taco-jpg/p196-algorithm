import P196.UniformCapLeftTailDynamics.DomainData
import P196.UniformCapLeftTailDynamics.RefinedPins

/-! The unchanged exact scalar support checks, separated from their finite
certificates so each certificate covers only nineteen consecutive phases. -/
namespace UniformCapLeftTailCompleteness
open UniformCapLeftTailDomains UniformCapLeftTailDynamics
open N76UniformCapAccounting
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

local instance (H m : Bool) (u x y : Nat) : Decidable (Step H m u x y) := by
  by_cases h : y ∈ outcomes H m u x
  · exact isTrue ((step_iff_mem_outcomes H m u x y).mpr h)
  · exact isFalse (fun hs => h ((step_iff_mem_outcomes H m u x y).mp hs))
local instance (r t x y : Nat) : Decidable (phaseStep r t x y) := by
  unfold phaseStep
  infer_instance

def successorCheck (r t : Nat) : Bool :=
  (admissibleLast r t).all (fun x =>
    (admissibleLast r (t+1)).any (fun y => decide (phaseStep r t x y)))

def predecessorCheck (r t : Nat) : Bool :=
  (admissibleLast r (t+1)).all (fun y =>
    (admissibleLast r t).any (fun x => decide (phaseStep r t x y)))

def boundedCheck (r t : Nat) : Bool :=
  (admissibleLast r t).all (fun x => decide (x ≤ 18))

def bulkCheck (r t : Nat) : Bool :=
  decide (uniformValue t r ∈ admissibleLast r t)

def alternativeCheck (r t : Nat) : Bool :=
  if t ∈ refinedPinPhases r then
    decide (admissibleLast r t = [uniformValue t r])
  else (admissibleLast r t).any (fun x => decide (x ≠ uniformValue t r))

/-- Explicit right nesting fixes the component order used by the wrapper. -/
def allCheck (r t : Nat) : Bool :=
  successorCheck r t && (predecessorCheck r t &&
    (boundedCheck r t && (bulkCheck r t && alternativeCheck r t)))

theorem successor_check_spec (r t : Nat) :
    successorCheck r t = true ↔
      ∀ x ∈ admissibleLast r t,
        ∃ y ∈ admissibleLast r (t+1), phaseStep r t x y := by
  simp only [successorCheck, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]

theorem predecessor_check_spec (r t : Nat) :
    predecessorCheck r t = true ↔
      ∀ y ∈ admissibleLast r (t+1),
        ∃ x ∈ admissibleLast r t, phaseStep r t x y := by
  simp only [predecessorCheck, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]

#print axioms successor_check_spec
#print axioms predecessor_check_spec
end UniformCapLeftTailCompleteness
