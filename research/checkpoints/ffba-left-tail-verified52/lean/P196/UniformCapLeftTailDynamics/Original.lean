import P196.UniformCapLeftTailDynamics.Pins
import P196.UniformCapLeftTailDynamics.RefinedPins
import P196.UniformCapConverse.Equivalence

/-! The temporal left-tail pin is a necessary condition on the original
228-edge witness whenever its six-cycle uniform middle has aligned cuts.
The existing exact converse supplies the cap; it is not reproved here. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapGluing N76UniformCapConverse N76UniformCapAccounting
open N76LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Extract the actual returned left cap from an aligned original witness,
using the established converse and the prescribed six-cycle reset data. -/
theorem first228_returning_left (r : Nat) (P R : Nat → List Nat) (n : Nat)
    (halign : CutAligned P)
    (hE : N228Construction.First228 (seam P R (sixValue r) n)) :
    ReturningLeftCap r P := by
  have hcaps := first228_splits_caps P R (sixValue r) (sixCarry r) (sixDigit r) n
    halign (fun t _ => six_bound r t)
    (fun t _ b hb => six_reset r t b hb)
    (fun _ _ => rfl) (fun t _ => six_next228 r t) hE
  intro t ht
  have hl := hcaps.left t ht
  simpa only [leftCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using hl

/-- An original accepted seam with aligned six-cycle bulk must satisfy all
eighteen temporal left-tail pins, including the genuine return edge. -/
theorem first228_left_pin (r : Nat) (P R : Nat → List Nat) (n : Nat)
    (halign : CutAligned P)
    (hE : N228Construction.First228 (seam P R (sixValue r) n))
    (t : Nat) (ht : t<228) (hphase : PinPhase (t%76)) :
    (P ((t+1)%228)).getLastD 0=sixValue r ((t+1)%228) ∧
    exitCarry (P t) (tableFrame (t%76)).lowIn=sixCarry r t := by
  have h := returning_left_pin r P (first228_returning_left r P R n halign hE)
    t ht hphase
  simpa only [value_eq,carry_eq] using h

/-- The original witness cannot use an empty left cap at an aligned cut. -/
theorem first228_left_ne_nil (r : Nat) (P R : Nat → List Nat) (n : Nat)
    (halign : CutAligned P)
    (hE : N228Construction.First228 (seam P R (sixValue r) n))
    (t : Nat) (ht : t<228) : P t ≠ [] := by
  exact returning_left_ne_nil r P (first228_returning_left r P R n halign hE) t ht

theorem first228_left_refined_pins (r : Fin 2) (P R : Nat → List Nat) (n : Nat)
    (halign : CutAligned P)
    (hE : N228Construction.First228 (seam P R (sixValue r.val) n))
    (t : Nat) (hm : t∈refinedPinPhases r.val) :
    (P t).getLastD 0=sixValue r.val t := by
  have h := returning_left_refined_pins r P
    (first228_returning_left r.val P R n halign hE) t hm
  simpa only [value_eq] using h

#print axioms first228_returning_left
#print axioms first228_left_pin
#print axioms first228_left_ne_nil
#print axioms first228_left_refined_pins
end UniformCapLeftTailDynamics
