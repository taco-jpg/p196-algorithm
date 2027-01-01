import P196.OriginalMotifCycleCarry

open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifCarryCoefficient
open P196.OriginalMotifCycleCarry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : ∀ (h : Nat → Nat),
    Nat → Int :=
  P196.OriginalMotifCycleCarry.overflowProduct

example : ∀ (T : Int) (f : Nat → Frame)
    (h g : Nat → Nat),
    Nat → Int :=
  P196.OriginalMotifCycleCarry.weightedCarryTrace

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added),
    let T : Int := 10 ^ (f 0).motif.length
    let G : Nat := budgetSum g p
    99 * (T - 1) * weightedCarryTrace T f h g p =
      (overflowProduct h p - T ^ G) *
        ((10 : Int) ^ (f 0).left.length * centralDefect (f 0) *
          T * T * ((T - 1) * (T - 1))) :=
  P196.OriginalMotifCycleCarry.returned_cycle_carry_trace

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ [])
    (hzero : centralDefect (f 0) = 0),
    weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p = 0 :=
  P196.OriginalMotifCycleCarry.zero_defect_returned_cycle_trace

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ [])
    (hzero : centralDefect (f 0) = 0)
    (hpositive : ∃ j, j < p ∧
      0 < quadraticProbe ((10 : Int) ^ (f 0).motif.length)
        (reflectedCarryValue (f j))),
    ∃ j, j < p ∧
      quadraticProbe ((10 : Int) ^ (f 0).motif.length)
        (reflectedCarryValue (f j)) < 0 :=
  P196.OriginalMotifCycleCarry.zero_defect_return_requires_negative_probe

#print axioms P196.OriginalMotifCycleCarry.returned_cycle_carry_trace
#print axioms P196.OriginalMotifCycleCarry.zero_defect_returned_cycle_trace
#print axioms P196.OriginalMotifCycleCarry.zero_defect_return_requires_negative_probe
