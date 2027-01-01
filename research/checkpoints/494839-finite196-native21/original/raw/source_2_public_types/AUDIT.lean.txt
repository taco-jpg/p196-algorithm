import P196.OriginalMotifCycleSign

open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifCycleCarry

set_option autoImplicit false
set_option Elab.async false

example : ∀ {a b : Frame} (e : MotifEdge a b),
  b.center.toList.length +
        2 * (terminalExtra e.finish a.center).toList.length =
      a.center.toList.length + e.overflow :=
  P196.OriginalMotifCycleSign.edge_center_overflow_balance

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added),
  budgetSum h p = 2 * ((f 0).motif.length * budgetSum g p) :=
  P196.OriginalMotifCycleSign.returned_cycle_overflow_budget

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hp : 0 < p)
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added),
  ((10 : Int) ^ (f 0).motif.length) ^ (2 * budgetSum g p) <
      overflowProduct h p :=
  P196.OriginalMotifCycleSign.returned_cycle_multiplier_gt_square_scale

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hp : 0 < p)
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ []),
  (0 < weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p) ↔
      0 < centralDefect (f 0) :=
  P196.OriginalMotifCycleSign.returned_cycle_trace_positive_iff_defect_positive

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hp : 0 < p)
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ []),
  (weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p < 0) ↔
      centralDefect (f 0) < 0 :=
  P196.OriginalMotifCycleSign.returned_cycle_trace_negative_iff_defect_negative

#print axioms P196.OriginalMotifCycleSign.edge_center_overflow_balance
#print axioms P196.OriginalMotifCycleSign.returned_cycle_overflow_budget
#print axioms P196.OriginalMotifCycleSign.returned_cycle_multiplier_gt_square_scale
#print axioms P196.OriginalMotifCycleSign.returned_cycle_trace_positive_iff_defect_positive
#print axioms P196.OriginalMotifCycleSign.returned_cycle_trace_negative_iff_defect_negative
