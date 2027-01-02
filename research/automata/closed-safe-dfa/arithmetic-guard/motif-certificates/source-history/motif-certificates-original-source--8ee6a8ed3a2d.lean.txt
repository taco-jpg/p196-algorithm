import P196.OriginalMotifCycleMultiplier

open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifCarryCoefficient
open P196.OriginalMotifCycleCarry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : ∀ (h : Nat → Nat) (p m G : Nat) (hp : 0 < p) (hm : 0 < m),
    overflowProduct h p ≠ ((10 : Int) ^ m) ^ G :=
  P196.OriginalMotifCycleMultiplier.overflow_product_ne_decimal_scale

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hp : 0 < p)
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ []),
    weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p = 0 ↔
      centralDefect (f 0) = 0 :=
  P196.OriginalMotifCycleMultiplier.returned_cycle_trace_zero_iff_defect_zero

#print axioms P196.OriginalMotifCycleMultiplier.overflow_product_ne_decimal_scale
#print axioms P196.OriginalMotifCycleMultiplier.returned_cycle_trace_zero_iff_defect_zero
