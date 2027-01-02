import P196.OriginalMotifCycleCancellation

open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifCarryCoefficient
open P196.OriginalMotifCycleCarry
open P196.OriginalMotifCycleMultiplier
open P196.OriginalMotifZeroDefectTransport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hp : 0 < p) (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ []),
    weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p = 0 ↔
      ∀ j, j < p →
        quadraticProbe ((10 : Int) ^ (f 0).motif.length)
          (reflectedCarryValue (f j)) = 0 :=
  P196.OriginalMotifCycleCancellation.returned_cycle_zero_trace_iff_all_probes_zero

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hp : 0 < p) (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ [])
    (j : Nat) (hj : j < p)
    (hprobe : quadraticProbe ((10 : Int) ^ (f 0).motif.length)
      (reflectedCarryValue (f j)) ≠ 0),
    weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p ≠ 0 :=
  P196.OriginalMotifCycleCancellation.returned_cycle_nonzero_probe_forces_nonzero_trace

#print axioms P196.OriginalMotifCycleCancellation.returned_cycle_zero_trace_iff_all_probes_zero
#print axioms P196.OriginalMotifCycleCancellation.returned_cycle_nonzero_probe_forces_nonzero_trace
