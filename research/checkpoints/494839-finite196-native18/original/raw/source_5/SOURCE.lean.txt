import P196.OriginalMotifCycleMultiplier
import P196.OriginalMotifZeroDefectTransport

/-!
Full-frame return cannot conceal cancellation among nonzero local carry probes.
The arithmetic supplier proves trace-zero iff zero initial central defect;
the structural supplier makes every local probe zero on the same path.
The motif-length induction below is literal reuse of CycleCarry's bounded-path
adapter, using the qualified edge_motif_length theorem.
SOURCE_ONLY_UNCOMPILED; the new suppliers still require native admission.
No actual196 occurrence or finite certificate is produced.
-/
namespace P196.OriginalMotifCycleCancellation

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

/-- A positive full Frame return has zero aggregate full carry trace exactly when every original local probe is zero. No returned path is produced. -/
theorem returned_cycle_zero_trace_iff_all_probes_zero
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hp : 0 < p) (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ []) :
    weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p = 0 ↔
      ∀ j, j < p →
        quadraticProbe ((10 : Int) ^ (f 0).motif.length)
          (reflectedCarryValue (f j)) = 0 := by
  let T : Int := 10 ^ (f 0).motif.length
  have hlen : ∀ j, j ≤ p → (f j).motif.length = (f 0).motif.length := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj
        exact (edge_motif_length (e j (by omega))).trans (ih (by omega))
  constructor
  · intro htrace
    have hz := (returned_cycle_trace_zero_iff_defect_zero
      p f e hp hreturn h g hh hg hnonempty).mp htrace
    have hlocal := (zero_defect_path p f e hnonempty hz).2
    intro j hj
    have hq := hlocal j hj
    rw [hlen j (by omega)] at hq
    exact hq
  · intro hlocal
    have htrace : ∀ n, n ≤ p → weightedCarryTrace T f h g n = 0 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
          intro hn
          have hprev := ih (by omega)
          have hq := hlocal n (by omega)
          change quadraticProbe T (reflectedCarryValue (f n)) = 0 at hq
          simp only [weightedCarryTrace, hprev, hq, Int.mul_zero,
            Int.zero_add]
    exact htrace p (Nat.le_refl p)

/-- A nonzero full local probe on the same supplied positive return forces a nonzero aggregate trace. -/
theorem returned_cycle_nonzero_probe_forces_nonzero_trace
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hp : 0 < p) (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ [])
    (j : Nat) (hj : j < p)
    (hprobe : quadraticProbe ((10 : Int) ^ (f 0).motif.length)
      (reflectedCarryValue (f j)) ≠ 0) :
    weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p ≠ 0 := by
  intro htrace
  exact hprobe ((returned_cycle_zero_trace_iff_all_probes_zero
    p f e hp hreturn h g hh hg hnonempty).mp htrace j hj)

#print axioms P196.OriginalMotifCycleCancellation.returned_cycle_zero_trace_iff_all_probes_zero
#print axioms P196.OriginalMotifCycleCancellation.returned_cycle_nonzero_probe_forces_nonzero_trace

end P196.OriginalMotifCycleCancellation
