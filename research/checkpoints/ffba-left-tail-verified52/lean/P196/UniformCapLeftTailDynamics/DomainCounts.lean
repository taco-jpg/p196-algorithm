import P196.UniformCapLeftTailDynamics.DomainCountsB00
import P196.UniformCapLeftTailDynamics.DomainCountsB01
import P196.UniformCapLeftTailDynamics.DomainCountsB02
import P196.UniformCapLeftTailDynamics.DomainCountsB03
import P196.UniformCapLeftTailDynamics.DomainCountsB04
import P196.UniformCapLeftTailDynamics.DomainCountsB05
import P196.UniformCapLeftTailDynamics.DomainCountsB06
import P196.UniformCapLeftTailDynamics.DomainCountsB07
import P196.UniformCapLeftTailDynamics.DomainCountsB08
import P196.UniformCapLeftTailDynamics.DomainCountsB09
import P196.UniformCapLeftTailDynamics.DomainCountsB10
import P196.UniformCapLeftTailDynamics.DomainCountsB11

/-! Counts of necessary domains; no realization claim. -/
namespace UniformCapLeftTailDomains
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDynamics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

private theorem cardinality_0 :
    ((List.range 228).map (fun t => (admissibleLast 0 t).length)).sum=562 ∧
    ((List.range 228).filter (fun t => decide ((admissibleLast 0 t).length=1))).length=38 ∧
    ((List.range 228).filter (fun t => decide ((admissibleLast 0 t).length=2))).length=156 ∧
    ∀ t∈List.range 228, (admissibleLast 0 t).Nodup := by
  have h01 := count_batch_append counts_0_0 counts_0_1
  have h02 := count_batch_append h01 counts_0_2
  have h03 := count_batch_append h02 counts_0_3
  have h04 := count_batch_append h03 counts_0_4
  have h05 := count_batch_append h04 counts_0_5
  rw [phase_count_batches_cover] at h05
  exact h05

private theorem cardinality_1 :
    ((List.range 228).map (fun t => (admissibleLast 1 t).length)).sum=562 ∧
    ((List.range 228).filter (fun t => decide ((admissibleLast 1 t).length=1))).length=38 ∧
    ((List.range 228).filter (fun t => decide ((admissibleLast 1 t).length=2))).length=156 ∧
    ∀ t∈List.range 228, (admissibleLast 1 t).Nodup := by
  have h01 := count_batch_append counts_1_0 counts_1_1
  have h02 := count_batch_append h01 counts_1_2
  have h03 := count_batch_append h02 counts_1_3
  have h04 := count_batch_append h03 counts_1_4
  have h05 := count_batch_append h04 counts_1_5
  rw [phase_count_batches_cover] at h05
  exact h05

theorem domain_cardinality (r : Fin 2) :
    ((List.range 228).map (fun t => (admissibleLast r.val t).length)).sum=562 ∧
    ((List.range 228).filter (fun t => decide ((admissibleLast r.val t).length=1))).length=38 ∧
    ((List.range 228).filter (fun t => decide ((admissibleLast r.val t).length=2))).length=156 ∧
    ∀ t∈List.range 228, (admissibleLast r.val t).Nodup := by
  have hr : r.val=0 ∨ r.val=1 := by omega
  rcases hr with h | h
  · simpa only [h] using cardinality_0
  · simpa only [h] using cardinality_1

#print axioms domain_cardinality
end UniformCapLeftTailDomains
