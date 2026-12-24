import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB00
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB01
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB02
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB03
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB04
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB05
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB06
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB07
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB08
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB09
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB10
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackwardB11

/-! Exact phase-domain closure in separate 38-edge kernel batches. -/
namespace UniformCapLeftTailDomains
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDynamics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000








private theorem backward_rotation0 (t : Fin 228) :
    backwardCheck 0 t.val=true := by
  by_cases h0 : t.val<38
  · have h := (List.all_eq_true.mp backward_0_0) (t.val-0)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 0≤t.val)] using h
  by_cases h1 : t.val<76
  · have h := (List.all_eq_true.mp backward_0_1) (t.val-38)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 38≤t.val)] using h
  by_cases h2 : t.val<114
  · have h := (List.all_eq_true.mp backward_0_2) (t.val-76)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 76≤t.val)] using h
  by_cases h3 : t.val<152
  · have h := (List.all_eq_true.mp backward_0_3) (t.val-114)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 114≤t.val)] using h
  by_cases h4 : t.val<190
  · have h := (List.all_eq_true.mp backward_0_4) (t.val-152)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 152≤t.val)] using h
  have h := (List.all_eq_true.mp backward_0_5) (t.val-190)
    (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 190≤t.val)] using h







private theorem backward_rotation1 (t : Fin 228) :
    backwardCheck 1 t.val=true := by
  by_cases h0 : t.val<38
  · have h := (List.all_eq_true.mp backward_1_0) (t.val-0)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 0≤t.val)] using h
  by_cases h1 : t.val<76
  · have h := (List.all_eq_true.mp backward_1_1) (t.val-38)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 38≤t.val)] using h
  by_cases h2 : t.val<114
  · have h := (List.all_eq_true.mp backward_1_2) (t.val-76)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 76≤t.val)] using h
  by_cases h3 : t.val<152
  · have h := (List.all_eq_true.mp backward_1_3) (t.val-114)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 114≤t.val)] using h
  by_cases h4 : t.val<190
  · have h := (List.all_eq_true.mp backward_1_4) (t.val-152)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 152≤t.val)] using h
  have h := (List.all_eq_true.mp backward_1_5) (t.val-190)
    (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 190≤t.val)] using h

private theorem backward_checked (r : Fin 2) (t : Fin 228) :
    backwardCheck r.val t.val=true := by
  have hr : r.val=0 ∨ r.val=1 := by omega
  rcases hr with h | h
  · simpa only [h] using backward_rotation0 t
  · simpa only [h] using backward_rotation1 t

theorem backward_domain_closed (r : Fin 2) (t : Fin 228) (x y : Nat)
    (hx : x≤18) (hy : y∈backwardDomain r.val (t.val+1))
    (he : phaseStep r.val t.val x y) : x∈backwardDomain r.val t.val := by
  have hall : ∀ a∈List.range 19, ∀ b∈phaseOutcomes r.val t.val a,
      b∈backwardDomain r.val (t.val+1) → a∈backwardDomain r.val t.val := by
    simpa only [backwardCheck,List.all_eq_true,decide_eq_true_eq] using backward_checked r t
  exact hall x (List.mem_range.mpr (by omega)) y
    ((phase_step_iff_mem_outcomes _ _ _ _).mp he) hy

#print axioms backward_domain_closed
end UniformCapLeftTailDomains
