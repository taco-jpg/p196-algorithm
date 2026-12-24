import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainPhases

/-! Exact phase-domain closure in separate 38-edge kernel batches. -/
namespace UniformCapLeftTailDomains
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDynamics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

private def forwardCheck (r t : Nat) : Bool :=
  (forwardDomain r t).all (fun x =>
    (phaseOutcomes r t x).all (fun y => decide (y∈forwardDomain r (t+1))))

private theorem forward_0_0 :
    (List.range 38).all (fun i => forwardCheck 0 (i+0))=true := by decide +kernel

private theorem forward_0_1 :
    (List.range 38).all (fun i => forwardCheck 0 (i+38))=true := by decide +kernel

private theorem forward_0_2 :
    (List.range 38).all (fun i => forwardCheck 0 (i+76))=true := by decide +kernel

private theorem forward_0_3 :
    (List.range 38).all (fun i => forwardCheck 0 (i+114))=true := by decide +kernel

private theorem forward_0_4 :
    (List.range 38).all (fun i => forwardCheck 0 (i+152))=true := by decide +kernel

private theorem forward_0_5 :
    (List.range 38).all (fun i => forwardCheck 0 (i+190))=true := by decide +kernel

private theorem forward_rotation0 (t : Fin 228) :
    forwardCheck 0 t.val=true := by
  by_cases h0 : t.val<38
  · have h := (List.all_eq_true.mp forward_0_0) (t.val-0)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 0≤t.val)] using h
  by_cases h1 : t.val<76
  · have h := (List.all_eq_true.mp forward_0_1) (t.val-38)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 38≤t.val)] using h
  by_cases h2 : t.val<114
  · have h := (List.all_eq_true.mp forward_0_2) (t.val-76)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 76≤t.val)] using h
  by_cases h3 : t.val<152
  · have h := (List.all_eq_true.mp forward_0_3) (t.val-114)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 114≤t.val)] using h
  by_cases h4 : t.val<190
  · have h := (List.all_eq_true.mp forward_0_4) (t.val-152)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 152≤t.val)] using h
  have h := (List.all_eq_true.mp forward_0_5) (t.val-190)
    (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 190≤t.val)] using h

private theorem forward_1_0 :
    (List.range 38).all (fun i => forwardCheck 1 (i+0))=true := by decide +kernel

private theorem forward_1_1 :
    (List.range 38).all (fun i => forwardCheck 1 (i+38))=true := by decide +kernel

private theorem forward_1_2 :
    (List.range 38).all (fun i => forwardCheck 1 (i+76))=true := by decide +kernel

private theorem forward_1_3 :
    (List.range 38).all (fun i => forwardCheck 1 (i+114))=true := by decide +kernel

private theorem forward_1_4 :
    (List.range 38).all (fun i => forwardCheck 1 (i+152))=true := by decide +kernel

private theorem forward_1_5 :
    (List.range 38).all (fun i => forwardCheck 1 (i+190))=true := by decide +kernel

private theorem forward_rotation1 (t : Fin 228) :
    forwardCheck 1 t.val=true := by
  by_cases h0 : t.val<38
  · have h := (List.all_eq_true.mp forward_1_0) (t.val-0)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 0≤t.val)] using h
  by_cases h1 : t.val<76
  · have h := (List.all_eq_true.mp forward_1_1) (t.val-38)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 38≤t.val)] using h
  by_cases h2 : t.val<114
  · have h := (List.all_eq_true.mp forward_1_2) (t.val-76)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 76≤t.val)] using h
  by_cases h3 : t.val<152
  · have h := (List.all_eq_true.mp forward_1_3) (t.val-114)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 114≤t.val)] using h
  by_cases h4 : t.val<190
  · have h := (List.all_eq_true.mp forward_1_4) (t.val-152)
        (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 152≤t.val)] using h
  have h := (List.all_eq_true.mp forward_1_5) (t.val-190)
    (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 190≤t.val)] using h

private theorem forward_checked (r : Fin 2) (t : Fin 228) :
    forwardCheck r.val t.val=true := by
  have hr : r.val=0 ∨ r.val=1 := by omega
  rcases hr with h | h
  · simpa only [h] using forward_rotation0 t
  · simpa only [h] using forward_rotation1 t

theorem forward_domain_closed (r : Fin 2) (t : Fin 228) (x y : Nat)
    (hx : x∈forwardDomain r.val t.val) (he : phaseStep r.val t.val x y) :
    y∈forwardDomain r.val (t.val+1) := by
  have hall : ∀ a∈forwardDomain r.val t.val,
      ∀ b∈phaseOutcomes r.val t.val a, b∈forwardDomain r.val (t.val+1) := by
    simpa only [forwardCheck,List.all_eq_true,decide_eq_true_eq] using forward_checked r t
  exact hall x hx y ((phase_step_iff_mem_outcomes _ _ _ _).mp he)

#print axioms forward_domain_closed
end UniformCapLeftTailDomains
