import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainData

/-! Physical frame flags, checked in bounded batches. -/
namespace UniformCapLeftTailDomains
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDynamics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

private def frameFlagsB (t : Nat) : Bool :=
  decide (decide ((tableFrame t).highLeft0.length=1)=decide (t%2=0) ∧
    decide ((tableFrame t).targetLeft.length=1)=
      decide (t%38∈([7,15,22,30,37] : List Nat)))

private theorem flags_zero :
    (List.range 38).all (fun t => frameFlagsB t)=true := by decide +kernel

private theorem flags_one :
    (List.range 38).all (fun t => frameFlagsB (t+38))=true := by decide +kernel

private theorem frame_flags (i : Fin 76) :
    decide ((tableFrame i.val).highLeft0.length=1)=decide (i.val%2=0) ∧
    decide ((tableFrame i.val).targetLeft.length=1)=
      decide (i.val%38∈([7,15,22,30,37] : List Nat)) := by
  by_cases hi : i.val<38
  · have h := (List.all_eq_true.mp flags_zero) i.val (List.mem_range.mpr hi)
    simpa only [frameFlagsB,decide_eq_true_eq] using h
  · have he : i.val-38+38=i.val := by omega
    have h := (List.all_eq_true.mp flags_one) (i.val-38) (List.mem_range.mpr (by omega))
    rw [he] at h
    simpa only [frameFlagsB,decide_eq_true_eq] using h

def phaseOutcomes (r t x : Nat) : List Nat :=
  outcomes (decide (t%2=0)) (decide (t%38∈([7,15,22,30,37] : List Nat)))
    (uniformValue t r) x

theorem phase_step_iff_mem_outcomes (r t x y : Nat) :
    phaseStep r t x y ↔ y∈phaseOutcomes r t x := by
  have hf := frame_flags ⟨t%76,Nat.mod_lt _ (by decide)⟩
  dsimp only at hf
  have h2 : (t%76)%2=t%2 := by omega
  have h38 : (t%76)%38=t%38 := by omega
  unfold phaseStep phaseOutcomes
  rw [hf.1,hf.2,h2,h38]
  exact step_iff_mem_outcomes _ _ _ _ _

#print axioms phase_step_iff_mem_outcomes
end UniformCapLeftTailDomains
