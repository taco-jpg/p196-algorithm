import P196.UniformCapLeftTailDynamics.TripleCountermodel
import P196.UniformSixRelaxationProbe.StationaryTripleCycle
import Lean.Elab.Tactic.Omega

/-! Exact arithmetic transport from the unchanged stationary ThreeTailStep
to the original stationary-triple Row relation. The source fourth value and
its inlet are retained. A target-validity premise is necessary for Step;
the three update equations alone do not supply it. This file asserts no
physical realization, temporal period, or new graph enumeration. -/
namespace UniformSixRelaxationProbe.StationaryTripleTailBridge

open N76UniformLeftTailTemporal
open UniformCapLeftTailTriples (ThreeTailStep)
open StationaryTripleCycle

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- A six-value normalization of the existing reference clock.
private theorem uniform_next (p : Phase) :
    uniform (p.val+1) =
      (uniform p.val+uniform p.val/10)%10 +
        (uniform p.val+uniform p.val/10)%10 := by
  have checks : ∀ q : Phase,
      uniform (q.val+1) =
        (uniform q.val+uniform q.val/10)%10 +
          (uniform q.val+uniform q.val/10)%10 := by
    decide +kernel
  exact checks p

/-- Source validity and all three original target updates use exactly the
fourth value and inlet already supplied to ThreeTailStep. -/
theorem valid_and_updates_of_three_tail_step
    (p : Phase) (s r : Row)
    (h : ThreeTailStep (decide (p.val%2=0)) false
      (uniform p.val) s.v s.w s.z s.x s.inlet r.w r.z r.x) :
    Valid p s ∧ r.w=nextW p s ∧ r.z=nextZ p s ∧ r.x=nextX p s := by
  rcases h with ⟨hv,hi,_hw',htwo,hwupdate⟩
  rcases htwo with ⟨_hu,hz,hx,hw,_hk,_hz',_hx',hboundary,hxupdate,hzupdate⟩
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨hw,hz,hx,hv,hi,?_⟩
    rw [uniform_next p]
    by_cases he : p.val%2=0 <;>
      simpa [lowWCarry,lowZCarry,lowXCarry,he] using hboundary.symm
  · by_cases he : p.val%2=0 <;>
      simpa [nextW,lowWCarry,highWCarry,highZCarry,highXCarry,he] using hwupdate
  · by_cases he : p.val%2=0 <;>
      simpa [nextZ,lowWCarry,lowZCarry,highZCarry,highXCarry,he] using hzupdate
  · by_cases he : p.val%2=0 <;>
      simpa [nextX,lowWCarry,lowZCarry,lowXCarry,highXCarry,he] using hxupdate rfl

/-- Exact phase advancement; it does not make the row stream periodic. -/
theorem reference_phase_successor (t : Nat) : phase (t+1)=next (phase t) := by
  apply Fin.eq_of_val_eq
  change (t+1)%6=(t%6+1)%6
  simp only [Nat.add_mod,Nat.mod_mod]

private theorem uniform_at_phase (t : Nat) :
    uniform (phase t).val=uniform t := by
  simp only [phase,uniform,Nat.mod_mod]

private theorem parity_at_phase (t : Nat) :
    (phase t).val%2=t%2 := by
  change (t%6)%2=t%2
  omega

/-- The original absolute-time parity is retained exactly. -/
theorem reference_valid_and_updates_of_three_tail_step
    (t : Nat) (s r : Row)
    (h : ThreeTailStep (decide (t%2=0)) false
      (uniform t) s.v s.w s.z s.x s.inlet r.w r.z r.x) :
    Valid (phase t) s ∧
      r.w=nextW (phase t) s ∧ r.z=nextZ (phase t) s ∧ r.x=nextX (phase t) s := by
  apply valid_and_updates_of_three_tail_step (phase t) s r
  simpa only [uniform_at_phase,parity_at_phase] using h

/-- Original Step with the exact target Row, after its validity has been
supplied separately. No replacement fourth value or inlet is chosen. -/
theorem reference_step_of_three_tail_step
    (t : Nat) (s r : Row)
    (h : ThreeTailStep (decide (t%2=0)) false
      (uniform t) s.v s.w s.z s.x s.inlet r.w r.z r.x)
    (htarget : Valid (phase (t+1)) r) :
    Step (phase t) s r := by
  obtain ⟨hsource,hw,hz,hx⟩ :=
    reference_valid_and_updates_of_three_tail_step t s r h
  refine ⟨hsource,?_,hw,hz,hx⟩
  simpa only [reference_phase_successor] using htarget

#print axioms valid_and_updates_of_three_tail_step
#print axioms reference_phase_successor
#print axioms reference_valid_and_updates_of_three_tail_step
#print axioms reference_step_of_three_tail_step
end UniformSixRelaxationProbe.StationaryTripleTailBridge
