import P196.UniformSixRelaxationProbe.CoherentFifthStream
import P196.UniformSixRelaxationProbe.ReturnedTwelveCoherentFourth

/-!
A shared fifth coefficient and carry over the returned observed twelve-cycle.
The observed streams and the shared fourth pair are exactly those in
ReturnedTwelveCoherentFourth.  The new fifth pair is shared at every time;
only the sixth predecessor and its zero inward carry are edge-local.

The finite certificate checks the unchanged original FourTailStep, the
fifth stationary equation, and both fifth odd guards at all twelve phases.
The fourth odd-guard statements from the imported source are reused directly.
Both closing windows 11 -> 0 and 11 -> 0 -> 1 are included by the common clock.

This source is pending Lean verification.  It asserts abstract stationary
compatibility, not physical realization or a decimal reverse-and-add return.
Candidate provenance: issue481 comment8043791012 / Serotine message1173.
-/
namespace UniformSixRelaxationProbe.ReturnedTwelveCoherentFifth

open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples N76UniformCapGluing
open CoherentFifthStream
open ReturnedTwelveCoherentFourth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- The same fifth coefficient and its preceding carry at every time. -/
def n : Nat → Nat := cycle [6,11,3,12,5,11,3,11,2,10,1,2]
def j : Nat → Nat := cycle [0,1,0,0,0,0,0,0,0,1,0,1]

/-- Sixth predecessor used on each edge, with inward carry zero.  No
temporal evolution equation for this sixth predecessor is asserted. -/
def m : Nat → Nat := cycle [5,10,9,0,6,0,8,0,8,10,1,10]

/-- Exact row data for the shared fourth/fifth pair.  The original fourth
odd guards are reused from ReturnedTwelveCoherentFourth in the consumer. -/
def RowCertificate (t : Nat) : Prop :=
  (v t ≤ 18 ∧ k t ≤ 1 ∧ b t = (v t + k t) / 10 ∧
    n t ≤ 18 ∧ j t ≤ 1 ∧ k t = (n t + j t) / 10) ∧
  (m t ≤ 18 ∧ 0 ≤ 1 ∧ j t = (m t + 0) / 10 ∧
    FourTailStep (decide (t % 2 = 0)) false
      (u t) (n t) (v t) (w t) (z t) (x t) (j t)
      (v (t + 1)) (w (t + 1)) (z (t + 1)) (x (t + 1)) ∧
    n (t + 1) = (n t + j t) % 10 +
      (if t % 2 = 0 then
        (m t + (n t + highN (u t) (v t) (w t) (z t) (x t)) / 10) % 10
      else (n t + highN (u t) (v t) (w t) (z t) (x t)) % 10)) ∧
  (t % 2 = 1 →
    (10 ≤ n t → n t ≤ 14 → n (t + 1) = 2 * (n t - 10) →
      2 * (n t - 10) + 1 ≤ n (t + 2)) ∧
    (4 ≤ n t → n t ≤ 8 → n (t + 1) = 2 * n t + 2 →
      n (t + 2) ≤ 2 * n t + 1))

set_option synthInstance.maxSize 4096 in
/-- All twelve original rows, including the real closing edge and the
closing odd guard.  This proof uses kernel reduction, not native_decide. -/
theorem literal_twelve : ∀ i : Fin 12, RowCertificate i.val := by
  intro i
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨
      i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 := by omega
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
  all_goals
    rw [hi]
    unfold RowCertificate FourTailStep ThreeTailStep TwoTailStep highN
    decide +kernel

private theorem cycle_mod (xs : List Nat) (t : Nat) :
    cycle xs (t % 12) = cycle xs t := by
  simp only [cycle, Nat.mod_mod]

private theorem cycle_mod_add (xs : List Nat) (t a : Nat) :
    cycle xs (t % 12 + a) = cycle xs (t + a) := by
  simp only [cycle, Nat.mod_add_mod]

/-- Modulo reduction preserves absolute parity, successors, and both odd
guard windows. -/
theorem rowCertificate_all (t : Nat) : RowCertificate t := by
  have h := literal_twelve ⟨t % 12, Nat.mod_lt t (by decide)⟩
  have hp : (t % 12) % 2 = t % 2 :=
    Nat.mod_mod_of_dvd t (by decide : 2 ∣ 12)
  change RowCertificate (t % 12) at h
  simpa only [RowCertificate, u, w, z, x, b, v, k, n, j, m,
    cycle_mod, cycle_mod_add, hp] using h

/-- The complete fifth pair returns on the same twelve-step clock as the
observed data and the previously supplied fourth pair. -/
theorem same_fifth_port_period_twelve (t : Nat) :
    (n (t + 12), j (t + 12)) = (n t, j t) := by
  simp only [n, j, cycle, Nat.add_mod_right]

/-- All horizons use the SAME explicit v,k,n,j.  The fourth edge consumes
this n,j pair directly; it is not borrowed with different edge witnesses. -/
theorem coherent_every_horizon (T : Nat) :
    CoherentFifthUpTo T u w z x b := by
  refine ⟨v, k, n, j, ?_, ?_, ?_⟩
  · intro t _
    exact (rowCertificate_all t).1
  · intro t _
    exact ⟨m t, 0, (rowCertificate_all t).2.1⟩
  · intro t _ hodd
    exact ⟨(ReturnedTwelveCoherentFourth.rowCertificate_all t).2.2 hodd,
      (rowCertificate_all t).2.2 hodd⟩

/-- Direct interface to the original uniform six bulk, reusing its exact
literal correspondence from the fourth-stream certificate. -/
theorem coherent_every_horizon_sixValue (T : Nat) :
    CoherentFifthUpTo T (sixValue 0) w z x b := by
  have hu : u = sixValue 0 :=
    funext ReturnedTwelveCoherentFourth.bulk_eq_sixValue
  simpa only [hu] using coherent_every_horizon T

#print axioms literal_twelve
#print axioms rowCertificate_all
#print axioms same_fifth_port_period_twelve
#print axioms coherent_every_horizon
#print axioms coherent_every_horizon_sixValue

end UniformSixRelaxationProbe.ReturnedTwelveCoherentFifth
