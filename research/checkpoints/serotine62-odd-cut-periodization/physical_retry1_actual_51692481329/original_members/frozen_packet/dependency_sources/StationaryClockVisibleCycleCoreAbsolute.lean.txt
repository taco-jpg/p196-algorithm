import P196.UniformSixRelaxationProbe.StationaryClockComplement
import P196.UniformSixRelaxationProbe.StationaryTripleCore
import P196.UniformSixRelaxationProbe.PeriodicSegment

/-!
Visible-return core membership on an arbitrary absolute-time window.
The original parity and uniform clock are evaluated at start+t throughout.
Only w/z/x return; all supplied source ports before N remain unchanged.
Source only: uncompiled, with pending StationaryClockComplement dependency.
This separate strengthened draft does not change the current fixed gate or
the preserved start-zero source StationaryClockVisibleCycleCore.
-/
namespace UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsolute

open N76UniformCapGluing
open UniformCapLeftTailTriples (ThreeTailStep)
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryTripleTailBridge
open StationaryClockComplement

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Accepted phase preservation, retaining both the absolute start and rotation. -/
private theorem normalized_phase_mod (rotation start N t : Nat) (hN : 6 ∣ N) :
    normalizedPhase rotation (start+t%N) =
      normalizedPhase rotation (start+t) := by
  apply Fin.eq_of_val_eq
  change (start+t%N+clockOffset rotation)%6 =
    (start+t+clockOffset rotation)%6
  simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    PeriodicSegment.phase_preserved (start+clockOffset rotation) N 6 t hN

/-- An arbitrary absolute-time window with three visible returns places
every original source row in the normalized saved core. Its absolute
parity, rotated clock, fourth source coefficient and inlet are retained.
No hidden return, quotient return or terminal-row conclusion is asserted. -/
theorem three_visible_return_in_saved_core
    (rotation start N : Nat) (hN : 0<N) (hperiod : 6 ∣ N)
    (a : Nat → Row)
    (hedges : ∀ t, t<N →
      ThreeTailStep (decide ((start+t)%2=0)) false (sixValue rotation (start+t))
        (a t).v (a t).w (a t).z (a t).x (a t).inlet
        (a (t+1)).w (a (t+1)).z (a (t+1)).x)
    (hw : (a N).w = (a 0).w)
    (hz : (a N).z = (a 0).z)
    (hx : (a N).x = (a 0).x) :
    ∀ t, t<N → ∃ j : Fin coreCount,
      coreId j = encode (normalizedPhase rotation (start+t))
        (normalizeVertex rotation (project (a t))) := by
  let c : Nat → Row := fun s => if s=N then a 0 else a s
  let f : Nat → Row := fun s => normalizeRow rotation (c s)
  have hc : ∀ s, s<N → c s = a s := by
    intro s hs
    have hne : s≠N := by omega
    simp only [c,if_neg hne]
  have hcN : c N = a 0 := by simp [c]
  have hc0 : c 0 = a 0 := by simp [c]
  have hend : f (0+N) = f 0 := by
    simp only [Nat.zero_add,f,hcN,hc0]

  have hphaseN :
      normalizedPhase rotation (start+N) = normalizedPhase rotation start := by
    simpa only [Nat.mod_self,Nat.add_zero] using
      (normalized_phase_mod rotation start N N hperiod).symm

  have hvalid : ∀ s, s<N →
      Valid (normalizedPhase rotation (start+s)) (normalizeRow rotation (a s)) := by
    intro s hs
    exact (reference_valid_and_updates_of_three_tail_step
      (start+s+clockOffset rotation)
      (normalizeRow rotation (a s)) (normalizeRow rotation (a (s+1)))
      (normalized_three_tail rotation (start+s)
        (a s) (a (s+1)) (hedges s hs))).1

  have hpatched : ∀ s, s<N →
      ThreeTailStep (decide ((start+s)%2=0)) false (sixValue rotation (start+s))
        (c s).v (c s).w (c s).z (c s).x (c s).inlet
        (c (s+1)).w (c (s+1)).z (c (s+1)).x := by
    intro s hs
    rw [hc s hs]
    by_cases he : s+1=N
    · have hnext : c (s+1) = a 0 := by rw [he,hcN]
      rw [hnext]
      have h := hedges s hs
      rw [he] at h
      simpa only [hw,hz,hx] using h
    · rw [hc (s+1) (by omega)]
      exact hedges s hs

  have hclosed : ∀ s, s<N →
      Step (normalizedPhase rotation (start+s)) (f s) (f (s+1)) := by
    intro s hs
    have htarget :
        Valid (normalizedPhase rotation (start+(s+1)))
          (normalizeRow rotation (c (s+1))) := by
      by_cases he : s+1=N
      · rw [he,hcN,hphaseN]
        simpa only [Nat.add_zero] using hvalid 0 hN
      · rw [hc (s+1) (by omega)]
        exact hvalid (s+1) (by omega)
    apply normalized_step rotation (start+s) (c s) (c (s+1)) (hpatched s hs)
    simpa only [Nat.add_assoc] using htarget

  have hrepeat := PeriodicSegment.repeat_edges f
    (fun q s r => Step (normalizedPhase rotation (start+q)) s r)
    0 N 6 hN hperiod hend (by
      intro s hs
      simpa only [Nat.zero_add,
        normalized_phase_mod rotation start 6 s (Nat.dvd_refl 6)] using hclosed s hs)
  let g : Nat → Row := PeriodicSegment.repeatSegment f 0 N
  have hstep : ∀ s,
      Step (normalizedPhase rotation (start+s)) (g s) (g (s+1)) := by
    intro s
    simpa only [Nat.zero_add,
      normalized_phase_mod rotation start 6 s (Nat.dvd_refl 6)] using hrepeat s
  have hphase : ∀ s,
      normalizedPhase rotation (start+(s+1)) =
        next (normalizedPhase rotation (start+s)) := by
    intro s
    simpa only [normalizedPhase,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      reference_phase_successor (start+s+clockOffset rotation)

  have hlarge : 6≤N := by
    rcases hperiod with ⟨k,hk⟩
    omega
  intro t ht
  obtain ⟨j,hj⟩ := StationaryTripleCore.finite_path_in_saved_core
    (t+N+6) (fun s => normalizedPhase rotation (start+s))
    (fun s _ => hphase s) g (fun s _ => hstep s)
    (t+N) (by omega) (by omega)

  have hrow : g t = normalizeRow rotation (a t) := by
    change normalizeRow rotation (c (0+t%N)) = normalizeRow rotation (a t)
    rw [Nat.zero_add,Nat.mod_eq_of_lt ht,hc t ht]
  have hrowCopy : g (t+N) = normalizeRow rotation (a t) :=
    (PeriodicSegment.repeat_periodic f 0 N t).trans hrow
  have hmod : (t+N)%N=t := by
    simpa only [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod] using
      (Nat.mod_eq_of_lt ht)
  have hphaseCopy :
      normalizedPhase rotation (start+(t+N)) =
        normalizedPhase rotation (start+t) := by
    have hp := normalized_phase_mod rotation start N (t+N) hperiod
    rw [hmod] at hp
    exact hp.symm
  rw [hphaseCopy,hrowCopy] at hj
  have hport := hedges t ht
  rw [normalized_project rotation (a t) hport.1 hport.2.1] at hj
  exact ⟨j,hj⟩

/-- Type-check the original start-zero contract as a specialization.
This is private and adds no second public endpoint. -/
private theorem start_zero_recovers_original
    (rotation N : Nat) (hN : 0<N) (hperiod : 6 ∣ N)
    (a : Nat → Row)
    (hedges : ∀ t, t<N →
      ThreeTailStep (decide (t%2=0)) false (sixValue rotation t)
        (a t).v (a t).w (a t).z (a t).x (a t).inlet
        (a (t+1)).w (a (t+1)).z (a (t+1)).x)
    (hw : (a N).w = (a 0).w)
    (hz : (a N).z = (a 0).z)
    (hx : (a N).x = (a 0).x) :
    ∀ t, t<N → ∃ j : Fin coreCount,
      coreId j = encode (normalizedPhase rotation t)
        (normalizeVertex rotation (project (a t))) := by
  have hzero := three_visible_return_in_saved_core rotation 0 N hN hperiod a
    (by
      intro t ht
      simpa only [Nat.zero_add] using hedges t ht) hw hz hx
  simpa only [Nat.zero_add] using hzero

#print axioms three_visible_return_in_saved_core

end UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsolute
