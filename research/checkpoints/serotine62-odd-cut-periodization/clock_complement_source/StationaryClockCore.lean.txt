import P196.UniformSixRelaxationProbe.StationaryClockComplement
import P196.UniformSixRelaxationProbe.StationaryTripleCore

/-!
Finite saved-core consumers for an arbitrary original six-clock rotation.
Every coefficient and inlet is taken from the supplied Row stream.
The terminal normalized row is either explicitly valid or is the source of
one further original ThreeTailStep. No returning or periodic row is assumed.
Source only until strict compilation, same-object replay, and imported audit.
-/
namespace UniformSixRelaxationProbe.StationaryClockCore

open N76UniformCapGluing
open UniformCapLeftTailTriples (ThreeTailStep)
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData
open StationaryTripleTailBridge StationaryClockComplement

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem normalized_phase_successor (rotation t : Nat) :
    normalizedPhase rotation (t+1) = next (normalizedPhase rotation t) := by
  simpa only [normalizedPhase,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    reference_phase_successor (t+clockOffset rotation)

private theorem normalized_source_valid (rotation t : Nat) (s r : Row)
    (h : ThreeTailStep (decide (t%2=0)) false (sixValue rotation t)
      s.v s.w s.z s.x s.inlet r.w r.z r.x) :
    Valid (normalizedPhase rotation t) (normalizeRow rotation s) := by
  exact (reference_valid_and_updates_of_three_tail_step
    (t+clockOffset rotation) (normalizeRow rotation s) (normalizeRow rotation r)
    (normalized_three_tail rotation t s r h)).1

/-- The exact supplied finite stream enters the saved core after the
accepted two-step left margin and before the accepted six-step right margin.
Only the terminal normalized validity is a separate premise. -/
theorem finite_three_tail_in_saved_core
    (rotation T : Nat) (a : Nat → Row)
    (hstep : ∀ s, s<T →
      ThreeTailStep (decide (s%2=0)) false (sixValue rotation s)
        (a s).v (a s).w (a s).z (a s).x (a s).inlet
        (a (s+1)).w (a (s+1)).z (a (s+1)).x)
    (hterminal : Valid (normalizedPhase rotation T) (normalizeRow rotation (a T)))
    (t : Nat) (left : 2≤t) (right : t+6≤T) :
    ∃ j : Fin coreCount,
      coreId j = encode (normalizedPhase rotation t)
        (normalizeVertex rotation (project (a t))) := by
  have hsource : ∀ s, s<T →
      Valid (normalizedPhase rotation s) (normalizeRow rotation (a s)) := by
    intro s hs
    exact normalized_source_valid rotation s (a s) (a (s+1)) (hstep s hs)
  have hnormalized : ∀ s, s<T →
      Step (normalizedPhase rotation s)
        (normalizeRow rotation (a s)) (normalizeRow rotation (a (s+1))) := by
    intro s hs
    apply normalized_step rotation s (a s) (a (s+1)) (hstep s hs)
    by_cases hn : s+1<T
    · exact hsource (s+1) hn
    · have he : s+1=T := by omega
      rw [he]
      exact hterminal
  obtain ⟨j,hj⟩ := StationaryTripleCore.finite_path_in_saved_core
    T (normalizedPhase rotation)
    (fun s _ => normalized_phase_successor rotation s)
    (fun s => normalizeRow rotation (a s)) hnormalized t left right
  have ht : t<T := by omega
  have hrow := hstep t ht
  have hv : (a t).v≤18 := hrow.1
  have hi : (a t).inlet≤1 := hrow.2.1
  refine ⟨j,?_⟩
  rw [normalized_project rotation (a t) hv hi] at hj
  exact hj

/-- The original outgoing edge at T supplies validity of exactly a T.
The same accepted two/six margins are retained; no target port is replaced. -/
theorem finite_three_tail_in_saved_core_with_terminal_edge
    (rotation T : Nat) (a : Nat → Row)
    (hstep : ∀ s, s≤T →
      ThreeTailStep (decide (s%2=0)) false (sixValue rotation s)
        (a s).v (a s).w (a s).z (a s).x (a s).inlet
        (a (s+1)).w (a (s+1)).z (a (s+1)).x)
    (t : Nat) (left : 2≤t) (right : t+6≤T) :
    ∃ j : Fin coreCount,
      coreId j = encode (normalizedPhase rotation t)
        (normalizeVertex rotation (project (a t))) := by
  exact finite_three_tail_in_saved_core rotation T a
    (fun s hs => hstep s (Nat.le_of_lt hs))
    (normalized_source_valid rotation T (a T) (a (T+1))
      (hstep T (Nat.le_refl T))) t left right

#print axioms finite_three_tail_in_saved_core
#print axioms finite_three_tail_in_saved_core_with_terminal_edge

end UniformSixRelaxationProbe.StationaryClockCore
