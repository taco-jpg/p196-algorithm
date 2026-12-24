import P196.V3ProtectedFront.ExactContact
import P196.V3ProtectedFront.Uniqueness
import P196.P8ReturnReachability.Phase

/-! Exact timing of returns between the two captured original families.
The endpoint is an actual protected ordinary observation. The phase
equality is derived from the existing literal-cap injectivity theorem. -/
namespace V3ProtectedFront.ReturnTiming
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
open V3ProtectedFront.Window V3ProtectedFront.Observation
open V3ProtectedFront.Horizon V3ProtectedFront.Uniqueness
open V3LateRefill.ProtectedFrontCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem view_take_two (N q : Nat) (s : State) (hv : View N q s) :
    (sourceWord N).take 2=(cap s.phase).take 2 := by
  obtain ⟨E,he⟩ := hv
  rw [he]
  simp only [frame,observedPrefix,outerPrefix,List.append_assoc]
  apply List.take_append_of_le_length
  rw [(phase_bounds s.phase).1]
  decide

theorem view_phase_eq (N q q' : Nat) (s z : State)
    (hs : View N q s) (hz : View N q' z) : s.phase=z.phase := by
  exact P8ReturnReachability.cap_prefix_two_injective s.phase z.phase
    ((view_take_two N q s hs).symm.trans (view_take_two N q' z hz))

private theorem phase_five_table :
    (rows SourceCapture.phase5).all
      (fun r => decide (r.residue=19 → r.potential=23))=true := by
  decide +kernel

theorem phase_five_residue_nineteen_potential (s : State) (p : Nat)
    (hc : Certified s p) (hp : s.phase=SourceCapture.phase5)
    (hr : s.residue=19) : p=23 := by
  change (⟨s.residue,s.value,s.neighbor,p⟩ : Row) ∈ rows s.phase at hc
  rw [hp] at hc
  exact (of_decide_eq_true (List.all_eq_true.mp phase_five_table _ hc)) hr

private theorem position_residue (q : Nat) (s : State) (hr : s.residue<20) :
    (position q s-39)%20=s.residue := by
  unfold position observedPrefix
  rw [prefix_length]
  simp only [start]
  change (39+20*q+(s.residue+18)%20+2-39)%20=s.residue
  omega

/-- A return observed before protected contact loses exactly one outer
tile per88 ordinary steps. Neutral and inner reserves may differ. -/
theorem original_return_time
    (neutral a inner neutral' b inner' t : Nat) (c d : Fin 2)
    (hreach : Reached (SourceCapture.originalValue neutral (a+1) inner c)
      (a+1) (initialState c) 23 t)
    (hreturn :
      orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) t=
        SourceCapture.originalValue neutral' (b+1) inner' d) :
    t+88*b=88*a := by
  obtain ⟨q,s,p,hview,hcert,hphase,hbalance⟩ := hreach
  obtain ⟨htarget,hctarget,hptarget,hpositive⟩ :=
    original_source_view neutral' b inner' d
  have hvtarget :
      View (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) t)
        (b+1) (initialState d) := by
    rw [hreturn]
    exact htarget
  have hsamephase := view_phase_eq _ q (b+1) s (initialState d) hview hvtarget
  have hsameposition := certified_position_unique
    (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) t)
    q (b+1) p 23 s (initialState d)
    hview hvtarget hsamephase hcert hctarget
  have hresidue := position_residue q s (certified_bounds s p hcert).1
  have hr : s.residue=19 := by
    rw [hsameposition,hptarget] at hresidue
    omega
  have hp : p=23 :=
    phase_five_residue_nineteen_potential s p hcert hsamephase hr
  have hinitial := (original_source_view neutral a inner c).2.2.1
  rw [hp] at hbalance
  omega

/-- End-to-end source form: the exact contact theorem supplies the
protected observation, so no independent trace premise remains. -/
theorem original_return_time_before_contact
    (neutral a inner neutral' b inner' t : Nat) (c d : Fin 2)
    (ht : t<88*(a+1)+79)
    (hreturn :
      orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) t=
        SourceCapture.originalValue neutral' (b+1) inner' d) :
    t+88*b=88*a :=
  original_return_time neutral a inner neutral' b inner' t c d
    (ExactContact.original_reached_before_contact neutral a inner c t ht) hreturn

/-- Positive-time renewal cannot retain or increase the original outer
reserve before contact, even if the neutral and inner reserves change. -/
theorem original_no_nondecreasing_return
    (neutral a inner neutral' b inner' t : Nat) (c d : Fin 2)
    (ht0 : 0<t) (ht : t<88*(a+1)+79) (hab : a≤b) :
    orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) t≠
      SourceCapture.originalValue neutral' (b+1) inner' d := by
  intro hreturn
  have htime := original_return_time_before_contact
    neutral a inner neutral' b inner' t c d ht hreturn
  omega

#print axioms view_phase_eq
#print axioms phase_five_residue_nineteen_potential
#print axioms original_return_time
#print axioms original_return_time_before_contact
#print axioms original_no_nondecreasing_return
end V3ProtectedFront.ReturnTiming
