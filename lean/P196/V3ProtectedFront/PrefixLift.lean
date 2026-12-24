import P196.V3ProtectedFront.Window
import P196.P8SharpShield.Prefix

/-! Lift a finite protected-prefix check through arbitrary rec0 width.
The complete successor is obtained from established canonical normalization. -/
namespace V3ProtectedFront.PrefixLift
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
open V3ProtectedFront.Window
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem frame_bound (P E : List Nat)
    (hP : ∀ z ∈ P,z≤18) (hE : ∀ z ∈ E,z≤18) :
    ∀ z ∈ frame P E,z≤18 := by
  intro z hz
  simp only [frame,List.mem_append,List.mem_reverse] at hz
  rcases hz with (hz | hz) | hz
  · exact hP z hz
  · exact hE z hz
  · exact hP z hz

/-- A single finite prefix theorem supplies all positive outer widths. -/
theorem lift_one_tile_prefix (p : Fin 8) (a : Nat) (P Q E : List Nat)
    (hP : ∀ z ∈ P,z≤18) (hE : ∀ z ∈ E,z≤18)
    (hstep : PrefixStep (cap p++tile p++P)
      (cap (nextPhase p)++tile (nextPhase p)++Q)) :
    ∃ D,(∀ z ∈ D,z≤18) ∧
      sourceWord (val 10 (template p (a+1) (frame P E)))=
        frame (cap (nextPhase p)++rp (tile (nextPhase p)) (a+1)++Q) D := by
  have hC := frame_bound P E hP hE
  have hfixed :
      template p 1 (frame P E)=frame (cap p++tile p++P) E := by
    simp only [template,frame,rp,List.append_nil,List.nil_append,
      List.reverse_append,List.append_assoc]
  obtain ⟨D,hD,hd⟩ := prefixStep_sound
    (cap p++tile p++P) (cap (nextPhase p)++tile (nextPhase p)++Q) E hstep hE
  have hp := actual_pair_step p 0 (frame P E) hC
  change wordStep (template p 1 (frame P E))=
    template (nextPhase p) 0 (nextCore p (frame P E)) at hp
  rw [hfixed] at hp
  have hr : frame (cap (nextPhase p)++tile (nextPhase p)++Q) D=
      template (nextPhase p) 0 (frame (tile (nextPhase p)++Q) D) := by
    simp only [template,frame,rp,List.append_nil,List.nil_append,
      List.reverse_append,List.append_assoc]
  have hsame := hp.symm.trans hd
  rw [hr] at hsame
  have hc := template_injective_core (nextPhase p) 0 hsame
  have hraw := actual_pair_step p a (frame P E) hC
  change sourceWord (val 10 (template p (a+1) (frame P E)))=
    template (nextPhase p) a (nextCore p (frame P E)) at hraw
  rw [hc] at hraw
  refine ⟨D,hD,hraw.trans ?_⟩
  have hpre : cap (nextPhase p)++rp (tile (nextPhase p)) (a+1)++Q=
      cap (nextPhase p)++(rp (tile (nextPhase p)) a++(tile (nextPhase p)++Q)) := by
    simp only [rp_succ',List.append_assoc]
  rw [hpre]
  simp only [template,frame,List.reverse_append,reverse_rp,List.append_assoc]

#print axioms lift_one_tile_prefix
end V3ProtectedFront.PrefixLift
