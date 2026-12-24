import P196.V3ProtectedFront.PrefixLift

/-! Exact preservation of the rec0 prefix before the four-cell front
window. Two periodic cells insulate that prefix from the actual interior. -/
namespace V3ProtectedFront.PrefixPreservation
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
open V3ProtectedFront.Window V3ProtectedFront.PrefixLift
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def pad (p : Fin 8) (r : Fin 20) : List Nat :=
  (tile p).take r.val++[(tile p).getD r.val 0,(tile p).getD ((r.val+1)%20) 0]

def paddedPrefix (p : Fin 8) (q : Nat) (r : Fin 20) : List Nat :=
  outerPrefix p q r++[(tile p).getD r.val 0,(tile p).getD ((r.val+1)%20) 0]

private theorem pad_bound (p : Fin 8) (r : Fin 20) : ∀ z ∈ pad p r,z≤18 := by
  have h : ∀ p : Fin 8,∀ r : Fin 20,
      (pad p r).all (fun z => decide (z≤18))=true := by decide +kernel
  intro z hz
  exact of_decide_eq_true (List.all_eq_true.mp (h p r) z hz)

theorem checked_zero (p : Fin 8) (r : Fin 20) :
    PrefixStep (cap p++pad p r)
      (cap (nextPhase p)++(tile (nextPhase p)).take r.val) := by
  have h : ∀ p : Fin 8,∀ r : Fin 20,
      PrefixStep (cap p++pad p r)
        (cap (nextPhase p)++(tile (nextPhase p)).take r.val) := by
    unfold PrefixStep
    decide +kernel
  exact h p r

theorem checked_one (p : Fin 8) (r : Fin 20) :
    PrefixStep (cap p++tile p++pad p r)
      (cap (nextPhase p)++tile (nextPhase p)++(tile (nextPhase p)).take r.val) := by
  have h : ∀ p : Fin 8,∀ r : Fin 20,
      PrefixStep (cap p++tile p++pad p r)
        (cap (nextPhase p)++tile (nextPhase p)++(tile (nextPhase p)).take r.val) := by
    unfold PrefixStep
    decide +kernel
  exact h p r

/-- Preservation reaches the precise beginning of the moving window,
including windows with no complete tile between the cap and the cut. -/
theorem raw_prefix_preserved (p : Fin 8) (q : Nat) (r : Fin 20)
    (E : List Nat) (hE : ∀ z ∈ E,z≤18) :
    ∃ D,(∀ z ∈ D,z≤18) ∧
      wordStep (frame (paddedPrefix p q r) E)=
        frame (outerPrefix (nextPhase p) q r) D := by
  cases q with
  | zero =>
    simpa only [paddedPrefix,outerPrefix,pad,rp,List.nil_append,
      List.append_assoc] using prefixStep_sound
        (cap p++pad p r) (cap (nextPhase p)++(tile (nextPhase p)).take r.val)
        E (checked_zero p r) hE
  | succ q =>
    have h := lift_one_tile_prefix p q (pad p r) ((tile (nextPhase p)).take r.val)
      E (pad_bound p r) hE (checked_one p r)
    have he : template p (q+1) (frame (pad p r) E)=
        frame (paddedPrefix p (q+1) r) E := by
      simp only [template,frame,paddedPrefix,outerPrefix,pad,
        List.reverse_append,reverse_rp,List.append_assoc]
    change ∃ D,(∀ z ∈ D,z≤18) ∧
      wordStep (template p (q+1) (frame (pad p r) E))=
        frame (cap (nextPhase p)++rp (tile (nextPhase p)) (q+1)++
          (tile (nextPhase p)).take r.val) D at h
    simpa only [he,outerPrefix,List.append_assoc] using h

theorem ordinary_prefix_preserved (N : Nat) (p : Fin 8) (q : Nat) (r : Fin 20)
    (E : List Nat) (hE : ∀ z ∈ E,z≤18)
    (hs : sourceWord N=frame (paddedPrefix p q r) E) :
    ∃ D,(∀ z ∈ D,z≤18) ∧
      sourceWord (step 10 N)=frame (outerPrefix (nextPhase p) q r) D := by
  obtain ⟨D,hD,hd⟩ := raw_prefix_preserved p q r E hE
  refine ⟨D,hD,?_⟩
  calc
    sourceWord (step 10 N)=wordStep (sourceWord N) := by
      change pairs (digits 10 (step 10 N))=
        pairs (digits 10 (val 10 (pairs (digits 10 N))))
      rw [step_eq_val_pairs 10 (by decide) N]
    _=frame (outerPrefix (nextPhase p) q r) D := by rw [hs,hd]

/-- The literal rec0 cap forces its actual normalization clock for every
bounded finite centre. This still requires that the cap is present. -/
theorem frame_clock (p : Fin 8) (E : List Nat) (hE : ∀ z ∈ E,z≤18) :
    (norm 10 (frame (cap p) E) 0).2=1-p.val%2 := by
  have hc := norm_carry_le_one 10 (by decide) (cap p) 0
    (cap_bounded p) (by decide)
  have he := norm_carry_le_one 10 (by decide) E (norm 10 (cap p) 0).2 hE hc
  have hf : ∀ p : Fin 8,∀ h : Fin 2,
      (norm 10 (cap p).reverse h.val).2=1-p.val%2 := by decide +kernel
  have h := hf p ⟨(norm 10 E (norm 10 (cap p) 0).2).2,by omega⟩
  simpa only [frame,norm_append] using h

#print axioms checked_zero
#print axioms checked_one
#print axioms raw_prefix_preserved
#print axioms ordinary_prefix_preserved
#print axioms frame_clock
end V3ProtectedFront.PrefixPreservation
