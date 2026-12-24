import P196.V3LateRefill.ProtectedFrontCertificate

/-! A literal scope diagnostic for the residual W20/T240 head-nine pairs.
LOSS is an incomplete observation, never a physical contradiction.
This file makes no claim about existence or nonexistence of actual caps. -/
namespace V3ProtectedFront.ExceptionalHead
open V3LateRefill.ProtectedFrontCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def observed (neighbor : Nat) : State :=
  ⟨⟨5,by decide⟩,12,9,neighbor⟩

theorem background_four : bulk ⟨5,by decide⟩ 12=4 := by
  decide +kernel

/-- Neither possible inward carry determines a complete next front
in this two-coefficient observation model. -/
theorem finite_loss (x h : Nat) (hx : x=5 ∨ x=7) (hh : h≤1) :
    step (observed x) h=none := by
  have hh' : h=0 ∨ h=1 := by omega
  rcases hx with rfl | rfl <;>
    rcases hh' with rfl | rfl <;> decide +kernel

/-- The captured certificate cannot be applied to either literal pair.
This is failure of its hypothesis, not rejection of an ordinary orbit. -/
theorem not_certified (x p : Nat) (hx : x=5 ∨ x=7) :
    ¬Certified (observed x) p := by
  intro hc
  obtain ⟨s',delta,p',he,_,_,_⟩ :=
    step_certified (observed x) p 0 hc (by decide)
  rw [finite_loss x 0 hx (by decide)] at he
  cases he

#print axioms background_four
#print axioms finite_loss
#print axioms not_certified
end V3ProtectedFront.ExceptionalHead
