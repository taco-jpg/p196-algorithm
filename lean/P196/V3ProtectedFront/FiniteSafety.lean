import P196.V3ProtectedFront.ExactContact
import P196.V3ProtectedFront.Safety

/-! Nonpalindromicity of the same ordinary orbit throughout the proved
protected interval, including its exact contact integer. This is finite. -/
namespace V3ProtectedFront.FiniteSafety
open Agent120.Neutral (orbit IsPal)
open V3ProtectedFront.Observation V3ProtectedFront.Horizon
open V3ProtectedFront.ExactContact V3ProtectedFront.Safety
set_option Elab.async false

theorem original_nonpal_through_contact
    (neutral a inner : Nat) (c : Fin 2) (T : Nat)
    (hT : T≤88*(a+1)+79) :
    ¬IsPal 10 (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) T) := by
  by_cases ht : T<88*(a+1)+79
  · obtain ⟨q,s,p,hv,hcert,hphase,hbalance⟩ :=
      original_reached_before_contact neutral a inner c T ht
    exact view_nonpal _ q s hv
  · have he : T=88*(a+1)+79 := by omega
    rw [he]
    obtain ⟨E,hframe⟩ := original_exact_boundary_frame neutral a inner c
    exact contact_nonpal _ E hframe

#print axioms original_nonpal_through_contact
end V3ProtectedFront.FiniteSafety
