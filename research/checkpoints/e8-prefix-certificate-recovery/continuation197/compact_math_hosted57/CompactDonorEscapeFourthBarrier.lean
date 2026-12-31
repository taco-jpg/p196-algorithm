import CompactDonorEscapeFourColumns

/-! Exact continuation boundary of the selected four-column construction.
This uses only three already-defined full ports and the original Step.
It does not classify alternative fourth profiles or alter the four-Link source. -/
namespace Rec0Rotation.CompactDonorEscapeFourthBarrier
open W20Spatial
open Rec0Rotation.CompactDonorEscapeFourColumns
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem fourth_barrier_ports :
    profileFour (⟨34,by omega⟩ : Time)=(⟨1,0,7⟩ : Port) ∧
    profileFour (⟨35,by omega⟩ : Time)=(⟨1,0,0⟩ : Port) ∧
    profileFour (⟨36,by omega⟩ : Time)=(⟨0,0,1⟩ : Port) := by
  exact ⟨rfl,rfl,rfl⟩

/-- The selected fourth target has no further original spatial Link.
The contradiction uses the source ports themselves; no target Valid
assumption or donor-table recomputation is required. -/
theorem profile_four_no_next_link (p : Profile) (x : Column)
    (h : Link profileFour x p) : False := by
  have h34 := h (⟨34,by omega⟩ : Time)
  have h35 := h (⟨35,by omega⟩ : Time)
  have h36 := h (⟨36,by omega⟩ : Time)
  change Step 34 (profileFour ⟨34,by omega⟩) (x ⟨34,by omega⟩)
    (x ⟨35,by omega⟩) (p ⟨34,by omega⟩) at h34
  change Step 35 (profileFour ⟨35,by omega⟩) (x ⟨35,by omega⟩)
    (x ⟨36,by omega⟩) (p ⟨35,by omega⟩) at h35
  change Step 36 (profileFour ⟨36,by omega⟩) (x ⟨36,by omega⟩)
    (x ⟨37,by omega⟩) (p ⟨36,by omega⟩) at h36
  rw [fourth_barrier_ports.1] at h34
  rw [fourth_barrier_ports.2.1] at h35
  rw [fourth_barrier_ports.2.2] at h36
  have index34 : (⟨34,by omega⟩ : Time)=(34 : Time) := by
    apply Fin.ext
    change (34 : Nat)=(34 : Time).val
    decide +kernel
  have index35 : (⟨35,by omega⟩ : Time)=(35 : Time) := by
    apply Fin.ext
    change (35 : Nat)=(35 : Time).val
    decide +kernel
  have index36 : (⟨36,by omega⟩ : Time)=(36 : Time) := by
    apply Fin.ext
    change (36 : Nat)=(36 : Time).val
    decide +kernel
  have index37 : (⟨37,by omega⟩ : Time)=(37 : Time) := by
    apply Fin.ext
    change (37 : Nat)=(37 : Time).val
    decide +kernel
  simp only [index34,index35,index36,index37] at h34 h35 h36
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance] at h36
  have hx36 : x (36 : Time)=1 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance] at h35
  have hx35 : x (35 : Time)=0 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance] at h34
  omega

#check @fourth_barrier_ports
#print axioms fourth_barrier_ports
#check @profile_four_no_next_link
#print axioms profile_four_no_next_link
end Rec0Rotation.CompactDonorEscapeFourthBarrier
