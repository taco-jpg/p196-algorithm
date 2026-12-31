import W20Spatial.Edge
import CompactSpatialTwelvePorts

/-! Exact shared-coefficient local contacts. These are consecutive original
Step constraints, not complete Profile/Link or Joined realizations. -/
namespace Rec0Rotation.CompactDonorNinePairProjectionObstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000

theorem high42_pair_local_terminal_contact :
    Step 202 (⟨1,1,0⟩ : Port) 10 1 (portFamily 202 1) ∧
    Step 203 (⟨0,0,0⟩ : Port) 1 2 (portFamily 203 0) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,portFamily]

theorem high43_pair_local_terminal_contact :
    Step 42 (⟨1,0,9⟩ : Port) 8 18 (portFamily 42 0) ∧
    Step 43 (⟨0,1,0⟩ : Port) 18 17 (portFamily 43 0) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,portFamily]

#print axioms high42_pair_local_terminal_contact
#print axioms high43_pair_local_terminal_contact
end Rec0Rotation.CompactDonorNinePairProjectionObstruction
