import CompactDonorNinePairProjectionObstruction
set_option autoImplicit false
set_option Elab.async false
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactSpatialTwelvePorts

example :
    Step 202 (⟨1,1,0⟩ : Port) 10 1 (portFamily 202 1) ∧
    Step 203 (⟨0,0,0⟩ : Port) 1 2 (portFamily 203 0) :=
  Rec0Rotation.CompactDonorNinePairProjectionObstruction.high42_pair_local_terminal_contact

example :
    Step 42 (⟨1,0,9⟩ : Port) 8 18 (portFamily 42 0) ∧
    Step 43 (⟨0,1,0⟩ : Port) 18 17 (portFamily 43 0) :=
  Rec0Rotation.CompactDonorNinePairProjectionObstruction.high43_pair_local_terminal_contact

#print Rec0Rotation.CompactDonorNinePairProjectionObstruction.high42_pair_local_terminal_contact
#print axioms Rec0Rotation.CompactDonorNinePairProjectionObstruction.high42_pair_local_terminal_contact
#print Rec0Rotation.CompactDonorNinePairProjectionObstruction.high43_pair_local_terminal_contact
#print axioms Rec0Rotation.CompactDonorNinePairProjectionObstruction.high43_pair_local_terminal_contact
