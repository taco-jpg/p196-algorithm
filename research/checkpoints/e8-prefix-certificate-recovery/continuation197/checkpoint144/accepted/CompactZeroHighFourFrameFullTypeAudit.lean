import CompactZeroHighFourFrame
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
#check @Rec0Rotation.CompactZeroHighFourFrame.zero_high_four_frame_no_terminal_cap
#print Rec0Rotation.CompactZeroHighFourFrame.zero_high_four_frame_no_terminal_cap
#print axioms Rec0Rotation.CompactZeroHighFourFrame.zero_high_four_frame_no_terminal_cap
example
    (E : Time → Fin 2) (cs : List Column) (p : Profile) (j : Epoch) (c : Nat)
    (h36 : p (at80 j 36)=(⟨0,0,0⟩ : Port))
    (h37 : p (at80 j 37)=(⟨0,1,0⟩ : Port))
    (h38 : p (at80 j 38)=(⟨1,c,6+c⟩ : Port))
    (h39 : p (at80 j 39)=(⟨0,1,0⟩ : Port)) :
    ¬Joined cs p (fun i => portFamily i.val (E i)) :=
  Rec0Rotation.CompactZeroHighFourFrame.zero_high_four_frame_no_terminal_cap
    E cs p j c h36 h37 h38 h39
