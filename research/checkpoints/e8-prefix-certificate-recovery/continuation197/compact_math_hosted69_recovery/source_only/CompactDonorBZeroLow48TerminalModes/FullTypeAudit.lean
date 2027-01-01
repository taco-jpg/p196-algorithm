import CompactDonorBZeroLow48TerminalModes

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false

#check @Rec0Rotation.CompactDonorBZeroLow48TerminalModes.b_zero_low48_terminal_modes
#print Rec0Rotation.CompactDonorBZeroLow48TerminalModes.b_zero_low48_terminal_modes

example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch) (hB : B j=0)
    (h48 : (p (at80 j 48)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs s (fun k => portFamily k.val (E k))) :
    (p (at80 j 50)).hi=1 ∧ (q (at80 j 46)).hi=0 ∧
    (((p (at80 j 52)).hi=0 ∧ (q (at80 j 48)).hi=0 ∧
      y (at80 j 45)=9 ∧ y (at80 j 46)=9 ∧
      y (at80 j 47)=1 ∧ y (at80 j 48)=3 ∧
      r (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
      r (at80 j 46)=(⟨1,0,9⟩ : Port) ∧
      r (at80 j 47)=(⟨0,1,0⟩ : Port) ∧
      (r (at80 j 48)).lo=0 ∧
      (r (at80 j 48)).delay+(r (at80 j 48)).hi+3=y (at80 j 49)) ∨
    ((p (at80 j 52)).hi=1 ∧ (q (at80 j 48)).hi=1 ∧
      y (at80 j 45)=12 ∧ y (at80 j 46)=5 ∧
      y (at80 j 47)=7 ∧ y (at80 j 48)=14 ∧
      r (at80 j 45)=(⟨1,1,0⟩ : Port) ∧
      r (at80 j 46)=(⟨0,(r (at80 j 46)).hi,5+(r (at80 j 46)).hi⟩ : Port) ∧
      r (at80 j 47)=(⟨0,0,0⟩ : Port) ∧
      (r (at80 j 48)).lo=1 ∧
      (r (at80 j 48)).delay+(r (at80 j 48)).hi+4=y (at80 j 49))) := by
  exact Rec0Rotation.CompactDonorBZeroLow48TerminalModes.b_zero_low48_terminal_modes
    B p q r s x y z hfirst hsecond hthird hfourth j hB h48 E cs htail

#print axioms Rec0Rotation.CompactDonorBZeroLow48TerminalModes.b_zero_low48_terminal_modes
