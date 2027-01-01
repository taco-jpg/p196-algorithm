import CompactDonorBZeroHigh48Terminal
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
#check @Rec0Rotation.CompactDonorBZeroHigh48Terminal.b_zero_high48_high_second48_no_terminal_cap
#print Rec0Rotation.CompactDonorBZeroHigh48Terminal.b_zero_high48_high_second48_no_terminal_cap
#print axioms Rec0Rotation.CompactDonorBZeroHigh48Terminal.b_zero_high48_high_second48_no_terminal_cap
example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) (hfourth : Link r z s)
    (j : Epoch) (hB : B j=0) (hP48 : (p (at80 j 48)).hi=1)
    (hQ48 : (q (at80 j 48)).hi=1)
    (E : Time → Fin 2) (cs : List Column) :
    ¬ Joined cs s (fun i => portFamily i.val (E i)) :=
  Rec0Rotation.CompactDonorBZeroHigh48Terminal.b_zero_high48_high_second48_no_terminal_cap
    B p q r s x y z hfirst hsecond hthird hfourth j hB hP48 hQ48 E cs
