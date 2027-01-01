import CompactDonorBZeroLow48TenObstruction

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false

#check @Rec0Rotation.CompactDonorBZeroLow48TenObstruction.b_zero_low48_ten_no_terminal_cap
#print Rec0Rotation.CompactDonorBZeroLow48TenObstruction.b_zero_low48_ten_no_terminal_cap

example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch) (hB : B j=0)
    (h48 : (p (at80 j 48)).hi=0) (h45 : y (at80 j 45)=10)
    (E : Time → Fin 2) (cs : List Column) :
    ¬ Joined cs s (fun k => portFamily k.val (E k)) := by
  exact Rec0Rotation.CompactDonorBZeroLow48TenObstruction.b_zero_low48_ten_no_terminal_cap
    B p q r s x y z hfirst hsecond hthird hfourth j hB h48 h45 E cs

#print axioms Rec0Rotation.CompactDonorBZeroLow48TenObstruction.b_zero_low48_ten_no_terminal_cap
