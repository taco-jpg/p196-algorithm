import CompactDonorBZeroLow48LeftEntry

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false

#check @Rec0Rotation.CompactDonorBZeroLow48LeftEntry.b_zero_low48_terminal_left_entry
#print Rec0Rotation.CompactDonorBZeroLow48LeftEntry.b_zero_low48_terminal_left_entry

example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch) (hB : B j=0)
    (h48 : (p (at80 j 48)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs s (fun k => portFamily k.val (E k))) :
    (r (at80 j 44)).lo=1 ∧
    (r (at80 j 44)).delay+(r (at80 j 44)).hi=6+3*(p (at80 j 52)).hi ∧
    z (at80 j 44)=5+3*(p (at80 j 52)).hi+9*(r (at80 j 44)).hi ∧
    (s (at80 j 44)).lo=(r (at80 j 44)).hi ∧
    (s (at80 j 44)).delay+(s (at80 j 44)).hi+5+3*(p (at80 j 52)).hi=
      z (at80 j 45)+(r (at80 j 44)).hi ∧
    9≤z (at80 j 45) ∧
    4+(r (at80 j 44)).hi≤
      (s (at80 j 44)).delay+(s (at80 j 44)).hi+3*(p (at80 j 52)).hi ∧
    (s (at80 j 43)).lo=0 ∧ (s (at80 j 43)).delay=0 ∧
    2*z (at80 j 43)+(s (at80 j 43)).hi=
      5+3*(p (at80 j 52)).hi+9*(r (at80 j 44)).hi := by
  exact Rec0Rotation.CompactDonorBZeroLow48LeftEntry.b_zero_low48_terminal_left_entry
    B p q r s x y z hfirst hsecond hthird hfourth j hB h48 E cs htail

#print axioms Rec0Rotation.CompactDonorBZeroLow48LeftEntry.b_zero_low48_terminal_left_entry
