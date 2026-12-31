import CompactDonorZero50TailModes
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorZero50TailModes
set_option autoImplicit false
set_option Elab.async false
example
    (B : Branches) (p q r : Profile) (y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hr : ∀ i : Time, Valid i.val (r i))
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0) :
    TailModes (q (at80 j 46)) (r (at80 j 45)) (r (at80 j 46))
      (r (at80 j 47)) (z (at80 j 45)) (z (at80 j 46)) (z (at80 j 47))
      (q (at80 j 48)).hi ∧
    ((q (at80 j 48)).hi=1 → r (at80 j 48)=(⟨1,1,9⟩ : Port)) :=
  b_one_zero50_tail_modes B p q r y z hfirst hsecond hthird hr j hB hzero
#print Rec0Rotation.CompactDonorZero50TailModes.TailModes
#print Rec0Rotation.CompactDonorZero50TailModes.b_one_zero50_tail_modes
#print axioms Rec0Rotation.CompactDonorZero50TailModes.b_one_zero50_tail_modes
