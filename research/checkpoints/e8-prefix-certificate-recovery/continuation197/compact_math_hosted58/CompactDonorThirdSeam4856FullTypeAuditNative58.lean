import CompactDonorThirdSeam4856
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorThirdSeam4856
set_option autoImplicit false
set_option Elab.async false

example
    (B : Branches) (p q r : Profile) (y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hr : ∀ i : Time, Valid i.val (r i))
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0) :
    ZeroFiftyReadout p q r z j :=
  b_one_zero_fifty B p q r y z hfirst hsecond hthird hr j hB hzero

example
    (B : Branches) (p q r : Profile) (y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hr : ∀ i : Time, Valid i.val (r i))
    (j : Epoch) (hB : B j=1) :
    1≤(p (at80 j 50)).hi+(p (at80 j 54)).hi :=
  b_one_high_fifty_fiftyfour B p q r y z hfirst hsecond hthird hr j hB

example
    (x y z w : Column) (p q r s : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) (h3 : Link r w s) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch, B j=1 →
        1≤(p (at80 j 50)).hi+(p (at80 j 54)).hi ∧
        ((p (at80 j 50)).hi=0 → ZeroFiftyReadout p q r z j) :=
  donor_four_links_late_constraints x y z w p q r s h0 h1 h2 h3

#check @Rec0Rotation.CompactDonorThirdSeam4856.b_one_zero_fifty
#check @Rec0Rotation.CompactDonorThirdSeam4856.b_one_high_fifty_fiftyfour
#check @Rec0Rotation.CompactDonorThirdSeam4856.donor_four_links_late_constraints

#print axioms Rec0Rotation.CompactDonorThirdSeam4856.b_one_zero_fifty
#print axioms Rec0Rotation.CompactDonorThirdSeam4856.b_one_high_fifty_fiftyfour
#print axioms Rec0Rotation.CompactDonorThirdSeam4856.donor_four_links_late_constraints
