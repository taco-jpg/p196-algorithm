import CompactDonorHigh30Obstruction

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn

set_option autoImplicit false
set_option Elab.async false

example
    (B : Branches) (p q r s t : Profile) (x y z w : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s w t)
    (ht : ∀ i : Time, Valid i.val (t i)) (j : Epoch) :
    (p (at80 j ⟨30,by omega⟩)).hi=0 :=
  Rec0Rotation.CompactDonorHigh30Obstruction.patched_fifth_forces_low30 B p q r s t x y z w
    hfirst hsecond hthird hfourth hfifth ht j

#check @Rec0Rotation.CompactDonorHigh30Obstruction.patched_fifth_forces_low30
#print axioms Rec0Rotation.CompactDonorHigh30Obstruction.patched_fifth_forces_low30

example
    (x y z w v u : Column) (p q r s t a : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r)
    (h3 : Link r w s) (h4 : Link s v t) (h5 : Link t u a) :
    ∀ j : Epoch, (p (at80 j ⟨30,by omega⟩)).hi=0 :=
  Rec0Rotation.CompactDonorHigh30Obstruction.donor_six_links_low30 x y z w v u p q r s t a h0 h1 h2 h3 h4 h5

#check @Rec0Rotation.CompactDonorHigh30Obstruction.donor_six_links_low30
#print axioms Rec0Rotation.CompactDonorHigh30Obstruction.donor_six_links_low30
