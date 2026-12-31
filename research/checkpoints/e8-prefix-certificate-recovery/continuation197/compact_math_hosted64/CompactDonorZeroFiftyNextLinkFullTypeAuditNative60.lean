import CompactDonorZeroFiftyNextLink
namespace Rec0Rotation.CompactDonorZeroFiftyNextLinkFullTypeAudit
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactDonorZeroFiftyNextLink
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

#print Rec0Rotation.CompactDonorZeroFiftyNextLink.NextReadout

example
    (p q r s : Profile) (z w : Column) (j : Epoch)
    (hread : ZeroFiftyReadout p q r z j)
    (hnext : Link r w s) (hs : ∀ i : Time, Valid i.val (s i)) :
    NextReadout r s z w j := by
  exact zero_fifty_next_link p q r s z w j hread hnext hs

example
    (B : Branches) (p q r s t : Profile) (y z w v : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hfourth : Link r w s) (hfifth : Link s v t)
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0) :
    NextReadout r s z w j := by
  exact b_one_five_links_zero_fifty B p q r s t y z w v
    hfirst hsecond hthird hfourth hfifth j hB hzero

#print Rec0Rotation.CompactDonorZeroFiftyNextLink.zero_fifty_next_link
#print axioms Rec0Rotation.CompactDonorZeroFiftyNextLink.zero_fifty_next_link
#print Rec0Rotation.CompactDonorZeroFiftyNextLink.b_one_five_links_zero_fifty
#print axioms Rec0Rotation.CompactDonorZeroFiftyNextLink.b_one_five_links_zero_fifty
end Rec0Rotation.CompactDonorZeroFiftyNextLinkFullTypeAudit
