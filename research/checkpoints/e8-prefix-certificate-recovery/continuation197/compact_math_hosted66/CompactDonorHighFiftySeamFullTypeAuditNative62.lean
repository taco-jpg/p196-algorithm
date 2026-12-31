import CompactDonorHighFiftySeam


namespace Rec0Rotation.CompactDonorHighFiftySeamAudit
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondSeam4952
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactDonorPersistentNinePair
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactDonorHighFiftySeam
set_option autoImplicit false
set_option Elab.async false

#print Rec0Rotation.CompactDonorHighFiftySeam.HighFiftyReadout

#check @Rec0Rotation.CompactDonorHighFiftySeam.b_one_four_links_high_fifty
#print Rec0Rotation.CompactDonorHighFiftySeam.b_one_four_links_high_fifty
example
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) (hfourth : Link r z s)
    (j : Epoch) (hB : B j=1) (h50 : (p (at80 j 50)).hi=1) :
    HighFiftyReadout p q r y j := by
  exact b_one_four_links_high_fifty B p q r s x y z
    hfirst hsecond hthird hfourth j hB h50
#print axioms Rec0Rotation.CompactDonorHighFiftySeam.b_one_four_links_high_fifty

#check @Rec0Rotation.CompactDonorHighFiftySeam.b_one_seven_links_high_fifty_terminal_carries
#print Rec0Rotation.CompactDonorHighFiftySeam.b_one_seven_links_high_fifty_terminal_carries
example
    (B : Branches) (p q r s t u v : Profile) (x y z a b c : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hB : B j=1) (h50 : (p (at80 j 50)).hi=1)
    (E : Time → Fin 2) (cs : List Column)
    (hcap : Joined cs v (fun i => portFamily i.val (E i))) :
    (q (at80 j 50)).hi=1 ∧
      ((p (at80 j 52)).hi=0 → (q (at80 j 52)).hi=1) := by
  exact b_one_seven_links_high_fifty_terminal_carries B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh j hB h50 E cs hcap
#print axioms Rec0Rotation.CompactDonorHighFiftySeam.b_one_seven_links_high_fifty_terminal_carries

end Rec0Rotation.CompactDonorHighFiftySeamAudit
