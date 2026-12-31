import CompactDonorNineRightWindow
import CompactDonorLateExitObstruction

/-! The SAME nine-contact terminal tail supplies the actual coefficient13.
The direct donor exit obstruction excludes that unchanged four-Link prefix. -/
namespace Rec0Rotation.CompactDonorNineTerminalObstruction
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorNineRightWindow
open Rec0Rotation.CompactDonorLateExitObstruction
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem b_one_one38_nine_no_terminal_cap
    (B : Branches) (p q r s t u v : Profile) (x y z a b c : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hB : B j=1)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0)
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=1)
    (hmode : a (at80 j ⟨38,by omega⟩)≠2)
    (hnine : z (at80 j ⟨41,by omega⟩)=9)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h13,_⟩ :=
    b_one_one38_nine_terminal_right_window B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  exact donor_four_links_thirteen_impossible B p q r s x y z
    hfirst hsecond hthird hfourth j h13

#print axioms b_one_one38_nine_no_terminal_cap
end Rec0Rotation.CompactDonorNineTerminalObstruction
