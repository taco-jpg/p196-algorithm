import CompactDonorHighFiftyHigh52
namespace Rec0Rotation.CompactDonorHighFiftyHigh52Audit
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38ModeTwo
open Rec0Rotation.CompactDonorHighFiftyLow48
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactDonorHighFiftyHigh52
set_option autoImplicit false
set_option Elab.async false

#check @Rec0Rotation.CompactDonorHighFiftyHigh52.moving_nine_pair_no_terminal_cap
#print Rec0Rotation.CompactDonorHighFiftyHigh52.moving_nine_pair_no_terminal_cap
example
    (E : Time → Fin 2) (cs : List Column) (p : Profile) (i : Time)
    (hphase : i.val%4=0) (hp : MovingNinePair p i) :
    ¬ Joined cs p (fun t => portFamily t.val (E t)) := by
  exact moving_nine_pair_no_terminal_cap E cs p i hphase hp
#print axioms Rec0Rotation.CompactDonorHighFiftyHigh52.moving_nine_pair_no_terminal_cap

#check @Rec0Rotation.CompactDonorHighFiftyHigh52.b_one_mode_two_high50_terminal_low52
#print Rec0Rotation.CompactDonorHighFiftyHigh52.b_one_mode_two_high50_terminal_low52
example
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
    (hmode : a (at80 j ⟨38,by omega⟩)=2)
    (h50 : (p (at80 j 50)).hi=1)
    (E : Time → Fin 2) (cs : List Column)
    (hcap : Joined cs v (fun i => portFamily i.val (E i))) :
    (p (at80 j 52)).hi=0 := by
  exact b_one_mode_two_high50_terminal_low52 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode h50 E cs hcap
#print axioms Rec0Rotation.CompactDonorHighFiftyHigh52.b_one_mode_two_high50_terminal_low52

end Rec0Rotation.CompactDonorHighFiftyHigh52Audit
