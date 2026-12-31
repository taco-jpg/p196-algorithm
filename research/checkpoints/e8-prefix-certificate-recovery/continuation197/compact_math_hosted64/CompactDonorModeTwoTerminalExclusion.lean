import CompactDonorHighFiftyModeTwoObstruction
import CompactDonorLow30One38ModeTwoTerminalObstruction

/-! Both actual first-profile50 carry cases are covered on the SAME
seven-Link C1 coefficient-two chain. The bit bound is supplied by the
original second Link. Neither profile replacement nor final-target
validity is added. The two existing terminal obstructions are reused. -/
namespace Rec0Rotation.CompactDonorModeTwoTerminalExclusion
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false

theorem b_one_mode_two_no_terminal_cap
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
    (E : Time → Fin 2) (cs : List Column) :
    ¬ Joined cs v (fun i => portFamily i.val (E i)) := by
  by_cases hzero : (p (at80 j 50)).hi=0
  · exact Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalObstruction.b_one_mode_two_zero50_no_terminal_cap
      B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hzero E cs
  · have hbound : (p (at80 j 50)).hi≤1 := (hsecond (at80 j 50)).1.2.1
    have hone : (p (at80 j 50)).hi=1 := by omega
    exact Rec0Rotation.CompactDonorHighFiftyModeTwoObstruction.b_one_mode_two_high50_no_terminal_cap
      B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hone E cs

#print axioms b_one_mode_two_no_terminal_cap
end Rec0Rotation.CompactDonorModeTwoTerminalExclusion
