import CompactDonorNineRightWindow
import CompactDonorNineLow38TailCoupling

/-! Actual tail coupling for the same nine-contact terminal cap.
The two middle carry values are obtained from the complete right window. -/
namespace Rec0Rotation.CompactDonorNineTailCoupling
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorNineRightWindow
open Rec0Rotation.CompactDonorNineLow38TailCoupling
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem b_one_one38_nine_terminal_tail_coupling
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
    r (at80 j 53)=(⟨1,(r (at80 j 53)).hi,0⟩ : Port) ∧
    y (at80 j 54)=7+(r (at80 j 53)).hi ∧
    (r (at80 j 54)).lo=0 ∧
    (r (at80 j 54)).delay=7+(r (at80 j 53)).hi+(r (at80 j 54)).hi ∧
    y (at80 j 55)=8+(r (at80 j 53)).hi ∧
    (r (at80 j 53)).hi+(r (at80 j 55)).hi=1 ∧
    y (at80 j 56)=17+(r (at80 j 53)).hi ∧
    q (at80 j 56)=(⟨1,1,8+(r (at80 j 53)).hi⟩ : Port) ∧
    (r (at80 j 56)).lo=1 ∧
    y (at80 j 57)=7+(r (at80 j 53)).hi+(r (at80 j 56)).hi+
      (r (at80 j 56)).delay ∧
    ((r (at80 j 53)).hi=0 → 11≤z (at80 j 55)) ∧
    ((r (at80 j 53)).hi=1 →
      (z (at80 j 53)=9 ∧ z (at80 j 54)=0 ∧ z (at80 j 55)=8 ∧
        r (at80 j 54)=(⟨0,0,8⟩ : Port)) ∨
      (z (at80 j 53)=10 ∧ z (at80 j 54)=1 ∧ z (at80 j 55)=9 ∧
        r (at80 j 54)=(⟨0,0,8⟩ : Port)) ∨
      (z (at80 j 53)=14 ∧ z (at80 j 54)=10 ∧ z (at80 j 55)=9 ∧
        r (at80 j 54)=(⟨0,1,9⟩ : Port))) ∧
    ((r (at80 j 53)=(⟨1,0,0⟩ : Port) ∧
        r (at80 j 55)=(⟨0,1,0⟩ : Port) ∧
        y (at80 j 56)=17 ∧ q (at80 j 56)=(⟨1,1,8⟩ : Port)) ∨
     (r (at80 j 53)=(⟨1,1,0⟩ : Port) ∧
        r (at80 j 55)=(⟨0,0,0⟩ : Port) ∧
        y (at80 j 56)=18 ∧ q (at80 j 56)=(⟨1,1,9⟩ : Port))) := by
  have window := b_one_one38_nine_terminal_right_window
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine E cs htail
  exact b_one_one38_nine_low38_tail_coupling
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine window.1 window.2.1 E cs htail

#check @b_one_one38_nine_terminal_tail_coupling
#print axioms b_one_one38_nine_terminal_tail_coupling
end Rec0Rotation.CompactDonorNineTailCoupling
