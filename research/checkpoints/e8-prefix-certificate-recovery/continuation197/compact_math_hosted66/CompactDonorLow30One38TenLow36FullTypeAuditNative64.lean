import CompactDonorLow30One38TenLow36
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false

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
    (hmode : a (at80 j ⟨38,by omega⟩)≠2)
    (hz41 : z (at80 j ⟨41,by omega⟩)=10)
    (ht36 : (t (at80 j ⟨36,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (hcap : Joined cs v (fun i => portFamily i.val (E i))) :
    t (at80 j ⟨36,by omega⟩)=(⟨0,0,8⟩ : Port) ∧
    b (at80 j ⟨32,by omega⟩)=9*(t (at80 j ⟨32,by omega⟩)).hi ∧
    b (at80 j ⟨33,by omega⟩)=6 ∧
    b (at80 j ⟨34,by omega⟩)=13 ∧
    b (at80 j ⟨35,by omega⟩)=3 ∧
    b (at80 j ⟨36,by omega⟩)=8 ∧
    (u (at80 j ⟨32,by omega⟩)).lo=(t (at80 j ⟨32,by omega⟩)).hi ∧
    (u (at80 j ⟨32,by omega⟩)).delay+(u (at80 j ⟨32,by omega⟩)).hi=
      6+(t (at80 j ⟨32,by omega⟩)).hi ∧
    u (at80 j ⟨33,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    u (at80 j ⟨34,by omega⟩)=(⟨1,1,4⟩ : Port) ∧
    u (at80 j ⟨35,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
    (u (at80 j ⟨36,by omega⟩)).lo=0 ∧
    (u (at80 j ⟨36,by omega⟩)).delay+(u (at80 j ⟨36,by omega⟩)).hi+8=
      b (at80 j ⟨37,by omega⟩) ∧
    5≤c (at80 j ⟨33,by omega⟩) ∧ 10≤c (at80 j ⟨34,by omega⟩) := by
  exact Rec0Rotation.CompactDonorLow30One38TenLow36.ten_low36_terminal_middle
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hz41 ht36 E cs hcap

#check @Rec0Rotation.CompactDonorLow30One38TenLow36.ten_low36_terminal_middle
#print Rec0Rotation.CompactDonorLow30One38TenLow36.ten_low36_terminal_middle
#print axioms Rec0Rotation.CompactDonorLow30One38TenLow36.ten_low36_terminal_middle
