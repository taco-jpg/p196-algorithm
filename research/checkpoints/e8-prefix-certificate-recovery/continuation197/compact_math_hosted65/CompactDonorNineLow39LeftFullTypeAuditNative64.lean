import CompactDonorNineLow39Left

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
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
    (hnine : z (at80 j ⟨41,by omega⟩)=9)
    (h8 : b (at80 j ⟨39,by omega⟩)=8)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    b (at80 j ⟨37,by omega⟩)=10+5*(t (at80 j ⟨38,by omega⟩)).hi ∧
    b (at80 j ⟨38,by omega⟩)=2+9*(t (at80 j ⟨38,by omega⟩)).hi ∧
    u (at80 j ⟨36,by omega⟩)=(⟨0,0,2+5*(t (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    u (at80 j ⟨37,by omega⟩)=(⟨1,1-(t (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) ∧
    u (at80 j ⟨38,by omega⟩)=
      (⟨(t (at80 j ⟨38,by omega⟩)).hi,(u (at80 j ⟨38,by omega⟩)).hi,
        2-(t (at80 j ⟨38,by omega⟩)).hi+(u (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    c (at80 j ⟨34,by omega⟩)=16+2*(t (at80 j ⟨38,by omega⟩)).hi ∧
    c (at80 j ⟨35,by omega⟩)=11+2*(t (at80 j ⟨38,by omega⟩)).hi ∧
    c (at80 j ⟨36,by omega⟩)=2+5*(t (at80 j ⟨38,by omega⟩)).hi ∧
    v (at80 j ⟨34,by omega⟩)=
      (⟨1,(v (at80 j ⟨34,by omega⟩)).hi,
        6+2*(t (at80 j ⟨38,by omega⟩)).hi+(v (at80 j ⟨34,by omega⟩)).hi⟩ : Port) ∧
    v (at80 j ⟨35,by omega⟩)=(⟨1,(t (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) :=
  Rec0Rotation.CompactDonorNineLow39Left.b_one_one38_nine_low39_left
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine h8 E cs htail

#check @Rec0Rotation.CompactDonorNineLow39Left.b_one_one38_nine_low39_left
#print Rec0Rotation.CompactDonorNineLow39Left.b_one_one38_nine_low39_left
#print axioms Rec0Rotation.CompactDonorNineLow39Left.b_one_one38_nine_low39_left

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
    (hnine : z (at80 j ⟨41,by omega⟩)=9)
    (h8 : b (at80 j ⟨39,by omega⟩)=8)
    (hK0 : (t (at80 j ⟨38,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    u (at80 j ⟨38,by omega⟩)=(⟨0,0,2⟩ : Port) ∧
    u (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    t (at80 j ⟨40,by omega⟩)=(⟨1,1,7⟩ : Port) ∧
    t (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    b (at80 j ⟨40,by omega⟩)=16 ∧
    a (at80 j ⟨41,by omega⟩)=15 ∧
    a (at80 j ⟨42,by omega⟩)=11 ∧
    a (at80 j ⟨43,by omega⟩)=2 ∧
    a (at80 j ⟨44,by omega⟩)=4+(t (at80 j ⟨43,by omega⟩)).hi ∧
    t (at80 j ⟨42,by omega⟩)=
      (⟨1,(t (at80 j ⟨42,by omega⟩)).hi,1+(t (at80 j ⟨42,by omega⟩)).hi⟩ : Port) ∧
    t (at80 j ⟨43,by omega⟩)=
      (⟨0,(t (at80 j ⟨43,by omega⟩)).hi,0⟩ : Port) ∧
    c (at80 j ⟨37,by omega⟩)≤12 ∧
    c (at80 j ⟨38,by omega⟩)≤6 ∧
    c (at80 j ⟨39,by omega⟩)≤8 :=
  Rec0Rotation.CompactDonorNineLow39Left.b_one_one38_nine_low39_low38
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail

#check @Rec0Rotation.CompactDonorNineLow39Left.b_one_one38_nine_low39_low38
#print Rec0Rotation.CompactDonorNineLow39Left.b_one_one38_nine_low39_low38
#print axioms Rec0Rotation.CompactDonorNineLow39Left.b_one_one38_nine_low39_low38
