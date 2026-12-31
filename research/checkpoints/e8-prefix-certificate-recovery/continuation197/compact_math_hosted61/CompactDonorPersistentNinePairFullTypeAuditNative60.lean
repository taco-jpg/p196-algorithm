import CompactDonorPersistentNinePair
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactDonorPersistentNinePair
set_option autoImplicit false
set_option Elab.async false
set_option pp.proofs false

example
    (p q : Profile) (x : Column) (i : Time)
    (hphase : i.val%4=2) (hp : NinePair p i) (h : Link p x q) :
    NinePair q i ∧ x i=9 ∧ x (tick i)=9 ∧ x (tick (tick i))=18 :=
  link_preserves_nine_pair p q x i hphase hp h

example
    (cs : List Column) (p q : Profile) (i : Time)
    (hphase : i.val%4=2) (hp : NinePair p i) (h : Joined cs p q) :
    NinePair q i :=
  joined_preserves_nine_pair cs p q i hphase hp h

example
    (E : Time → Fin 2) (cs : List Column) (p : Profile) (i : Time)
    (hphase : i.val%4=2) (hp : NinePair p i) :
    ¬ Joined cs p (fun t => portFamily t.val (E t)) :=
  nine_pair_no_terminal_cap E cs p i hphase hp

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
    (hz41 : z (at80 j ⟨41,by omega⟩)=9)
    (hs42 : (s (at80 j ⟨42,by omega⟩)).hi=0)
    (hs43 : (s (at80 j ⟨43,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column) :
    ¬ Joined cs s (fun i => portFamily i.val (E i)) :=
  c1_nine_zero_bits_no_terminal_cap B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hz41 hs42 hs43 E cs

#check @Rec0Rotation.CompactDonorPersistentNinePair.link_preserves_nine_pair
#print axioms Rec0Rotation.CompactDonorPersistentNinePair.link_preserves_nine_pair
#check @Rec0Rotation.CompactDonorPersistentNinePair.joined_preserves_nine_pair
#print axioms Rec0Rotation.CompactDonorPersistentNinePair.joined_preserves_nine_pair
#check @Rec0Rotation.CompactDonorPersistentNinePair.nine_pair_no_terminal_cap
#print axioms Rec0Rotation.CompactDonorPersistentNinePair.nine_pair_no_terminal_cap
#check @Rec0Rotation.CompactDonorPersistentNinePair.c1_nine_zero_bits_no_terminal_cap
#print axioms Rec0Rotation.CompactDonorPersistentNinePair.c1_nine_zero_bits_no_terminal_cap
