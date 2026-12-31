import CompactDonorEightTerminalObstruction

open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true

#print Rec0Rotation.CompactDonorEightTerminalObstruction.b_one_low34_low36_no_terminal_cap
#print axioms Rec0Rotation.CompactDonorEightTerminalObstruction.b_one_low34_low36_no_terminal_cap

example
    (B : Branches) (p q r s t u v w : Profile) (x y z a b c d : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v) (heighth : Link v d w)
    (j : Epoch) (hB : B j=1)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs w (fun i => portFamily i.val (E i))) : False := by
  exact Rec0Rotation.CompactDonorEightTerminalObstruction.b_one_low34_low36_no_terminal_cap
    B p q r s t u v w x y z a b c d
    hfirst hsecond hthird hfourth hfifth hsixth hseventh heighth
    j hB h34 h36 E cs htail
