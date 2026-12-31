import CompactDonorModeTwoTerminalExclusion
import CompactDonorLow30One38OtherModes
import CompactDonorNineTerminalObstruction

/-! The SAME finite C1 cap selects the existing ten-contact arm. -/
namespace Rec0Rotation.CompactDonorC1TerminalTen
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false

theorem b_one_one38_terminal_ten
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
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    a (at80 j ⟨38,by omega⟩)=6 ∧
    (t (at80 j ⟨39,by omega⟩)).hi=1 ∧
    z (at80 j ⟨41,by omega⟩)=10 := by
  have hmode : a (at80 j ⟨38,by omega⟩)≠2 := by
    intro htwo
    exact Rec0Rotation.CompactDonorModeTwoTerminalExclusion.b_one_mode_two_no_terminal_cap
      B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 htwo E cs htail
  have hmodes :=
    (Rec0Rotation.CompactDonorLow30One38OtherModes.b_one_one38_other_modes_right
      B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode).2.2
  cases hmodes with
  | inl hnine =>
    exact False.elim
      (Rec0Rotation.CompactDonorNineTerminalObstruction.b_one_one38_nine_no_terminal_cap
        B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine.1 E cs htail)
  | inr hten =>
    exact ⟨hten.1,hten.2.1,hten.2.2.1⟩

#print axioms b_one_one38_terminal_ten
end Rec0Rotation.CompactDonorC1TerminalTen
