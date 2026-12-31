import CompactDonorC1TerminalTen
import CompactDonorTenZeroFiftyObstruction
import CompactDonorTenHighFiftyObstruction

/-! The SAME finite C1 cap selects the existing ten contact. Its actual
P50 bit, bounded by the SAME second Link, has two already excluded arms.
No contact, mode, T36 carry, or final-target validity premise is added. -/
namespace Rec0Rotation.CompactDonorC1TerminalObstruction
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false

theorem b_one_one38_no_terminal_cap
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
    (htail : Joined cs v (fun i => portFamily i.val (E i))) : False := by
  obtain ⟨ha38,_,hz41⟩ :=
    Rec0Rotation.CompactDonorC1TerminalTen.b_one_one38_terminal_ten
      B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 E cs htail
  have hmode : a (at80 j ⟨38,by omega⟩)≠2 := by omega
  have hp50 : (p (at80 j 50)).hi≤1 := (hsecond (at80 j 50)).1.2.1
  by_cases hzero : (p (at80 j 50)).hi=0
  · exact Rec0Rotation.CompactDonorTenZeroFiftyObstruction.b_one_one38_ten_zero_fifty_no_terminal_cap
      B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hz41 hzero E cs htail
  · have hone : (p (at80 j 50)).hi=1 := by omega
    exact Rec0Rotation.CompactDonorTenHighFiftyObstruction.b_one_one38_ten_high_fifty_no_terminal_cap
      B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hz41 hone E cs htail

#print axioms b_one_one38_no_terminal_cap
end Rec0Rotation.CompactDonorC1TerminalObstruction
