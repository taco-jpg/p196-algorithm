import CompactDonorHigh30Obstruction
import CompactDonorLow30Zero38Obstruction
import CompactDonorC1TerminalObstruction

/-! The SAME eight original Links select the actual C1 branch.
Accepted high30 exclusion derives h30 internally from the sixth Link.
The eighth column is prepended to the unchanged finite terminal tail. -/
namespace Rec0Rotation.CompactDonorEightTerminalObstruction
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false

theorem b_one_low34_low36_no_terminal_cap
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
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  have h30 :=
    Rec0Rotation.CompactDonorHigh30Obstruction.patched_fifth_forces_low30
      B p q r s t x y z a hfirst hsecond hthird hfourth hfifth ht j
  have h38 :=
    Rec0Rotation.CompactDonorLow30Zero38Obstruction.b_one_zero_zero_eight_links_high38
      B p q r s t u v w x y z a b c d
      hfirst hsecond hthird hfourth hfifth hsixth hseventh heighth
      j hB h30 h34 h36
  have htail7 : Joined (d::cs) v (fun i => portFamily i.val (E i)) :=
    ⟨w,heighth,htail⟩
  exact Rec0Rotation.CompactDonorC1TerminalObstruction.b_one_one38_no_terminal_cap
    B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 E (d::cs) htail7

#print axioms b_one_low34_low36_no_terminal_cap
end Rec0Rotation.CompactDonorEightTerminalObstruction
