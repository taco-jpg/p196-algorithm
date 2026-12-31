import CompactDonorFirstColumn
import CompactDonorABranchObstruction

/-! The complete first-column classification removes the recipe premise
from the original A-branch obstruction. All three Links are the supplied
actual Links; their profiles and later columns remain unchanged. -/
namespace Rec0Rotation.CompactDonorFirstColumnThreeLinks
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstColumn
open Rec0Rotation.CompactDonorABranchObstruction
set_option autoImplicit false
set_option Elab.async false

theorem donor_three_links_first_column
    (x y z : Column) (p q r : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p := by
  obtain ⟨A,B,hx,hp⟩:=donor_two_links_first_column x y p q h0 h1
  have hf : Link donor (patchedColumn A B (donorColumn 0)) p := by
    simpa only [hx] using h0
  have ha:=patched_third_requires_a_one A B p q r y z hf h1 h2
  have hae : A=(fun _ => 1) := funext ha
  refine ⟨B,?_,?_⟩
  · simpa only [hae] using hx
  · simpa only [hae] using hp

#print axioms donor_three_links_first_column
end Rec0Rotation.CompactDonorFirstColumnThreeLinks
