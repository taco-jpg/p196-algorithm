import CompactDonorFirstColumnThreeLinks
import CompactDonorSecondBranchPatch
import Lean.PrivateName

/-! Exact column-interface join. The A=1 writes at25/26/27 equal the
accepted donor stock values, so the original B-only firstColumn is the
same function. No target profile or later coefficient is replaced. -/
namespace Rec0Rotation.CompactDonorFirstColumnInterface
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstColumnThreeLinks
set_option autoImplicit false
set_option Elab.async false

macro "firstJoinHeads" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.heads_all))
macro "firstJoinZeroAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorColumn
    `Rec0Rotation.CompactDonorColumn.zero_column_at))
macro "firstJoinAtPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.at_phase))

private theorem stock_a_at (j : Epoch) :
    donorColumn 0 (at80 j 25)=8 ∧
      donorColumn 0 (at80 j 26)=17 ∧ donorColumn 0 (at80 j 27)=14 := by
  have h25:=(firstJoinHeads (6 : Fin 20)).1
  have h26:=(firstJoinHeads (6 : Fin 20)).2.1
  have h27:=(firstJoinHeads (6 : Fin 20)).2.2.1
  change digitAt (run periodicDonor (25%8)) (place (25/8+1) (25%8))=8 at h25
  change digitAt (run periodicDonor (26%8)) (place (26/8+1) (26%8))=17 at h26
  change digitAt (run periodicDonor (27%8)) (place (27/8+1) (27%8))=14 at h27
  exact ⟨(firstJoinZeroAt j 25).trans h25,
    (firstJoinZeroAt j 26).trans h26,(firstJoinZeroAt j 27).trans h27⟩

theorem patch_one_eq_firstColumn (B : Branches) :
    patchedColumn (fun _ => 1) B (donorColumn 0)=
      Rec0Rotation.CompactDonorSecondBranchPatch.firstColumn B := by
  funext i
  change patchedColumn (fun _ => 1) B (donorColumn 0) i=
    (if phase i=45 then 4+5*(B (epoch i)).val else donorColumn 0 i)
  by_cases h25 : phase i=25
  · have hx : donorColumn 0 i=8 := by
      simpa only [← firstJoinAtPhase i 25 h25] using (stock_a_at (epoch i)).1
    simp [patchedColumn,h25,hx]
  by_cases h26 : phase i=26
  · have hx : donorColumn 0 i=17 := by
      simpa only [← firstJoinAtPhase i 26 h26] using (stock_a_at (epoch i)).2.1
    simp [patchedColumn,h25,h26,hx]
  by_cases h27 : phase i=27
  · have hx : donorColumn 0 i=14 := by
      simpa only [← firstJoinAtPhase i 27 h27] using (stock_a_at (epoch i)).2.2
    simp [patchedColumn,h25,h26,h27,hx]
  simp only [patchedColumn,h25,h26,h27,↓reduceIte]

theorem donor_three_links_firstColumn
    (x y z : Column) (p q r : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) :
    ∃ B : Branches,
      x=Rec0Rotation.CompactDonorSecondBranchPatch.firstColumn B ∧
      patchedProfile (fun _ => 1) B p=p := by
  obtain ⟨B,hx,hp⟩:=donor_three_links_first_column x y z p q r h0 h1 h2
  exact ⟨B,hx.trans (patch_one_eq_firstColumn B),hp⟩

#print axioms patch_one_eq_firstColumn
#print axioms donor_three_links_firstColumn
end Rec0Rotation.CompactDonorFirstColumnInterface
