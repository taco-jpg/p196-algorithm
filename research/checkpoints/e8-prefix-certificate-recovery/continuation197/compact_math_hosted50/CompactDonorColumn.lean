import CompactDonorBranchPatch
import Column
import Lean.PrivateName

/-! A direct adjacent-column construction in the original periodic donor.
The normalization relation is the accepted column_step theorem. The only
temporal seam uses the accepted periodic outer match, not a new table.
This constructs donor-side Links; it does not identify a finite inner cap. -/
namespace Rec0Rotation.CompactDonorColumn
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def donorProfile (u : Nat) : Profile := fun i => donorPort u i.val

def donorColumn (u : Nat) : Column := fun i =>
  digitAt (run periodicDonor (i.val%8))
    (place (i.val/8+1) (i.val%8)+u)

macro "donorColumnHeads" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.heads_all))
macro "donorColumnHeadPeriodic" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.donor_head_periodic))

private theorem donor_bounded : Bounded periodicDonor := by
  change Bounded (frame 4 [])
  apply frame_bounded
  intro v hv
  cases hv

private theorem donor_symmetric : periodicDonor.reverse=periodicDonor := by
  simp only [periodicDonor,frame,List.reverse_append,reverse_rp,
    List.reverse_reverse,List.reverse_nil,List.append_assoc,List.append_nil,
    List.nil_append]

private theorem digitAt_take_eq (X Y : List Nat) (p : Nat)
    (h : X.take (p+1)=Y.take (p+1)) : digitAt X p=digitAt Y p := by
  have hp : p<p+1 := by omega
  have he := congrArg (fun Z : List Nat => Z[p]?) h
  simp only [List.getElem?_take,hp,↓reduceIte] at he
  exact congrArg (fun z : Option Nat => z.getD 0) he

private theorem donor_seam_block (u k : Nat) (hu : u≤18) (hk : k<10) :
    digitAt (run periodicDonor 8) (place (k+1) 8+u) =
      digitAt (run periodicDonor 0) (place (k+2) 0+u) := by
  have hout := periodic_outer_all (k:=k) (u:=u+1) hk (by omega)
  have ht :
      (run periodicDonor 8).take (place (k+1) 8+u+1) =
        (frame (1+gain (k+1)) periodicDonor).take (place (k+1) 8+u+1) := by
    simpa only [Nat.add_assoc] using hout.1
  have he := digitAt_take_eq (run periodicDonor 8)
    (frame (1+gain (k+1)) periodicDonor) (place (k+1) 8+u) ht
  have hp : offset (k+2)+u<periodicDonor.length := by
    rw [periodicDonor,frame_length]
    unfold offset
    simp only [List.length_nil]
    omega
  have hz : place (k+2) 0+u=20*1+(offset (k+2)+u) := by
    unfold place
    omega
  rw [he,place_end,Nat.add_assoc,digitAt_frame _ hp,run,hz,digitAt_frame 1 hp]

private theorem donor_seam (u j : Nat) (hu : u≤18) :
    digitAt (run periodicDonor 8) (place (j+1) 8+u) =
      digitAt (run periodicDonor 0) (place (j+2) 0+u) := by
  have h1 : place (j+1) 8=place (j%10+1) 8 := by
    unfold place offset
    omega
  have h2 : place (j+2) 0=place (j%10+2) 0 := by
    unfold place offset
    omega
  rw [h1,h2]
  exact donor_seam_block u (j%10) hu (by omega)

private theorem next_donor_column (u : Nat) (hu : u≤18) (t : Time) :
    donorColumn u (tick t) =
      digitAt (run periodicDonor (t.val%8+1))
        (place (t.val/8+1) (t.val%8+1)+u) := by
  simp only [donorColumn,tick]
  by_cases he : t.val=239
  · rw [he]
    change digitAt (run periodicDonor 0) (place 1 0+u) =
      digitAt (run periodicDonor 8) (place 30 8+u)
    have hp : place 31 0=place 1 0 := by unfold place offset; omega
    simpa only [hp] using (donor_seam u 29 hu).symm
  rw [Nat.mod_eq_of_lt (show t.val+1<240 by omega)]
  by_cases hi : t.val%8=7
  · rw [show (t.val+1)/8=t.val/8+1 by omega,
      show (t.val+1)%8=0 by omega,hi,show (7:Nat)+1=8 by omega]
    exact (donor_seam u (t.val/8) hu).symm
  · rw [show (t.val+1)/8=t.val/8 by omega,
      show (t.val+1)%8=t.val%8+1 by omega]

/-- Every original donor record is valid. This reuses normalization bounds
and imposes no relation between different cuts. -/
theorem donor_profile_valid (u : Nat) :
    ∀ i : Time, Valid i.val (donorProfile u i) := by
  intro i
  change Valid i.val
    (record (i.val%8) (place (i.val/8+1) (i.val%8)+u)
      (run periodicDonor (i.val%8)))
  exact record_valid i.val (i.val%8) _ rfl
    (run_aligned donor_bounded (i.val%8) (by omega)).2.1

/-- A genuine original spatial column between adjacent donor cuts.
The bound u≤18 is the precise supplied exterior-match range needed for
the coefficient at cut u; no assertion about cut19→20 is added. -/
theorem donor_column_link (u : Nat) (hu : u≤18) :
    Link (donorProfile u) (donorColumn u) (donorProfile (u+1)) := by
  intro t
  rw [next_donor_column u hu t,place_step,
    show place (t.val/8+1) (t.val%8)+moveAt (t.val%8)+u =
      place (t.val/8+1) (t.val%8)+u+moveAt (t.val%8) by omega]
  have hb := (run_aligned donor_bounded (t.val%8) (by omega)).2.1
  have hs := run_reverse donor_symmetric (t.val%8)
  have hp :
      place (t.val/8+1) (t.val%8)+u+1<
        (run periodicDonor (t.val%8)).length := by
    rw [run_length,periodicDonor,frame_length]
    unfold place offset
    simp only [List.length_nil]
    omega
  exact column_step t.val (t.val%8)
    (place (t.val/8+1) (t.val%8)+u) rfl hb hs
    (by unfold place; omega) hp

/-- Original inverse decoding reproduces this SAME column. -/
theorem donor_column_decodes (u : Nat) (hu : u≤18) :
    adjacentB (donorProfile u) (donorProfile (u+1))=true ∧
      rebuild (donorProfile u) (donorProfile (u+1))=donorColumn u :=
  (labelled_iff _ _ _).mp (donor_column_link u hu)

private theorem zero_column_at (j : Epoch) (r : Fin 80) :
    donorColumn 0 (at80 j r) =
      digitAt (run periodicDonor (r.val%8)) (place (r.val/8+1) (r.val%8)) := by
  simpa only [donorColumn,at80,Nat.add_zero] using
    donorColumnHeadPeriodic j.val r.val

private theorem zero_column_anchors : Anchors (donorColumn 0) := by
  intro j
  rw [zero_column_at,zero_column_at,zero_column_at,zero_column_at]
  refine ⟨?_,?_,?_,?_⟩
  · exact (donorColumnHeads ⟨5,by omega⟩).2.2.2
  · exact (donorColumnHeads ⟨6,by omega⟩).2.2.2
  · exact (donorColumnHeads ⟨10,by omega⟩).2.2.2
  · exact (donorColumnHeads ⟨11,by omega⟩).2.1

/-- Explicit donor-side excursions with independent branch choices in all
three eighty-step epochs. The starting Link is supplied by donor_column_link;
there is no existential or hypothetical first Link in this construction.
The resulting inward profile is not identified with a finite terminal cap. -/
theorem zero_cut_branch_family (A B : Branches) :
    Link donor (patchedColumn A B (donorColumn 0))
      (patchedProfile A B (donorProfile 1)) ∧
      ∀ i : Time, Valid i.val (patchedProfile A B (donorProfile 1) i) := by
  exact donor_branch_patch A B (donorColumn 0) (donorProfile 1)
    (donor_column_link 0 (by omega)) (donor_profile_valid 1) zero_column_anchors

#print axioms donor_profile_valid
#print axioms donor_column_link
#print axioms donor_column_decodes
#print axioms zero_cut_branch_family
end Rec0Rotation.CompactDonorColumn
