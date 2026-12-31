import CompactDonorEscapeFourColumns
import Lean.PrivateName

/-! Independent choices in the three original eighty-step epochs.
The zero branch is the original donor chain. The one branch is the
frozen four-column construction. Only the next coefficient crosses an
epoch boundary in the original Link predicate; its phase-zero values agree.
No identification of the old Third zero branch with donor3 is used. -/
namespace Rec0Rotation.CompactDonorEscapeEpochs
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
  (Branches phase80 epoch80 firstColumn secondColumn)
open Rec0Rotation.CompactDonorBranchPatch (at80)
open Rec0Rotation.CompactDonorEscapeFourColumns
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def epochChoice {α : Type} (B : Branches) (x0 x1 : Time → α) : Time → α :=
  fun i => if (B (epoch80 i)).val=0 then x0 i else x1 i

def selectedColumnOne (B : Branches) : Column :=
  epochChoice B (donorColumn 0) (firstColumn branches)
def selectedColumnTwo (B : Branches) : Column :=
  epochChoice B (donorColumn 1) columnTwo
def selectedColumnThree (B : Branches) : Column :=
  epochChoice B (donorColumn 2) columnThree
def selectedColumnFour (B : Branches) : Column :=
  epochChoice B (donorColumn 3) columnFour

def selectedProfileOne (B : Branches) : Profile :=
  epochChoice B (donorProfile 1) middle
def selectedProfileTwo (B : Branches) : Profile :=
  epochChoice B (donorProfile 2) profileTwo
def selectedProfileThree (B : Branches) : Profile :=
  epochChoice B (donorProfile 3) profileThree
def selectedProfileFour (B : Branches) : Profile :=
  epochChoice B (donorProfile 4) profileFour

macro "escapeEpochPhaseTick" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.phase_tick))
macro "escapeEpochSameTick" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.epoch_tick))
macro "escapeEpochAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorCarryEscape
    `Rec0Rotation.CompactDonorCarryEscape.epoch_at))

private theorem choice_self {α : Type} (B : Branches) (x : Time → α) :
    epochChoice B x x=x := by
  funext i
  simp only [epochChoice,ite_self]

private theorem choice_successor (B : Branches) (x0 x1 : Column)
    (hzero : ∀ i : Time, phase80 i=0 → x0 i=x1 i) (i : Time) :
    epochChoice B x0 x1 (tick i)=
      if (B (epoch80 i)).val=0 then x0 (tick i) else x1 (tick i) := by
  have hb : phase80 i<80 := by dsimp only [phase80]; omega
  by_cases h79 : phase80 i=79
  · have hn : phase80 (tick i)=0 := by
      have ht := escapeEpochPhaseTick i
      omega
    have he := hzero (tick i) hn
    simp only [epochChoice,he,ite_self]
  · have he : epoch80 (tick i)=epoch80 i := escapeEpochSameTick i (by omega)
    simp only [epochChoice,he]

/-- The original Link glues whenever both coefficient columns agree at
phase zero. All current source/target port fields come from the same choice. -/
theorem epoch_choice_link (B : Branches)
    (p0 p1 q0 q1 : Profile) (x0 x1 : Column)
    (h0 : Link p0 x0 q0) (h1 : Link p1 x1 q1)
    (hzero : ∀ i : Time, phase80 i=0 → x0 i=x1 i) :
    Link (epochChoice B p0 p1) (epochChoice B x0 x1)
      (epochChoice B q0 q1) := by
  intro i
  change Step i.val (epochChoice B p0 p1 i) (epochChoice B x0 x1 i)
    (epochChoice B x0 x1 (tick i)) (epochChoice B q0 q1 i)
  rw [choice_successor B x0 x1 hzero i]
  by_cases hz : (B (epoch80 i)).val=0
  · simpa only [epochChoice,hz,ite_true] using h0 i
  · simpa only [epochChoice,hz,ite_false] using h1 i

private theorem choice_valid (B : Branches) (p0 p1 : Profile)
    (h0 : ∀ i : Time, Valid i.val (p0 i))
    (h1 : ∀ i : Time, Valid i.val (p1 i)) :
    ∀ i : Time, Valid i.val (epochChoice B p0 p1 i) := by
  intro i
  by_cases hz : (B (epoch80 i)).val=0
  · simpa only [epochChoice,hz,ite_true] using h0 i
  · simpa only [epochChoice,hz,ite_false] using h1 i

/-- This readout applies to every selected full profile and coefficient
column. The three Fin2 choices have no relation to one another. -/
theorem epoch_choice_at {α : Type} (B : Branches) (x0 x1 : Time → α)
    (j : Fin 3) (r : Fin 80) :
    epochChoice B x0 x1 (at80 j r)=
      if (B j).val=0 then x0 (at80 j r) else x1 (at80 j r) := by
  simp only [epochChoice,escapeEpochAt j r]

/-- Every three-bit epoch choice gives four SAME original Links and all
four complete inward-profile validity statements, including239-to0. -/
theorem independent_epoch_four_links (B : Branches) :
    Link (donorProfile 0) (selectedColumnOne B) (selectedProfileOne B) ∧
    Link (selectedProfileOne B) (selectedColumnTwo B) (selectedProfileTwo B) ∧
    Link (selectedProfileTwo B) (selectedColumnThree B) (selectedProfileThree B) ∧
    Link (selectedProfileThree B) (selectedColumnFour B) (selectedProfileFour B) ∧
    (∀ i : Time, Valid i.val (selectedProfileOne B i)) ∧
    (∀ i : Time, Valid i.val (selectedProfileTwo B i)) ∧
    (∀ i : Time, Valid i.val (selectedProfileThree B i)) ∧
    (∀ i : Time, Valid i.val (selectedProfileFour B i)) := by
  obtain ⟨f1,f2,f3,f4,_,_,_,v4⟩ := four_original_links
  have h1 : Link (donorProfile 0) (selectedColumnOne B) (selectedProfileOne B) := by
    have hh := epoch_choice_link B (donorProfile 0) (donorProfile 0)
      (donorProfile 1) middle (donorColumn 0) (firstColumn branches)
      (donor_column_link 0 (by omega)) f1
      (by intro i hi; simp [firstColumn,hi])
    rw [choice_self B (donorProfile 0)] at hh
    simpa only [selectedColumnOne,selectedProfileOne] using hh
  have h2 : Link (selectedProfileOne B) (selectedColumnTwo B) (selectedProfileTwo B) := by
    have hh := epoch_choice_link B (donorProfile 1) middle
      (donorProfile 2) profileTwo (donorColumn 1) columnTwo
      (donor_column_link 1 (by omega)) f2
      (by intro i hi; simp [columnTwo,secondColumn,hi])
    simpa only [selectedProfileOne,selectedColumnTwo,selectedProfileTwo] using hh
  have h3 : Link (selectedProfileTwo B) (selectedColumnThree B) (selectedProfileThree B) := by
    have hh := epoch_choice_link B (donorProfile 2) profileTwo
      (donorProfile 3) profileThree (donorColumn 2) columnThree
      (donor_column_link 2 (by omega)) f3
      (by intro i hi
          simp [columnThree,Rec0Rotation.CompactDonorThirdBranchPatch.thirdColumn,hi])
    simpa only [selectedProfileTwo,selectedColumnThree,selectedProfileThree] using hh
  have h4 : Link (selectedProfileThree B) (selectedColumnFour B) (selectedProfileFour B) := by
    have hh := epoch_choice_link B (donorProfile 3) profileThree
      (donorProfile 4) profileFour (donorColumn 3) columnFour
      (donor_column_link 3 (by omega)) f4
      (by intro i hi; simp [columnFour,hi])
    simpa only [selectedProfileThree,selectedColumnFour,selectedProfileFour] using hh
  refine ⟨h1,h2,h3,h4,?_,?_,?_,?_⟩
  · intro i
    exact (h2 i).1
  · intro i
    exact (h3 i).1
  · intro i
    exact (h4 i).1
  · simpa only [selectedProfileFour] using
      choice_valid B (donorProfile 4) profileFour (donor_profile_valid 4) v4

#check @epoch_choice_link
#print axioms epoch_choice_link
#check @epoch_choice_at
#print axioms epoch_choice_at
#check @independent_epoch_four_links
#print axioms independent_epoch_four_links
end Rec0Rotation.CompactDonorEscapeEpochs
