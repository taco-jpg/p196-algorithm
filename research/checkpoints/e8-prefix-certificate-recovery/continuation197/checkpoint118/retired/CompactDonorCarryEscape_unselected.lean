import CompactDonorSecondBranchPatch
import CompactSpatialOutgoingTransfer
import CompactCutRotation
import Lean.PrivateName

/-! An explicit counterexample to exhaustiveness of the selected second
column recipe, retaining the SAME selected first column. Both actual Links
and both inward profiles are constructed over all of Time240.
The independent wrap modification has second coefficient12 at time0.
The phase42 carry modification removes the selected four-port pattern.
No finite terminal cap or continuation beyond these Links is asserted. -/
namespace Rec0Rotation.CompactDonorCarryEscape
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorBranchPatch (at80)
open Rec0Rotation.CompactSpatialIncomingTransfer (residueValue)
open Rec0Rotation.CompactSpatialOutgoingTransfer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def escapedMiddle (B : Branches) : Profile := fun i =>
  if phase80 i=0 then ⟨1,1,3⟩
  else if phase80 i=42 then ⟨0,0,4⟩
  else middleProfile B i

def escapedColumn (B : Branches) : Column := fun i =>
  if phase80 i=0 then 12
  else if phase80 i=41 then 3+(B (epoch80 i)).val
  else if phase80 i=42 then 6+2*(B (epoch80 i)).val
  else if phase80 i=77 then 4
  else if phase80 i=78 then 9
  else if phase80 i=79 then 16
  else secondColumn B i

def escapedInner (B : Branches) : Profile := fun i =>
  if phase80 i=0 then ⟨1,0,2⟩
  else if phase80 i=40 then ⟨0,0,3+(B (epoch80 i)).val⟩
  else if phase80 i=41 then ⟨0,0,0⟩
  else if phase80 i=42 then ⟨0,1,7+2*(B (epoch80 i)).val⟩
  else if phase80 i=76 then ⟨0,0,2⟩
  else if phase80 i=77 then ⟨0,1,0⟩
  else if phase80 i=78 then ⟨0,0,9⟩
  else if phase80 i=79 then ⟨1,0,0⟩
  else innerProfile B i

macro "escapePhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))

macro "escapeAtPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.at_phase))

macro "escapeProfileAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.profile_at))

macro "escapeColumnAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.column_at))

macro "escapeMiddleWindow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.middle_window))

macro "escapeSecondWindow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.second_window))

macro "escapeZeroPort" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.zeroPort))

macro "escapeZeroPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.zero_ports))

macro "escapeZeroColumn" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.zero_column_window))

macro "escapeZeroProfile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.zero_port_window))

macro "escapePhaseTick" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.phase_tick))

macro "escapeEpochTick" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.epoch_tick))

macro "escapeRotateOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCutRotation
    `Rec0Rotation.CompactCutRotation.donorPort_rotation_cut01))

macro "escapeRotateTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCutRotation
    `Rec0Rotation.CompactCutRotation.donorPort_rotation_cut02))

macro "escapeHeads" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.heads_all))

macro "escapePorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.ports_all))

macro "escapePortZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.first_port_zero))

private theorem profile_at_phase (u : Nat) (i : Time) (r : Nat)
    (hr : r<80) (h : phase80 i=r) :
    donorProfile u i=donorPort u r := by
  rw [escapeAtPhase i ⟨r,hr⟩ h,escapeProfileAt]

private theorem one_port_window (r : Fin 10) :
    donorPort 1 ((76+r.val)%80)=escapeZeroPort r.val := by
  have h := escapeRotateOne ⟨(76+r.val)%80,by omega⟩
  change donorPort 1 ((76+r.val)%80)=
    donorPort 0 (((76+r.val)%80+44)%80) at h
  have hm : ((76+r.val)%80+44)%80=40+r.val := by omega
  rw [hm] at h
  exact h.trans (escapeZeroPorts r)

private theorem one_profile_window (i : Time) (r : Fin 10)
    (h : phase80 i=(76+r.val)%80) :
    donorProfile 1 i=escapeZeroPort r.val := by
  rw [profile_at_phase 1 i _ (by omega) h]
  exact one_port_window r

private theorem donor_deleting (u : Nat) (hu : u≤18) (i : Time)
    (hi : i.val%4=0) :
    donorColumn u i =
      residueValue (donorProfile u i).hi
        (donorProfile u i).lo (donorProfile u i).delay := by
  obtain ⟨O,M,_,hx,_,_,_⟩ :=
    (outgoing_transfer_iff (donorProfile u) (donor_profile_valid u)
      (donorProfile (u+1)) (donorColumn u)).mp
      ⟨donor_profile_valid (u+1),donor_column_link u hu⟩
  rw [hx]
  exact outgoing_deleting_column (donorProfile u) O i hi

private theorem zero_column_zero (i : Time) (h : phase80 i=0) :
    donorColumn 0 i=17 := by
  have hp : donorProfile 0 i=(⟨1,1,8⟩ : Port) := by
    rw [profile_at_phase 0 i 0 (by omega) h]
    exact escapePortZero
  have h4 : i.val%4=0 := by dsimp only [phase80] at h; omega
  have hs := donor_deleting 0 (by omega) i h4
  simpa [hp,residueValue] using hs

private theorem zero_column_one (i : Time) (h : phase80 i=1) :
    donorColumn 0 i=11 := by
  rw [escapeAtPhase i ⟨1,by omega⟩ h,escapeColumnAt]
  have hs := (escapeHeads ⟨0,by omega⟩).1
  change digitAt (run periodicDonor (1%8)) (place (1/8+1) (1%8))=11 at hs
  simpa only [donorColumn,at80,show (0 : Fin 3).val=0 from rfl,
    Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hs

private theorem one_column_zero (i : Time) (h : phase80 i=0) :
    donorColumn 1 i=3 := by
  have hp := one_profile_window i ⟨4,by omega⟩ (by simpa using h)
  change donorProfile 1 i=(⟨1,0,4⟩ : Port) at hp
  have h4 : i.val%4=0 := by dsimp only [phase80] at h; omega
  have hs := donor_deleting 1 (by omega) i h4
  simpa [hp,residueValue] using hs

private theorem one_column_four (i : Time) (h : phase80 i=4) :
    donorColumn 1 i=7 := by
  have hp := one_profile_window i ⟨8,by omega⟩ (by simpa using h)
  change donorProfile 1 i=(⟨0,0,7⟩ : Port) at hp
  have h4 : i.val%4=0 := by dsimp only [phase80] at h; omega
  have hs := donor_deleting 1 (by omega) i h4
  simpa [hp,residueValue] using hs

private theorem one_column_seventy_six (i : Time) (h : phase80 i=76) :
    donorColumn 1 i=2 := by
  have hp := one_profile_window i ⟨0,by omega⟩ (by simpa using h)
  change donorProfile 1 i=(⟨0,0,2⟩ : Port) at hp
  have h4 : i.val%4=0 := by dsimp only [phase80] at h; omega
  have hs := donor_deleting 1 (by omega) i h4
  simpa [hp,residueValue] using hs

private theorem donor_step_at (u : Nat) (hu : u≤18)
    (j : Fin 3) (r : Nat) (hr : r<79) :
    Step (r%4) (donorProfile u (at80 j ⟨r,by omega⟩))
      (donorColumn u (at80 j ⟨r,by omega⟩))
      (donorColumn u (at80 j ⟨r+1,by omega⟩))
      (donorProfile (u+1) (at80 j ⟨r,by omega⟩)) := by
  let t : Time := at80 j ⟨r,by omega⟩
  have ht : tick t=at80 j ⟨r+1,by omega⟩ := by
    apply Fin.ext
    change (80*j.val+r+1)%240=80*j.val+(r+1)
    omega
  have hp : t.val%4=r%4 := by
    change (80*j.val+r)%4=r%4
    omega
  have hs := (escapePhase t.val _ _ _ _).mp (donor_column_link u hu t)
  simpa only [ht,hp] using hs

private theorem one_column_at_one (j : Fin 3) :
    donorColumn 1 (at80 j ⟨1,by omega⟩)=4 := by
  have p1 : donorProfile 1 (at80 j ⟨1,by omega⟩)=(⟨1,0,0⟩ : Port) := by
    rw [escapeProfileAt]
    exact one_port_window ⟨5,by omega⟩
  have p2 : donorProfile 1 (at80 j ⟨2,by omega⟩)=(⟨0,1,4⟩ : Port) := by
    rw [escapeProfileAt]
    exact one_port_window ⟨6,by omega⟩
  have p3 : donorProfile 1 (at80 j ⟨3,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    rw [escapeProfileAt]
    exact one_port_window ⟨7,by omega⟩
  have q1 : (donorProfile 2 (at80 j ⟨1,by omega⟩)).lo=0 := by
    rw [escapeProfileAt]
    have hr := escapeRotateTwo ⟨1,by omega⟩
    change donorPort 2 1=donorPort 0 9 at hr
    have hp := (escapePorts ⟨2,by omega⟩).1
    change donorPort 0 9=(⟨0,0,0⟩ : Port) at hp
    exact congrArg Port.lo (hr.trans hp)
  have x4 : donorColumn 1 (at80 j ⟨4,by omega⟩)=7 :=
    one_column_four _ (by dsimp only [phase80,at80]; omega)
  have h1 := donor_step_at 1 (by omega) j 1 (by omega)
  have h2 := donor_step_at 1 (by omega) j 2 (by omega)
  have h3 := donor_step_at 1 (by omega) j 3 (by omega)
  have hh1 := (donor_profile_valid 2 (at80 j ⟨1,by omega⟩)).2.1
  have hh3 := (donor_profile_valid 2 (at80 j ⟨3,by omega⟩)).2.1
  rw [p1] at h1
  rw [p2] at h2
  rw [p3,x4] at h3
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h1 h2 h3
  omega

private theorem one_column_one (i : Time) (h : phase80 i=1) :
    donorColumn 1 i=4 := by
  rw [escapeAtPhase i ⟨1,by omega⟩ h]
  exact one_column_at_one (epoch80 i)

private theorem local_escape_steps (b : Fin 2) :
    Step 0 ⟨0,0,0⟩ 0 (3+b.val) ⟨0,0,3+b.val⟩ ∧
    Step 1 ⟨0,0,0⟩ (3+b.val) (6+2*b.val) ⟨0,0,0⟩ ∧
    Step 2 ⟨0,0,4⟩ (6+2*b.val) (10+2*b.val) ⟨0,1,7+2*b.val⟩ := by
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 := by omega
  rcases hc with rfl|rfl
  all_goals simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]

private theorem first_link (B : Branches) :
    Link (donorProfile 0) (firstColumn B) (escapedMiddle B) := by
  intro i
  have ht := escapePhaseTick i
  have hbound : phase80 i<80 := by dsimp only [phase80]; omega
  by_cases h0 : phase80 i=0
  · have hn : phase80 (tick i)=1 := by omega
    have hx := zero_column_zero i h0
    have hy := zero_column_one (tick i) hn
    have hp : donorProfile 0 i=(⟨1,1,8⟩ : Port) := by
      rw [profile_at_phase 0 i 0 (by omega) h0]
      exact escapePortZero
    have h4 : i.val%4=0 := by dsimp only [phase80] at h0; omega
    apply (escapePhase i.val _ _ _ _).mpr
    simp [h4,firstColumn,escapedMiddle,h0,hn,hx,hy,hp,
      Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
  by_cases h42 : phase80 i=42
  · have hn : phase80 (tick i)=43 := by omega
    have hx := escapeZeroColumn i ⟨2,by omega⟩ (by simpa using h42)
    have hy := escapeZeroColumn (tick i) ⟨3,by omega⟩ (by simpa using hn)
    have hp := escapeZeroProfile i ⟨2,by omega⟩ (by simpa using h42)
    change donorColumn 0 i=4 at hx
    change donorColumn 0 (tick i)=11 at hy
    change donorProfile 0 i=(⟨0,0,7⟩ : Port) at hp
    have h4 : i.val%4=2 := by dsimp only [phase80] at h42; omega
    apply (escapePhase i.val _ _ _ _).mpr
    simp [h4,firstColumn,escapedMiddle,h42,hn,hx,hy,hp,
      Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
  · simpa only [escapedMiddle,h0,h42,ite_false] using
      (donor_two_column_branch B).1 i

private theorem second_link (B : Branches) :
    Link (escapedMiddle B) (escapedColumn B) (escapedInner B) := by
  intro i
  have ht := escapePhaseTick i
  have hbound : phase80 i<80 := by dsimp only [phase80]; omega
  by_cases h0 : phase80 i=0
  · have hn : phase80 (tick i)=1 := by omega
    have hy := one_column_one (tick i) hn
    have h4 : i.val%4=0 := by dsimp only [phase80] at h0; omega
    apply (escapePhase i.val _ _ _ _).mpr
    simp [h4,escapedMiddle,escapedColumn,escapedInner,secondColumn,h0,hn,hy,
      Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
  by_cases h40 : phase80 i=40
  · have hn : phase80 (tick i)=41 := by omega
    have he := escapeEpochTick i (by omega)
    have hx := escapeSecondWindow B i ⟨0,by omega⟩ (by simpa using h40)
    have hp := escapeMiddleWindow B i ⟨0,by omega⟩ (by simpa using h40)
    change secondColumn B i=0 at hx
    change middleProfile B i=(⟨0,0,0⟩ : Port) at hp
    have h4 : i.val%4=0 := by dsimp only [phase80] at h40; omega
    apply (escapePhase i.val _ _ _ _).mpr
    simpa [h4,escapedMiddle,escapedColumn,escapedInner,h40,hn,he,hx,hp] using
      (local_escape_steps (B (epoch80 i))).1
  by_cases h41 : phase80 i=41
  · have hn : phase80 (tick i)=42 := by omega
    have he := escapeEpochTick i (by omega)
    have hp := escapeMiddleWindow B i ⟨1,by omega⟩ (by simpa using h41)
    change middleProfile B i=(⟨0,0,0⟩ : Port) at hp
    have h4 : i.val%4=1 := by dsimp only [phase80] at h41; omega
    apply (escapePhase i.val _ _ _ _).mpr
    simpa [h4,escapedMiddle,escapedColumn,escapedInner,h41,hn,he,hp] using
      (local_escape_steps (B (epoch80 i))).2.1
  by_cases h42 : phase80 i=42
  · have hn : phase80 (tick i)=43 := by omega
    have he := escapeEpochTick i (by omega)
    have hy := escapeSecondWindow B (tick i) ⟨3,by omega⟩ (by simpa using hn)
    change secondColumn B (tick i)=10+2*(B (epoch80 (tick i))).val at hy
    rw [he] at hy
    have h4 : i.val%4=2 := by dsimp only [phase80] at h42; omega
    apply (escapePhase i.val _ _ _ _).mpr
    simpa [h4,escapedMiddle,escapedColumn,escapedInner,h42,hn,hy] using
      (local_escape_steps (B (epoch80 i))).2.2
  by_cases h76 : phase80 i=76
  · have hn : phase80 (tick i)=77 := by omega
    have hp := one_profile_window i ⟨0,by omega⟩ (by simpa using h76)
    change donorProfile 1 i=(⟨0,0,2⟩ : Port) at hp
    have hx := one_column_seventy_six i h76
    have h4 : i.val%4=0 := by dsimp only [phase80] at h76; omega
    apply (escapePhase i.val _ _ _ _).mpr
    simp [h4,escapedMiddle,escapedColumn,escapedInner,middleProfile,secondColumn,
      h76,hn,hp,hx,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
  by_cases h77 : phase80 i=77
  · have hn : phase80 (tick i)=78 := by omega
    have hp := one_profile_window i ⟨1,by omega⟩ (by simpa using h77)
    change donorProfile 1 i=(⟨0,0,0⟩ : Port) at hp
    have h4 : i.val%4=1 := by dsimp only [phase80] at h77; omega
    apply (escapePhase i.val _ _ _ _).mpr
    simp [h4,escapedMiddle,escapedColumn,escapedInner,middleProfile,secondColumn,
      h77,hn,hp,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
  by_cases h78 : phase80 i=78
  · have hn : phase80 (tick i)=79 := by omega
    have hp := one_profile_window i ⟨2,by omega⟩ (by simpa using h78)
    change donorProfile 1 i=(⟨0,0,7⟩ : Port) at hp
    have h4 : i.val%4=2 := by dsimp only [phase80] at h78; omega
    apply (escapePhase i.val _ _ _ _).mpr
    simp [h4,escapedMiddle,escapedColumn,escapedInner,middleProfile,secondColumn,
      h78,hn,hp,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
  by_cases h79 : phase80 i=79
  · have hn : phase80 (tick i)=0 := by omega
    have hp := one_profile_window i ⟨3,by omega⟩ (by simpa using h79)
    change donorProfile 1 i=(⟨0,1,0⟩ : Port) at hp
    have h4 : i.val%4=3 := by dsimp only [phase80] at h79; omega
    apply (escapePhase i.val _ _ _ _).mpr
    simp [h4,escapedMiddle,escapedColumn,escapedInner,middleProfile,secondColumn,
      h79,hn,hp,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
  have n0 : phase80 (tick i)≠0 := by omega
  have n41 : phase80 (tick i)≠41 := by omega
  have n42 : phase80 (tick i)≠42 := by omega
  have n77 : phase80 (tick i)≠77 := by omega
  have n78 : phase80 (tick i)≠78 := by omega
  have n79 : phase80 (tick i)≠79 := by omega
  simpa only [escapedMiddle,escapedColumn,escapedInner,h0,h40,h41,h42,
    h76,h77,h78,h79,n0,n41,n42,n77,n78,n79,ite_false] using
    (donor_two_column_branch B).2.1 i

private theorem inner_valid (B : Branches) (i : Time) :
    Valid i.val (escapedInner B i) := by
  have hb := (B (epoch80 i)).isLt
  by_cases h0 : phase80 i=0
  · have h2 : i.val%2=0 := by dsimp only [phase80] at h0; omega
    simp [escapedInner,h0,Valid,Legal,clock,h2]
    all_goals omega
  by_cases h40 : phase80 i=40
  · have h2 : i.val%2=0 := by dsimp only [phase80] at h40; omega
    simp [escapedInner,h40,Valid,Legal,clock,h2]
    all_goals omega
  by_cases h41 : phase80 i=41
  · have h2 : i.val%2=1 := by dsimp only [phase80] at h41; omega
    simp [escapedInner,h41,Valid,Legal,clock,h2]
    all_goals omega
  by_cases h42 : phase80 i=42
  · have h2 : i.val%2=0 := by dsimp only [phase80] at h42; omega
    simp [escapedInner,h42,Valid,Legal,clock,h2]
    all_goals omega
  by_cases h76 : phase80 i=76
  · have h2 : i.val%2=0 := by dsimp only [phase80] at h76; omega
    simp [escapedInner,h76,Valid,Legal,clock,h2]
    all_goals omega
  by_cases h77 : phase80 i=77
  · have h2 : i.val%2=1 := by dsimp only [phase80] at h77; omega
    simp [escapedInner,h77,Valid,Legal,clock,h2]
    all_goals omega
  by_cases h78 : phase80 i=78
  · have h2 : i.val%2=0 := by dsimp only [phase80] at h78; omega
    simp [escapedInner,h78,Valid,Legal,clock,h2]
    all_goals omega
  by_cases h79 : phase80 i=79
  · have h2 : i.val%2=1 := by dsimp only [phase80] at h79; omega
    simp [escapedInner,h79,Valid,Legal,clock,h2]
    all_goals omega
  simpa only [escapedInner,h0,h40,h41,h42,h76,h77,h78,h79,ite_false] using
    (donor_two_column_branch B).2.2.2 i

private theorem phase_at (j : Fin 3) (r : Fin 80) :
    phase80 (at80 j r)=r.val := by
  dsimp only [phase80,at80]
  omega

private theorem epoch_at (j : Fin 3) (r : Fin 80) :
    epoch80 (at80 j r)=j := by
  apply Fin.ext
  dsimp only [epoch80,at80]
  omega

/-- The SAME selected first column admits this different actual second
column, with both complete inward profiles valid at every original time. -/
theorem donor_same_first_escape (B : Branches) :
    Link (donorProfile 0) (firstColumn B) (escapedMiddle B) ∧
    Link (escapedMiddle B) (escapedColumn B) (escapedInner B) ∧
    (∀ i : Time, Valid i.val (escapedMiddle B i)) ∧
    (∀ i : Time, Valid i.val (escapedInner B i)) := by
  exact ⟨first_link B,second_link B,fun i => (second_link B i).1,inner_valid B⟩

/-- Both coefficients differ from the selected second recipe, including B=1. -/
theorem escape_coefficients_41_42 (B : Branches) (j : Fin 3) :
    escapedColumn B (at80 j ⟨41,by omega⟩)=3+(B j).val ∧
    escapedColumn B (at80 j ⟨42,by omega⟩)=6+2*(B j).val ∧
    escapedColumn B (at80 j ⟨41,by omega⟩)≠
      secondColumn B (at80 j ⟨41,by omega⟩) ∧
    escapedColumn B (at80 j ⟨42,by omega⟩)≠
      secondColumn B (at80 j ⟨42,by omega⟩) := by
  simp [escapedColumn,secondColumn,phase_at,epoch_at]
  all_goals omega

/-- The changed full ports remove the old selected local four-port pattern.
The actual time42 inward high carry is one and its delay is7+2*B. -/
theorem escape_ports_40_42 (B : Branches) (j : Fin 3) :
    escapedMiddle B (at80 j ⟨42,by omega⟩)=(⟨0,0,4⟩ : Port) ∧
    escapedInner B (at80 j ⟨40,by omega⟩)=(⟨0,0,3+(B j).val⟩ : Port) ∧
    escapedInner B (at80 j ⟨41,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    escapedInner B (at80 j ⟨42,by omega⟩)=(⟨0,1,7+2*(B j).val⟩ : Port) := by
  simp [escapedMiddle,escapedInner,phase_at,epoch_at]

/-- The wrap modification changes the literal time0 second coefficient.
Its time79 successor is this SAME time0 value, including239→0. -/
theorem escape_wrap_readout (B : Branches) (j : Fin 3) :
    escapedMiddle B (at80 j ⟨0,by omega⟩)=(⟨1,1,3⟩ : Port) ∧
    escapedColumn B (at80 j ⟨0,by omega⟩)=12 ∧
    escapedColumn B (at80 j ⟨77,by omega⟩)=4 ∧
    escapedColumn B (at80 j ⟨78,by omega⟩)=9 ∧
    escapedColumn B (at80 j ⟨79,by omega⟩)=16 ∧
    escapedInner B (at80 j ⟨0,by omega⟩)=(⟨1,0,2⟩ : Port) ∧
    secondColumn B (at80 j ⟨0,by omega⟩)=3 := by
  have hzero := one_column_zero (at80 j ⟨0,by omega⟩)
    (by simpa only [phase_at] using (rfl : (0 : Nat)=0))
  simp [escapedMiddle,escapedColumn,escapedInner,secondColumn,phase_at,epoch_at,hzero]

/-- No choice of the old three B bits reproduces this actual second column. -/
theorem escape_outside_all_second_recipes (B : Branches) :
    ∀ C : Branches, escapedColumn B≠secondColumn C := by
  intro C he
  have h := congrArg (fun x : Column => x (at80 ⟨0,by omega⟩ ⟨0,by omega⟩)) he
  have hnew := (escape_wrap_readout B ⟨0,by omega⟩).2.1
  have hold := (escape_wrap_readout C ⟨0,by omega⟩).2.2.2.2.2.2
  rw [hnew,hold] at h
  omega

private theorem wrap_three_step_obstruction
    (x78 x79 x0 x1 : Nat) (q78 q79 q0 : Port)
    (h78 : Step 2 (⟨0,0,9⟩ : Port) x78 x79 q78)
    (h79 : Step 3 (⟨1,0,0⟩ : Port) x79 x0 q79)
    (h0 : Step 0 (⟨1,0,2⟩ : Port) x0 x1 q0) : False := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h78 h79 h0
  have hx0 : x0=1 := by omega
  have hx79 : x79=0 := by omega
  omega

/-- The independent wrap modification prevents every third actual Link.
The proof retains the original238→239→0 seam; the target is arbitrary. -/
theorem escape_wrap_no_third_link (B : Branches) (x : Column) (q : Profile)
    (hx : Link (escapedInner B) x q) : False := by
  have h78 := (escapePhase 238 _ _ _ _).mp (hx ⟨238,by omega⟩)
  have h79 := (escapePhase 239 _ _ _ _).mp (hx ⟨239,by omega⟩)
  have h0 := (escapePhase 0 _ _ _ _).mp (hx ⟨0,by omega⟩)
  change Step 2 (⟨0,0,9⟩ : Port)
    (x ⟨238,by omega⟩) (x ⟨239,by omega⟩) (q ⟨238,by omega⟩) at h78
  change Step 3 (⟨1,0,0⟩ : Port)
    (x ⟨239,by omega⟩) (x ⟨0,by omega⟩) (q ⟨239,by omega⟩) at h79
  change Step 0 (⟨1,0,2⟩ : Port)
    (x ⟨0,by omega⟩) (x ⟨1,by omega⟩) (q ⟨0,by omega⟩) at h0
  exact wrap_three_step_obstruction _ _ _ _ _ _ _ h78 h79 h0

#check @donor_same_first_escape
#print axioms donor_same_first_escape
#check @escape_coefficients_41_42
#print axioms escape_coefficients_41_42
#check @escape_ports_40_42
#print axioms escape_ports_40_42
#check @escape_wrap_readout
#print axioms escape_wrap_readout
#check @escape_outside_all_second_recipes
#print axioms escape_outside_all_second_recipes
#check @escape_wrap_no_third_link
#print axioms escape_wrap_no_third_link
end Rec0Rotation.CompactDonorCarryEscape
