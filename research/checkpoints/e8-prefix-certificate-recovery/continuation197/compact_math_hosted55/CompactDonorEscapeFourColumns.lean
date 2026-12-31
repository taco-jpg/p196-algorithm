import CompactDonorCarryEscape
import CompactDonorThirdBranchPatch
import Lean.PrivateName

/-! Four actual donor-outgoing columns with the first B branch selected.
The phase42 carry escape is retained, while the independent time0 wrap
counterexample is not used. The second target at48 is explicitly retargeted.
Every shared full profile and original240-time seam is part of the chain.
No terminal cap, further outgoing edge, or solver filter is asserted. -/
namespace Rec0Rotation.CompactDonorEscapeFourColumns
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorThirdBranchPatch
open Rec0Rotation.CompactDonorCarryEscape
open Rec0Rotation.CompactDonorBranchPatch (at80)
open Rec0Rotation.CompactSpatialIncomingTransfer (residueValue)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def branches : Branches := fun _ => ⟨1,by omega⟩

def middle : Profile := fun i =>
  if phase80 i=42 then ⟨0,0,4⟩ else middleProfile branches i

def columnTwo : Column := fun i =>
  if phase80 i=41 then 4 else if phase80 i=42 then 8
  else secondColumn branches i

def profileTwo : Profile := fun i =>
  if phase80 i=40 then ⟨0,0,4⟩
  else if phase80 i=41 then ⟨0,0,0⟩
  else if phase80 i=42 then ⟨0,1,9⟩
  else retargetedProfile branches i

def thirdCoefficient : Nat → Nat
  | 0 => 3
  | 1 => 8
  | 2 => 17
  | 3 => 11
  | 4 => 4
  | 5 => 7
  | 6 => 15
  | 7 => 14
  | _ => 0

private def thirdSource : Nat → Port
  | 0 => ⟨1,0,4⟩
  | 1 => ⟨1,0,0⟩
  | 2 => ⟨0,1,4⟩
  | 3 => ⟨1,1,0⟩
  | 4 => ⟨0,0,4⟩
  | 5 => ⟨0,0,0⟩
  | 6 => ⟨0,1,9⟩
  | _ => ⟨0,0,0⟩

private def thirdTarget : Nat → Port
  | 0 => ⟨0,0,5⟩
  | 1 => ⟨0,0,0⟩
  | 2 => ⟨1,1,8⟩
  | 3 => ⟨1,1,0⟩
  | 4 => ⟨0,0,3⟩
  | 5 => ⟨0,1,0⟩
  | 6 => ⟨1,0,5⟩
  | _ => ⟨0,0,0⟩

def columnThree : Column := fun i =>
  if 36≤phase80 i ∧ phase80 i≤43 then thirdCoefficient (phase80 i-36)
  else thirdColumn branches i

def profileThree : Profile := fun i =>
  if 36≤phase80 i ∧ phase80 i≤42 then thirdTarget (phase80 i-36)
  else thirdProfile branches i

def fourthCoefficient : Nat → Nat
  | 0 => 0
  | 1 => 8
  | 2 => 17
  | 3 => 12
  | 4 => 5
  | 5 => 6
  | 6 => 12
  | 7 => 11
  | 8 => 3
  | 9 => 12
  | 10 => 4
  | 11 => 10
  | 12 => 2
  | 13 => 2
  | 14 => 5
  | 15 => 11
  | 16 => 3
  | 17 => 9
  | _ => 0

private def fourthSource : Nat → Port
  | 0 => ⟨0,0,0⟩
  | 1 => ⟨0,0,0⟩
  | 2 => ⟨0,1,5⟩
  | 3 => ⟨1,1,0⟩
  | 4 => ⟨0,0,5⟩
  | 5 => ⟨0,0,0⟩
  | 6 => ⟨1,1,8⟩
  | 7 => ⟨1,1,0⟩
  | 8 => ⟨0,0,3⟩
  | 9 => ⟨0,1,0⟩
  | 10 => ⟨1,0,5⟩
  | 11 => ⟨1,1,0⟩
  | 12 => ⟨1,0,3⟩
  | 13 => ⟨0,0,0⟩
  | 14 => ⟨0,0,6⟩
  | 15 => ⟨1,1,0⟩
  | 16 => ⟨0,0,3⟩
  | _ => ⟨0,0,0⟩

private def fourthTarget : Nat → Port
  | 0 => ⟨0,0,8⟩
  | 1 => ⟨0,1,0⟩
  | 2 => ⟨1,0,7⟩
  | 3 => ⟨1,0,0⟩
  | 4 => ⟨0,0,1⟩
  | 5 => ⟨0,0,0⟩
  | 6 => ⟨1,0,2⟩
  | 7 => ⟨1,0,0⟩
  | 8 => ⟨0,0,9⟩
  | 9 => ⟨1,0,0⟩
  | 10 => ⟨0,0,4⟩
  | 11 => ⟨1,1,0⟩
  | 12 => ⟨0,0,0⟩
  | 13 => ⟨0,1,0⟩
  | 14 => ⟨0,0,5⟩
  | 15 => ⟨1,0,0⟩
  | 16 => ⟨0,0,6⟩
  | _ => ⟨0,0,0⟩

def columnFour : Column := fun i =>
  if 32≤phase80 i ∧ phase80 i≤49 then fourthCoefficient (phase80 i-32)
  else donorColumn 3 i

def profileFour : Profile := fun i =>
  if 32≤phase80 i ∧ phase80 i≤48 then fourthTarget (phase80 i-32)
  else donorProfile 4 i

macro "fourProfileAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorCarryEscape
    `Rec0Rotation.CompactDonorCarryEscape.profile_at_phase))

macro "fourDeleting" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorCarryEscape
    `Rec0Rotation.CompactDonorCarryEscape.donor_deleting))

macro "fourDonorStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorCarryEscape
    `Rec0Rotation.CompactDonorCarryEscape.donor_step_at))

macro "fourPhaseAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorCarryEscape
    `Rec0Rotation.CompactDonorCarryEscape.phase_at))

macro "fourPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))

macro "fourTick" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.phase_tick))

macro "fourCutTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCutRotation
    `Rec0Rotation.CompactCutRotation.donorPort_rotation_cut02))

macro "fourCutThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCutRotation
    `Rec0Rotation.CompactCutRotation.donorPort_rotation_cut03))

macro "fourZeroPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.zero_ports))

macro "fourZeroPort" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.zeroPort))

macro "fourFirstFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.first_port_four))

macro "fourPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.ports_all))

macro "fourPort24" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_24))

private theorem first_link :
    Link (donorProfile 0) (firstColumn branches) middle := by
  intro i
  by_cases h42 : phase80 i=42
  · have h := (donor_same_first_escape branches).1 i
    simpa [middle,escapedMiddle,h42] using h
  · simpa only [middle,h42,ite_false] using
      (donor_three_column_branch branches).1 i

private theorem second_link :
    Link middle columnTwo profileTwo := by
  intro i
  have ht := fourTick i
  have hb : phase80 i<80 := by dsimp only [phase80]; omega
  by_cases h40 : phase80 i=40
  · have hn : phase80 (tick i)=41 := by omega
    have h := (donor_same_first_escape branches).2.1 i
    simpa [middle,columnTwo,profileTwo,escapedMiddle,escapedColumn,escapedInner,
      branches,h40,hn] using h
  by_cases h41 : phase80 i=41
  · have hn : phase80 (tick i)=42 := by omega
    have h := (donor_same_first_escape branches).2.1 i
    simpa [middle,columnTwo,profileTwo,escapedMiddle,escapedColumn,escapedInner,
      branches,h41,hn] using h
  by_cases h42 : phase80 i=42
  · have hn : phase80 (tick i)=43 := by omega
    have h := (donor_same_first_escape branches).2.1 i
    simpa [middle,columnTwo,profileTwo,escapedMiddle,escapedColumn,escapedInner,
      branches,h42,hn] using h
  have hn41 : phase80 (tick i)≠41 := by omega
  have hn42 : phase80 (tick i)≠42 := by omega
  simpa only [middle,columnTwo,profileTwo,h40,h41,h42,hn41,hn42,ite_false] using
    (donor_three_column_branch branches).2.1 i

private theorem donor_two_at (i : Time) (r : Nat) (hr : r<80)
    (h : phase80 i=r) :
    donorProfile 2 i=donorPort 0 ((r+8)%80) := by
  rw [fourProfileAt 2 i r hr h]
  have hh := fourCutTwo ⟨r,hr⟩
  change donorPort 2 r=donorPort 0 ((r+8)%80) at hh
  exact hh

private theorem donor_three_at (i : Time) (r : Nat) (hr : r<80)
    (h : phase80 i=r) :
    donorProfile 3 i=donorPort 0 ((r+52)%80) := by
  rw [fourProfileAt 3 i r hr h]
  have hh := fourCutThree ⟨r,hr⟩
  change donorPort 3 r=donorPort 0 ((r+52)%80) at hh
  exact hh

private theorem donor_two_window (i : Time) (r : Fin 4)
    (h : phase80 i=36+r.val) :
    donorProfile 2 i=fourZeroPort (4+r.val) := by
  rw [donor_two_at i (36+r.val) (by omega) h]
  have hm : (36+r.val+8)%80=40+(4+r.val) := by omega
  rw [hm]
  exact fourZeroPorts ⟨4+r.val,by omega⟩

private theorem column_two_at36 (i : Time) (h : phase80 i=36) :
    donorColumn 2 i=3 := by
  have hp := donor_two_window i ⟨0,by omega⟩ (by simpa using h)
  change donorProfile 2 i=(⟨1,0,4⟩ : Port) at hp
  have h4 : i.val%4=0 := by dsimp only [phase80] at h; omega
  have hd := fourDeleting 2 (by omega) i h4
  simpa [hp,residueValue] using hd

private theorem column_three_outside (i : Time)
    (h : ¬(37≤phase80 i ∧ phase80 i≤42)) :
    columnThree i=thirdColumn branches i := by
  by_cases h36 : phase80 i=36
  · have hx := column_two_at36 i h36
    simp [columnThree,thirdColumn,thirdCoefficient,h36,hx]
  by_cases h43 : phase80 i=43
  · simp [columnThree,thirdColumn,thirdCoefficient,branches,h43]
  have hw : ¬(36≤phase80 i ∧ phase80 i≤43) := by omega
  simp only [columnThree,hw,ite_false]

private theorem donor_three_at32 (i : Time) (h : phase80 i=32) :
    donorProfile 3 i=(⟨0,0,0⟩ : Port) := by
  rw [donor_three_at i 32 (by omega) h]
  exact fourFirstFour

private theorem column_three_at32 (i : Time) (h : phase80 i=32) :
    donorColumn 3 i=0 := by
  have hp := donor_three_at32 i h
  have h4 : i.val%4=0 := by dsimp only [phase80] at h; omega
  have hd := fourDeleting 3 (by omega) i h4
  simpa [hp,residueValue] using hd

private theorem column_three_at49_epoch (j : Fin 3) :
    donorColumn 3 (at80 j ⟨49,by omega⟩)=9 := by
  change donorColumn 3 (at80 j (49 : Fin 80))=9
  have p49 : donorProfile 3 (at80 j ⟨49,by omega⟩)=(⟨0,0,0⟩ : Port) := by
    rw [donor_three_at _ 49 (by omega)
      (by dsimp only [phase80,at80]; omega)]
    change donorPort 0 21=(⟨0,0,0⟩ : Port)
    exact (fourPorts ⟨5,by omega⟩).1
  have p50 : donorProfile 3 (at80 j ⟨50,by omega⟩)=(⟨1,1,7⟩ : Port) := by
    rw [donor_three_at _ 50 (by omega)
      (by dsimp only [phase80,at80]; omega)]
    change donorPort 0 22=(⟨1,1,7⟩ : Port)
    exact (fourPorts ⟨5,by omega⟩).2.1
  have p51 : donorProfile 3 (at80 j ⟨51,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    rw [donor_three_at _ 51 (by omega)
      (by dsimp only [phase80,at80]; omega)]
    change donorPort 0 23=(⟨1,1,0⟩ : Port)
    exact (fourPorts ⟨5,by omega⟩).2.2
  have p52 : donorProfile 3 (at80 j ⟨52,by omega⟩)=(⟨1,1,5⟩ : Port) := by
    rw [donor_three_at _ 52 (by omega)
      (by dsimp only [phase80,at80]; omega)]
    change donorPort 0 24=(⟨1,1,5⟩ : Port)
    exact fourPort24
  change donorProfile 3 (at80 j (49 : Fin 80))=(⟨0,0,0⟩ : Port) at p49
  change donorProfile 3 (at80 j (50 : Fin 80))=(⟨1,1,7⟩ : Port) at p50
  change donorProfile 3 (at80 j (51 : Fin 80))=(⟨1,1,0⟩ : Port) at p51
  change donorProfile 3 (at80 j (52 : Fin 80))=(⟨1,1,5⟩ : Port) at p52
  have x52 : donorColumn 3 (at80 j (52 : Fin 80))=14 := by
    have hd := fourDeleting 3 (by omega) (at80 j (52 : Fin 80))
      (by change (80*j.val+52)%4=0; omega)
    simpa [p52,residueValue] using hd
  have h49 := fourDonorStep 3 (by omega) j 49 (by omega)
  have h50 := fourDonorStep 3 (by omega) j 50 (by omega)
  have h51 := fourDonorStep 3 (by omega) j 51 (by omega)
  change Step 1 (donorProfile 3 (at80 j (49 : Fin 80)))
    (donorColumn 3 (at80 j (49 : Fin 80))) (donorColumn 3 (at80 j (50 : Fin 80)))
    (donorProfile 4 (at80 j (49 : Fin 80))) at h49
  change Step 2 (donorProfile 3 (at80 j (50 : Fin 80)))
    (donorColumn 3 (at80 j (50 : Fin 80))) (donorColumn 3 (at80 j (51 : Fin 80)))
    (donorProfile 4 (at80 j (50 : Fin 80))) at h50
  change Step 3 (donorProfile 3 (at80 j (51 : Fin 80)))
    (donorColumn 3 (at80 j (51 : Fin 80))) (donorColumn 3 (at80 j (52 : Fin 80)))
    (donorProfile 4 (at80 j (51 : Fin 80))) at h51
  have hh49 := (donor_profile_valid 4 (at80 j (49 : Fin 80))).2.1
  have hh50 := (donor_profile_valid 4 (at80 j (50 : Fin 80))).2.1
  have hh51 := (donor_profile_valid 4 (at80 j (51 : Fin 80))).2.1
  rw [p49] at h49
  rw [p50] at h50
  rw [p51,x52] at h51
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h49 h50 h51
  omega

private theorem column_three_at49 (i : Time) (h : phase80 i=49) :
    donorColumn 3 i=9 := by
  have hi : i=at80 (epoch80 i) ⟨49,by omega⟩ := by
    apply Fin.ext
    dsimp only [epoch80,phase80,at80] at *
    omega
  rw [hi]
  exact column_three_at49_epoch (epoch80 i)

private theorem column_four_outside (i : Time)
    (h : ¬(33≤phase80 i ∧ phase80 i≤48)) :
    columnFour i=donorColumn 3 i := by
  by_cases h32 : phase80 i=32
  · have hx := column_three_at32 i h32
    simp [columnFour,fourthCoefficient,h32,hx]
  by_cases h49 : phase80 i=49
  · have hx := column_three_at49 i h49
    simp [columnFour,fourthCoefficient,h49,hx]
  have hw : ¬(32≤phase80 i ∧ phase80 i≤49) := by omega
  simp only [columnFour,hw,ite_false]

private theorem third_source_window (i : Time) (r : Fin 7)
    (h : phase80 i=36+r.val) : profileTwo i=thirdSource r.val := by
  rcases r with ⟨r,hr⟩
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hp := donor_two_window i ⟨0,by omega⟩ (by simpa using h)
    change donorProfile 2 i=(⟨1,0,4⟩ : Port) at hp
    simp [profileTwo,retargetedProfile,innerProfile,branches,h,hp,thirdSource]
  · have hp := donor_two_window i ⟨1,by omega⟩ (by simpa using h)
    change donorProfile 2 i=(⟨1,0,0⟩ : Port) at hp
    simp [profileTwo,retargetedProfile,innerProfile,branches,h,hp,thirdSource]
  · have hp := donor_two_window i ⟨2,by omega⟩ (by simpa using h)
    change donorProfile 2 i=(⟨0,1,4⟩ : Port) at hp
    simp [profileTwo,retargetedProfile,innerProfile,branches,h,hp,thirdSource]
  · have hp := donor_two_window i ⟨3,by omega⟩ (by simpa using h)
    change donorProfile 2 i=(⟨1,1,0⟩ : Port) at hp
    simp [profileTwo,retargetedProfile,innerProfile,branches,h,hp,thirdSource]
  · simp [profileTwo,h,thirdSource]
  · simp [profileTwo,h,thirdSource]
  · simp [profileTwo,h,thirdSource]

private theorem third_coefficient_window (i : Time) (r : Fin 8)
    (h : phase80 i=36+r.val) : columnThree i=thirdCoefficient r.val := by
  have hw : 36≤phase80 i ∧ phase80 i≤43 := by omega
  have hr : phase80 i-36=r.val := by omega
  rw [columnThree,if_pos hw,hr]

private theorem third_target_window (i : Time) (r : Fin 7)
    (h : phase80 i=36+r.val) : profileThree i=thirdTarget r.val := by
  have hw : 36≤phase80 i ∧ phase80 i≤42 := by omega
  have hr : phase80 i-36=r.val := by omega
  rw [profileThree,if_pos hw,hr]

private theorem third_steps : ∀ r : Fin 7,
    Step (36+r.val) (thirdSource r.val) (thirdCoefficient r.val)
      (thirdCoefficient (r.val+1)) (thirdTarget r.val) := by
  unfold Step Valid Legal Emit W20Spatial.Bind
  decide +kernel

private theorem third_link :
    Link profileTwo columnThree profileThree := by
  intro i
  have hb : phase80 i<80 := by dsimp only [phase80]; omega
  have ht := fourTick i
  by_cases hw : 36≤phase80 i ∧ phase80 i≤42
  · let r : Fin 7 := ⟨phase80 i-36,by omega⟩
    have hr : phase80 i=36+r.val := by dsimp only [r]; omega
    have hn : phase80 (tick i)=36+(r.val+1) := by omega
    have h4 : i.val%4=(36+r.val)%4 := by
      dsimp only [phase80] at hr
      omega
    have hp := third_source_window i r hr
    have hx := third_coefficient_window i ⟨r.val,by omega⟩ hr
    have hy := third_coefficient_window (tick i) ⟨r.val+1,by omega⟩ hn
    have hq := third_target_window i r hr
    apply (fourPhase i.val _ _ _ _).mpr
    have hs := (fourPhase (36+r.val) _ _ _ _).mp (third_steps r)
    simpa only [h4,hp,hx,hy,hq] using hs
  have h40 : phase80 i≠40 := by omega
  have h41 : phase80 i≠41 := by omega
  have h42 : phase80 i≠42 := by omega
  have hx := column_three_outside i (by omega)
  have hy := column_three_outside (tick i) (by omega)
  simpa only [profileTwo,profileThree,hw,h40,h41,h42,hx,hy,ite_false] using
    (donor_three_column_branch branches).2.2.1 i

private theorem fourth_source_window (i : Time) (r : Fin 17)
    (h : phase80 i=32+r.val) : profileThree i=fourthSource r.val := by
  rcases r with ⟨r,hr⟩
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨
    r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hp := donor_three_at32 i (by simpa using h)
    simp [profileThree,thirdProfile,branches,h,hp,fourthSource]
  · have hp : donorProfile 3 i=(⟨0,0,0⟩ : Port) := by
      rw [donor_three_at i 33 (by omega) (by simpa using h)]
      exact (fourPorts ⟨1,by omega⟩).1
    simp [profileThree,thirdProfile,branches,h,hp,fourthSource]
  · have hp : donorProfile 3 i=(⟨0,1,5⟩ : Port) := by
      rw [donor_three_at i 34 (by omega) (by simpa using h)]
      exact (fourPorts ⟨1,by omega⟩).2.1
    simp [profileThree,thirdProfile,branches,h,hp,fourthSource]
  · have hp : donorProfile 3 i=(⟨1,1,0⟩ : Port) := by
      rw [donor_three_at i 35 (by omega) (by simpa using h)]
      exact (fourPorts ⟨1,by omega⟩).2.2
    simp [profileThree,thirdProfile,branches,h,hp,fourthSource]
  · simp [profileThree,thirdTarget,thirdProfile,branches,h,fourthSource]
  · simp [profileThree,thirdTarget,thirdProfile,branches,h,fourthSource]
  · simp [profileThree,thirdTarget,thirdProfile,branches,h,fourthSource]
  · simp [profileThree,thirdTarget,thirdProfile,branches,h,fourthSource]
  · simp [profileThree,thirdTarget,thirdProfile,branches,h,fourthSource]
  · simp [profileThree,thirdTarget,thirdProfile,branches,h,fourthSource]
  · simp [profileThree,thirdTarget,thirdProfile,branches,h,fourthSource]
  · simp [profileThree,thirdTarget,thirdProfile,branches,h,fourthSource]
  · simp [profileThree,thirdTarget,thirdProfile,branches,h,fourthSource]
  · simp [profileThree,thirdTarget,thirdProfile,branches,h,fourthSource]
  · simp [profileThree,thirdTarget,thirdProfile,branches,h,fourthSource]
  · simp [profileThree,thirdTarget,thirdProfile,branches,h,fourthSource]
  · simp [profileThree,thirdTarget,thirdProfile,branches,h,fourthSource]

private theorem fourth_coefficient_window (i : Time) (r : Fin 18)
    (h : phase80 i=32+r.val) : columnFour i=fourthCoefficient r.val := by
  have hw : 32≤phase80 i ∧ phase80 i≤49 := by omega
  have hr : phase80 i-32=r.val := by omega
  rw [columnFour,if_pos hw,hr]

private theorem fourth_target_window (i : Time) (r : Fin 17)
    (h : phase80 i=32+r.val) : profileFour i=fourthTarget r.val := by
  have hw : 32≤phase80 i ∧ phase80 i≤48 := by omega
  have hr : phase80 i-32=r.val := by omega
  rw [profileFour,if_pos hw,hr]

private theorem fourth_steps : ∀ r : Fin 17,
    Step (32+r.val) (fourthSource r.val) (fourthCoefficient r.val)
      (fourthCoefficient (r.val+1)) (fourthTarget r.val) := by
  unfold Step Valid Legal Emit W20Spatial.Bind
  decide +kernel

private theorem fourth_valid_table : ∀ r : Fin 17,
    Valid (32+r.val) (fourthTarget r.val) := by
  unfold Valid Legal
  decide +kernel

private theorem fourth_link :
    Link profileThree columnFour profileFour := by
  intro i
  have hb : phase80 i<80 := by dsimp only [phase80]; omega
  have ht := fourTick i
  by_cases hw : 32≤phase80 i ∧ phase80 i≤48
  · let r : Fin 17 := ⟨phase80 i-32,by omega⟩
    have hr : phase80 i=32+r.val := by dsimp only [r]; omega
    have hn : phase80 (tick i)=32+(r.val+1) := by omega
    have h4 : i.val%4=(32+r.val)%4 := by
      dsimp only [phase80] at hr
      omega
    have hp := fourth_source_window i r hr
    have hx := fourth_coefficient_window i ⟨r.val,by omega⟩ hr
    have hy := fourth_coefficient_window (tick i) ⟨r.val+1,by omega⟩ hn
    have hq := fourth_target_window i r hr
    apply (fourPhase i.val _ _ _ _).mpr
    have hs := (fourPhase (32+r.val) _ _ _ _).mp (fourth_steps r)
    simpa only [h4,hp,hx,hy,hq] using hs
  have h36_42 : ¬(36≤phase80 i ∧ phase80 i≤42) := by omega
  have h39 : phase80 i≠39 := by omega
  have h40 : phase80 i≠40 := by omega
  have h41 : phase80 i≠41 := by omega
  have h42 : phase80 i≠42 := by omega
  have h43 : phase80 i≠43 := by omega
  have h44 : phase80 i≠44 := by omega
  have h45 : phase80 i≠45 := by omega
  have h46 : phase80 i≠46 := by omega
  have h47 : phase80 i≠47 := by omega
  have h48 : phase80 i≠48 := by omega
  have hp : profileThree i=donorProfile 3 i := by
    simp only [profileThree,h36_42,thirdProfile,h39,h40,h41,h42,h43,h44,h45,h46,
      h47,h48,ite_false]
  have hx := column_four_outside i (by omega)
  have hy := column_four_outside (tick i) (by omega)
  simpa only [hp,hx,hy,profileFour,hw,ite_false] using donor_column_link 3 (by omega) i

private theorem fourth_valid (i : Time) : Valid i.val (profileFour i) := by
  by_cases hw : 32≤phase80 i ∧ phase80 i≤48
  · let r : Fin 17 := ⟨phase80 i-32,by omega⟩
    have hr : phase80 i=32+r.val := by dsimp only [r]; omega
    have h4 : i.val%4=(32+r.val)%4 := by
      dsimp only [phase80] at hr
      omega
    rw [fourth_target_window i r hr]
    exact (thirdBranchValidPhase i.val (32+r.val) _ h4).mpr (fourth_valid_table r)
  · simpa only [profileFour,hw,ite_false] using donor_profile_valid 4 i

/-- Four SAME original spatial Links. The first selected B column is
unchanged, but the actual second coefficient recipe is different. -/
theorem four_original_links :
    Link (donorProfile 0) (firstColumn branches) middle ∧
    Link middle columnTwo profileTwo ∧
    Link profileTwo columnThree profileThree ∧
    Link profileThree columnFour profileFour ∧
    (∀ i : Time, Valid i.val (middle i)) ∧
    (∀ i : Time, Valid i.val (profileTwo i)) ∧
    (∀ i : Time, Valid i.val (profileThree i)) ∧
    (∀ i : Time, Valid i.val (profileFour i)) := by
  exact ⟨first_link,second_link,third_link,fourth_link,
    fun i => (second_link i).1,fun i => (third_link i).1,
    fun i => (fourth_link i).1,fourth_valid⟩

/-- The second column escapes the old recipe. The actual time48 target is
the independent retarget required by the retained third-column tail. -/
theorem second_escape_readout (j : Fin 3) :
    columnTwo (at80 j ⟨41,by omega⟩)=4 ∧
    columnTwo (at80 j ⟨42,by omega⟩)=8 ∧
    columnTwo≠secondColumn branches ∧
    profileTwo (at80 j ⟨48,by omega⟩)=(⟨1,0,6⟩ : Port) := by
  change columnTwo (at80 j (41 : Fin 80))=4 ∧
    columnTwo (at80 j (42 : Fin 80))=8 ∧
    columnTwo≠secondColumn branches ∧
    profileTwo (at80 j (48 : Fin 80))=(⟨1,0,6⟩ : Port)
  have h41 : phase80 (at80 j (41 : Fin 80))=41 := by
    change (80*j.val+41)%80=41
    omega
  have h42 : phase80 (at80 j (42 : Fin 80))=42 := by
    change (80*j.val+42)%80=42
    omega
  have h48 : phase80 (at80 j (48 : Fin 80))=48 := by
    change (80*j.val+48)%80=48
    omega
  refine ⟨?_,?_,?_,?_⟩
  · simp [columnTwo,h41]
  · simp [columnTwo,h42]
  · intro he
    have hh := congrArg (fun x : Column => x (at80 j (41 : Fin 80))) he
    change columnTwo (at80 j (41 : Fin 80))=secondColumn branches (at80 j (41 : Fin 80)) at hh
    simp [columnTwo,secondColumn,branches,h41] at hh
  · simp [profileTwo,retargetedProfile,branches,h48]

/-- Every modified third-column coefficient, with its exact baseline endpoints. -/
theorem third_coefficient_readout (j : Fin 3) (r : Fin 8) :
    columnThree (at80 j ⟨36+r.val,by omega⟩)=thirdCoefficient r.val := by
  exact third_coefficient_window _ r (by dsimp only [phase80,at80]; omega)

/-- Every modified fourth-column coefficient, including the two exact
baseline endpoints at32 and49. -/
theorem fourth_coefficient_readout (j : Fin 3) (r : Fin 18) :
    columnFour (at80 j ⟨32+r.val,by omega⟩)=fourthCoefficient r.val := by
  exact fourth_coefficient_window _ r (by dsimp only [phase80,at80]; omega)

/-- The earlier independent wrap modification is only a two-Link witness.
This exact original239-to0 obstruction explains why that wrap was restored
in the four-column construction above. -/
theorem wrapped_witness_no_next_link (B : Branches) (p : Profile) (x : Column)
    (h : Link (escapedInner B) x p)
    (hp : ∀ i : Time, Valid i.val (p i)) : False := by
  have h0 := h ⟨0,by omega⟩
  have h238 := h ⟨238,by omega⟩
  have h239 := h ⟨239,by omega⟩
  change Step 0 (escapedInner B ⟨0,by omega⟩) (x ⟨0,by omega⟩)
    (x ⟨1,by omega⟩) (p ⟨0,by omega⟩) at h0
  change Step 238 (escapedInner B ⟨238,by omega⟩) (x ⟨238,by omega⟩)
    (x ⟨239,by omega⟩) (p ⟨238,by omega⟩) at h238
  change Step 239 (escapedInner B ⟨239,by omega⟩) (x ⟨239,by omega⟩)
    (x ⟨0,by omega⟩) (p ⟨239,by omega⟩) at h239
  have hh0 := (hp ⟨0,by omega⟩).2.1
  have hh238 := (hp ⟨238,by omega⟩).2.1
  have hh239 := (hp ⟨239,by omega⟩).2.1
  simp [escapedInner,phase80,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at h0 h238 h239
  omega

#check @four_original_links
#print axioms four_original_links
#check @second_escape_readout
#print axioms second_escape_readout
#check @third_coefficient_readout
#print axioms third_coefficient_readout
#check @fourth_coefficient_readout
#print axioms fourth_coefficient_readout
#check @wrapped_witness_no_next_link
#print axioms wrapped_witness_no_next_link
end Rec0Rotation.CompactDonorEscapeFourColumns
