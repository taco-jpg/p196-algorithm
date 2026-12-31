import CompactDonorSecondBranchPatch
import Lean.PrivateName

/-! A third actual donor-side column with the preceding two columns fixed.
The second target is explicitly retargeted at time48. Its high carry is
1-B and its delay is4+2B; the frozen two-column theorem is not modified.
All three epoch bits, full ports, and the original temporal wrap remain. -/
namespace Rec0Rotation.CompactDonorThirdBranchPatch
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def retargetedProfile (B : Branches) : Profile := fun i =>
  if phase80 i=48 then
    ⟨(B (epoch80 i)).val,1-(B (epoch80 i)).val,4+2*(B (epoch80 i)).val⟩
  else innerProfile B i

def thirdColumn (B : Branches) : Column := fun i =>
  if phase80 i=40 then 7+(B (epoch80 i)).val
  else if phase80 i=41 then 10+3*(B (epoch80 i)).val
  else if phase80 i=42 then 6*(B (epoch80 i)).val
  else if phase80 i=43 then 6+8*(B (epoch80 i)).val
  else if phase80 i=44 then 13-3*(B (epoch80 i)).val
  else if phase80 i=45 then 12-9*(B (epoch80 i)).val
  else if phase80 i=46 then 5+(B (epoch80 i)).val
  else if phase80 i=47 then 7+5*(B (epoch80 i)).val
  else if phase80 i=48 then 14-9*(B (epoch80 i)).val
  else donorColumn 2 i

def thirdProfile (B : Branches) : Profile := fun i =>
  if phase80 i=39 then ⟨1,(B (epoch80 i)).val,0⟩
  else if phase80 i=40 then ⟨0,0,3+2*(B (epoch80 i)).val⟩
  else if phase80 i=41 then ⟨1,0,0⟩
  else if phase80 i=42 then ⟨0,0,6*(B (epoch80 i)).val⟩
  else if phase80 i=43 then ⟨(B (epoch80 i)).val,(B (epoch80 i)).val,0⟩
  else if phase80 i=44 then ⟨1,0,9-6*(B (epoch80 i)).val⟩
  else if phase80 i=45 then ⟨1-(B (epoch80 i)).val,1-(B (epoch80 i)).val,0⟩
  else if phase80 i=46 then ⟨0,0,5+(B (epoch80 i)).val⟩
  else if phase80 i=47 then ⟨(B (epoch80 i)).val,(B (epoch80 i)).val,0⟩
  else if phase80 i=48 then ⟨1-(B (epoch80 i)).val,0,4-(B (epoch80 i)).val⟩
  else donorProfile 3 i

macro "thirdBranchPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "thirdBranchAtPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.at_phase))
macro "thirdBranchColumnAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.column_at))
macro "thirdBranchProfileAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.profile_at))
macro "thirdBranchOneWindow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.one_column_window))
macro "thirdBranchLattice" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.column_lattice))
macro "thirdBranchTick" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.phase_tick))
macro "thirdBranchEpoch" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.epoch_tick))
macro "thirdBranchValidPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.valid_phase))
macro "thirdBranchHeads" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.heads_all))
macro "thirdBranchPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.ports_all))

private def sourceWindow (b : Fin 2) : Nat → Port
  | 0 => ⟨1,1,0⟩ | 1 => ⟨0,0,7+b.val⟩ | 2 => ⟨0,1,0⟩
  | 3 => ⟨1,0,5+2*b.val⟩ | 4 => ⟨1,b.val,0⟩
  | 5 => ⟨0,1,3-3*b.val⟩ | 6 => ⟨0,1-b.val,0⟩
  | 7 => ⟨1,0,1+4*b.val⟩ | 8 => ⟨0,b.val,0⟩
  | _ => ⟨b.val,1-b.val,4+2*b.val⟩

private def coefficientWindow (b : Fin 2) : Nat → Nat
  | 0 => 13 | 1 => 7+b.val | 2 => 10+3*b.val | 3 => 6*b.val
  | 4 => 6+8*b.val | 5 => 13-3*b.val | 6 => 12-9*b.val
  | 7 => 5+b.val | 8 => 7+5*b.val | 9 => 14-9*b.val | _ => 8

private def targetWindow (b : Fin 2) : Nat → Port
  | 0 => ⟨1,b.val,0⟩ | 1 => ⟨0,0,3+2*b.val⟩ | 2 => ⟨1,0,0⟩
  | 3 => ⟨0,0,6*b.val⟩ | 4 => ⟨b.val,b.val,0⟩
  | 5 => ⟨1,0,9-6*b.val⟩ | 6 => ⟨1-b.val,1-b.val,0⟩
  | 7 => ⟨0,0,5+b.val⟩ | 8 => ⟨b.val,b.val,0⟩
  | _ => ⟨1-b.val,0,4-b.val⟩

private theorem column2_lattice (i : Time) :
    donorColumn 2 i =
      digitAt (rp (tile (phaseIter 0 (i.val%8))) 4)
        (place (i.val/8+1) (i.val%8)+2) := by
  have hlen : (rp (tile (phaseIter 0 (i.val%8))) 4).length=80 := by
    simp only [length_rp,(phase_bounds (phaseIter 0 (i.val%8))).2.1]
  have hp : place (i.val/8+1) (i.val%8)+2<
      (rp (tile (phaseIter 0 (i.val%8))) 4).length := by
    rw [hlen]
    unfold place offset
    omega
  unfold donorColumn
  rw [CompactDonorGeometry.periodicDonor_phase_factorization (i.val%8) (by omega)]
  simpa only [List.append_assoc] using
    (digitAt_append hp (run [] (i.val%8) ++
      rp (tile (phaseIter 0 (i.val%8))).reverse 4))

private theorem column1_at39 (i : Time) (h : phase80 i=39) :
    donorColumn 1 i=9 := by
  rw [thirdBranchAtPhase i ⟨39,by omega⟩ h,thirdBranchColumnAt]
  rw [thirdBranchLattice 1 (by omega)]
  have hc : digitAt (rp (tile (phaseIter 0 7)) 4)
      (place 5 7+1)=9 := by
    decide +kernel
  simpa only [CompactDonorBranchPatch.at80,
    show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,
    show (39 : Nat)%8=7 from rfl,
    show (39 : Nat)/8+1=5 from rfl] using hc

private theorem column2_at39 (i : Time) (h : phase80 i=39) :
    donorColumn 2 i=13 := by
  rw [thirdBranchAtPhase i ⟨39,by omega⟩ h,thirdBranchColumnAt]
  rw [column2_lattice]
  have hc : digitAt (rp (tile (phaseIter 0 7)) 4)
      (place 5 7+2)=13 := by
    decide +kernel
  simpa only [CompactDonorBranchPatch.at80,
    show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,
    show (39 : Nat)%8=7 from rfl,
    show (39 : Nat)/8+1=5 from rfl] using hc

private theorem column2_at49 (i : Time) (h : phase80 i=49) :
    donorColumn 2 i=8 := by
  rw [thirdBranchAtPhase i ⟨49,by omega⟩ h,thirdBranchColumnAt]
  rw [column2_lattice]
  have hc : digitAt (rp (tile (phaseIter 0 1)) 4)
      (place 7 1+2)=8 := by
    decide +kernel
  simpa only [CompactDonorBranchPatch.at80,
    show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,
    show (49 : Nat)%8=1 from rfl,
    show (49 : Nat)/8+1=7 from rfl] using hc

private theorem port39_forced (p q : Port)
    (h0 : Step 3 ⟨1,1,0⟩ 10 2 p)
    (h1 : Step 3 p 9 0 q) (hq : q.hi≤1) :
    q=(⟨1,1,0⟩ : Port) := by
  rcases p with ⟨pl,ph,pd⟩
  rcases q with ⟨ql,qh,qd⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h0 h1
  simp only [Port.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem port2_at39 (i : Time) (h : phase80 i=39) :
    donorProfile 2 i=(⟨1,1,0⟩ : Port) := by
  have hn : phase80 (tick i)=40 := by have hh:=thirdBranchTick i; omega
  have hp : donorProfile 0 i=(⟨1,1,0⟩ : Port) := by
    rw [thirdBranchAtPhase i ⟨39,by omega⟩ h,thirdBranchProfileAt]
    exact (thirdBranchPorts ⟨9,by omega⟩).2.2
  have hx : donorColumn 0 i=10 := by
    rw [thirdBranchAtPhase i ⟨39,by omega⟩ h,thirdBranchColumnAt]
    have hh := (thirdBranchHeads ⟨9,by omega⟩).2.2.1
    change digitAt (run periodicDonor (39%8)) (place (39/8+1) (39%8))=10 at hh
    simpa only [donorColumn,CompactDonorBranchPatch.at80,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hh
  have hy : donorColumn 0 (tick i)=2 := by
    rw [thirdBranchAtPhase (tick i) ⟨40,by omega⟩ hn,thirdBranchColumnAt]
    have hh := (thirdBranchHeads ⟨9,by omega⟩).2.2.2
    change digitAt (run periodicDonor (40%8)) (place (40/8+1) (40%8))=2 at hh
    simpa only [donorColumn,CompactDonorBranchPatch.at80,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hh
  have hz:=column1_at39 i h
  have hw : donorColumn 1 (tick i)=0 := by
    have hh := thirdBranchOneWindow (tick i) (⟨0,by omega⟩ : Fin 11)
      (by change phase80 (tick i)=40+0; omega)
    change donorColumn 1 (tick i)=0 at hh
    exact hh
  have h4 : i.val%4=3 := by dsimp only [phase80] at h; omega
  have h0 : Step 3 ⟨1,1,0⟩ 10 2 (donorProfile 1 i) := by
    have hh := (thirdBranchPhase i.val _ _ _ _).mp (donor_column_link 0 (by omega) i)
    simpa only [h4,hp,hx,hy] using hh
  have h1 : Step 3 (donorProfile 1 i) 9 0 (donorProfile 2 i) := by
    have hh := (thirdBranchPhase i.val _ _ _ _).mp (donor_column_link 1 (by omega) i)
    simpa only [h4,hz,hw] using hh
  exact port39_forced (donorProfile 1 i) (donorProfile 2 i) h0 h1
    (donor_profile_valid 2 i).2.1

private theorem retarget_step : ∀ b : Fin 2,
    Step 0 ⟨0,b.val,3-b.val⟩ (3+9*b.val) 8 ⟨b.val,1-b.val,4+2*b.val⟩ := by
  unfold Step Valid Legal Emit W20Spatial.Bind
  decide +kernel

private theorem retargeted_link (B : Branches) :
    Link (middleProfile B) (secondColumn B) (retargetedProfile B) := by
  intro i
  by_cases h48 : phase80 i=48
  · have hn49 : phase80 (tick i)=49 := by have hh:=thirdBranchTick i; omega
    have hy : donorColumn 1 (tick i)=8 := by
      have hh := thirdBranchOneWindow (tick i) (⟨9,by omega⟩ : Fin 11)
        (by change phase80 (tick i)=40+9; omega)
      change donorColumn 1 (tick i)=8 at hh
      exact hh
    have h4 : i.val%4=0 := by dsimp only [phase80] at h48; omega
    apply (thirdBranchPhase i.val _ _ _ _).mpr
    simpa [middleProfile,secondColumn,retargetedProfile,h48,hn49,hy,h4] using
      retarget_step (B (epoch80 i))
  simpa only [retargetedProfile,h48,ite_false] using
    (donor_two_column_branch B).2.1 i

private theorem source_window (B : Branches) (i : Time) (r : Fin 10)
    (h : phase80 i=39+r.val) :
    retargetedProfile B i=sourceWindow (B (epoch80 i)) r.val := by
  by_cases hr0 : r.val=0
  · have hs:=port2_at39 i (by omega)
    simp [retargetedProfile,innerProfile,sourceWindow,h,hr0,hs]
  have hr : r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 ∨
    r.val=6 ∨ r.val=7 ∨ r.val=8 ∨ r.val=9 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr|hr
  all_goals simp [retargetedProfile,innerProfile,sourceWindow,h,hr]

private theorem coefficient_window (B : Branches) (i : Time) (r : Fin 11)
    (h : phase80 i=39+r.val) :
    thirdColumn B i=coefficientWindow (B (epoch80 i)) r.val := by
  by_cases hr0 : r.val=0
  · have hs:=column2_at39 i (by omega)
    simp [thirdColumn,coefficientWindow,h,hr0,hs]
  by_cases hr10 : r.val=10
  · have hs:=column2_at49 i (by omega)
    simp [thirdColumn,coefficientWindow,h,hr10,hs]
  have hr : r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 ∨
    r.val=6 ∨ r.val=7 ∨ r.val=8 ∨ r.val=9 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr|hr
  all_goals simp [thirdColumn,coefficientWindow,h,hr]

private theorem target_window (B : Branches) (i : Time) (r : Fin 10)
    (h : phase80 i=39+r.val) :
    thirdProfile B i=targetWindow (B (epoch80 i)) r.val := by
  have hr : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 ∨
    r.val=6 ∨ r.val=7 ∨ r.val=8 ∨ r.val=9 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr
  all_goals simp [thirdProfile,targetWindow,h,hr]

private theorem third_steps : ∀ b : Fin 2, ∀ r : Fin 10,
    Step (39+r.val) (sourceWindow b r.val) (coefficientWindow b r.val)
      (coefficientWindow b (r.val+1)) (targetWindow b r.val) := by
  unfold Step Valid Legal Emit W20Spatial.Bind
  decide +kernel

private theorem target_valid_table : ∀ b : Fin 2, ∀ r : Fin 10,
    Valid (39+r.val) (targetWindow b r.val) := by
  unfold Valid Legal
  decide +kernel

private theorem third_link (B : Branches) :
    Link (retargetedProfile B) (thirdColumn B) (thirdProfile B) := by
  intro i
  have hi80 : phase80 i<80 := by unfold phase80; omega
  have hn:=thirdBranchTick i
  by_cases hw : 39≤phase80 i ∧ phase80 i≤48
  · let r : Fin 10 := ⟨phase80 i-39,by omega⟩
    have hr : phase80 i=39+r.val := by dsimp only [r]; omega
    have hn' : phase80 (tick i)=39+(r.val+1) := by omega
    have he:=thirdBranchEpoch i (by omega)
    have h4 : i.val%4=(39+r.val)%4 := by
      dsimp only [phase80] at hr
      omega
    have hp:=source_window B i r hr
    have hx:=coefficient_window B i ⟨r.val,by omega⟩ hr
    have hy:=coefficient_window B (tick i) ⟨r.val+1,by omega⟩ hn'
    have hq:=target_window B i r hr
    rw [he] at hy
    apply (thirdBranchPhase i.val _ _ _ _).mpr
    have hs := (thirdBranchPhase (39+r.val) _ _ _ _).mp (third_steps (B (epoch80 i)) r)
    simpa only [h4,hp,hx,hy,hq] using hs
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
  have hn40 : phase80 (tick i)≠40 := by omega
  have hn41 : phase80 (tick i)≠41 := by omega
  have hn42 : phase80 (tick i)≠42 := by omega
  have hn43 : phase80 (tick i)≠43 := by omega
  have hn44 : phase80 (tick i)≠44 := by omega
  have hn45 : phase80 (tick i)≠45 := by omega
  have hn46 : phase80 (tick i)≠46 := by omega
  have hn47 : phase80 (tick i)≠47 := by omega
  have hn48 : phase80 (tick i)≠48 := by omega
  simpa only [retargetedProfile,innerProfile,thirdColumn,thirdProfile,
    h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,
    hn40,hn41,hn42,hn43,hn44,hn45,hn46,hn47,hn48,ite_false] using
    donor_column_link 2 (by omega) i

private theorem third_valid (B : Branches) :
    ∀ i : Time, Valid i.val (thirdProfile B i) := by
  intro i
  by_cases hw : 39≤phase80 i ∧ phase80 i≤48
  · let r : Fin 10 := ⟨phase80 i-39,by omega⟩
    have hr : phase80 i=39+r.val := by dsimp only [r]; omega
    have h4 : i.val%4=(39+r.val)%4 := by
      dsimp only [phase80] at hr
      omega
    rw [target_window B i r hr]
    exact (thirdBranchValidPhase i.val (39+r.val) _ h4).mpr
      (target_valid_table (B (epoch80 i)) r)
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
  simpa only [thirdProfile,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,ite_false] using
    donor_profile_valid 3 i

/-- Three SAME original Links. The first and second coefficient columns
are exactly those of the frozen two-column construction. -/
theorem donor_three_column_branch (B : Branches) :
    Link (donorProfile 0) (firstColumn B) (middleProfile B) ∧
    Link (middleProfile B) (secondColumn B) (retargetedProfile B) ∧
    Link (retargetedProfile B) (thirdColumn B) (thirdProfile B) ∧
    (∀ i : Time, Valid i.val (middleProfile B i)) ∧
    (∀ i : Time, Valid i.val (retargetedProfile B i)) ∧
    (∀ i : Time, Valid i.val (thirdProfile B i)) := by
  refine ⟨(donor_two_column_branch B).1,retargeted_link B,third_link B,?_,?_,third_valid B⟩
  · intro i
    exact (retargeted_link B i).1
  · intro i
    exact (third_link B i).1

/-- The new inner interface changes high and delay together; it is not
identified with the previous frozen final profile. -/
theorem donor_third_branch_readout (B : Branches) (j : Fin 3) :
    retargetedProfile B (CompactDonorBranchPatch.at80 j 48)=
      (⟨(B j).val,1-(B j).val,4+2*(B j).val⟩ : Port) ∧
    thirdColumn B (CompactDonorBranchPatch.at80 j 48)=14-9*(B j).val ∧
    thirdProfile B (CompactDonorBranchPatch.at80 j 48)=
      (⟨1-(B j).val,0,4-(B j).val⟩ : Port) := by
  have h48 : phase80 (CompactDonorBranchPatch.at80 j 48)=48 := by
    change (80*j.val+48)%80=48
    omega
  have e48 : epoch80 (CompactDonorBranchPatch.at80 j 48)=j := by
    apply Fin.ext
    change (80*j.val+48)/80=j.val
    omega
  simp [retargetedProfile,thirdColumn,thirdProfile,h48,e48]

#print axioms donor_three_column_branch
#print axioms donor_third_branch_readout
end Rec0Rotation.CompactDonorThirdBranchPatch
