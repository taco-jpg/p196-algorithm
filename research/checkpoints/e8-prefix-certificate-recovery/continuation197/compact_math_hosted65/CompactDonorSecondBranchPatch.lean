import CompactDonorColumn
import CompactDonorGeometry
import Lean.PrivateName

/-! An explicit second-column continuation of the donor's time45 branch.
The three eighty-time branch bits remain independent. The middle port at
time48 changes BOTH its high carry and delay. The two original Links retain
the same actual columns, all full ports, and the time239-to0 edge.
This constructs an exterior segment, not a finite terminal cap. -/
namespace Rec0Rotation.CompactDonorSecondBranchPatch
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Branches := Fin 3 → Fin 2

def phase80 (i : Time) : Nat := i.val%80
def epoch80 (i : Time) : Fin 3 := ⟨i.val/80,by omega⟩

def firstColumn (B : Branches) : Column := fun i =>
  if phase80 i=45 then 4+5*(B (epoch80 i)).val else donorColumn 0 i

def middleProfile (B : Branches) : Profile := fun i =>
  if phase80 i=44 then ⟨0,0,1+5*(B (epoch80 i)).val⟩
  else if phase80 i=45 then ⟨(B (epoch80 i)).val,0,0⟩
  else if phase80 i=48 then ⟨0,(B (epoch80 i)).val,3-(B (epoch80 i)).val⟩
  else donorProfile 1 i

def secondColumn (B : Branches) : Column := fun i =>
  if phase80 i=41 then 7+(B (epoch80 i)).val
  else if phase80 i=42 then 15+2*(B (epoch80 i)).val
  else if phase80 i=43 then 10+2*(B (epoch80 i)).val
  else if phase80 i=44 then 1+5*(B (epoch80 i)).val
  else if phase80 i=45 then 5+2*(B (epoch80 i)).val
  else if phase80 i=46 then 11+4*(B (epoch80 i)).val
  else if phase80 i=47 then 1+4*(B (epoch80 i)).val
  else if phase80 i=48 then 3+9*(B (epoch80 i)).val
  else donorColumn 1 i

def innerProfile (B : Branches) : Profile := fun i =>
  if phase80 i=40 then ⟨0,0,7+(B (epoch80 i)).val⟩
  else if phase80 i=41 then ⟨0,1,0⟩
  else if phase80 i=42 then ⟨1,0,5+2*(B (epoch80 i)).val⟩
  else if phase80 i=43 then ⟨1,(B (epoch80 i)).val,0⟩
  else if phase80 i=44 then ⟨0,1,3-3*(B (epoch80 i)).val⟩
  else if phase80 i=45 then ⟨0,1-(B (epoch80 i)).val,0⟩
  else if phase80 i=46 then ⟨1,0,1+4*(B (epoch80 i)).val⟩
  else if phase80 i=47 then ⟨0,(B (epoch80 i)).val,0⟩
  else if phase80 i=48 then ⟨(B (epoch80 i)).val,1,4+(B (epoch80 i)).val⟩
  else donorProfile 2 i

macro "secondBranchPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "secondBranchPeriodic" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.donor_port_periodic))
macro "secondBranchHeads" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.heads_all))
macro "secondBranchPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.ports_all))
macro "secondBranchPort44" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_44))
macro "secondBranchPort48" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_48))
macro "secondBranchWindow44" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.forty_four_steps))

private def zeroCoefficient : Nat → Nat
  | 0 => 2 | 1 => 2 | 2 => 4 | 3 => 11 | 4 => 3 | 5 => 4
  | 6 => 9 | 7 => 13 | 8 => 7 | 9 => 10 | _ => 0

private def oneCoefficient : Nat → Nat
  | 0 => 0 | 1 => 7 | 2 => 15 | 3 => 10 | 4 => 1 | 5 => 5
  | 6 => 11 | 7 => 1 | 8 => 3 | 9 => 8 | _ => 17

private def zeroPort : Nat → Port
  | 0 => ⟨0,0,2⟩ | 1 => ⟨0,0,0⟩ | 2 => ⟨0,0,7⟩
  | 3 => ⟨0,1,0⟩ | 4 => ⟨1,0,4⟩ | 5 => ⟨1,0,0⟩
  | 6 => ⟨0,1,4⟩ | 7 => ⟨1,1,0⟩ | 8 => ⟨0,0,7⟩
  | _ => ⟨0,1,0⟩

private def onePort : Nat → Port
  | 0 => ⟨0,0,0⟩ | 1 => ⟨0,0,0⟩ | 2 => ⟨0,1,5⟩
  | 3 => ⟨1,1,0⟩ | 4 => ⟨0,0,1⟩ | 5 => ⟨0,0,0⟩
  | 6 => ⟨0,1,0⟩ | 7 => ⟨1,0,0⟩ | 8 => ⟨0,0,3⟩
  | _ => ⟨1,0,0⟩

private def middleWindow (b : Fin 2) (r : Nat) : Port :=
  if r=4 then ⟨0,0,1+5*b.val⟩
  else if r=5 then ⟨b.val,0,0⟩
  else if r=8 then ⟨0,b.val,3-b.val⟩
  else onePort r

private def secondWindow (b : Fin 2) : Nat → Nat
  | 0 => 0 | 1 => 7+b.val | 2 => 15+2*b.val | 3 => 10+2*b.val
  | 4 => 1+5*b.val | 5 => 5+2*b.val | 6 => 11+4*b.val
  | 7 => 1+4*b.val | 8 => 3+9*b.val | _ => 8

private def innerWindow (b : Fin 2) : Nat → Port
  | 0 => ⟨0,0,7+b.val⟩ | 1 => ⟨0,1,0⟩
  | 2 => ⟨1,0,5+2*b.val⟩ | 3 => ⟨1,b.val,0⟩
  | 4 => ⟨0,1,3-3*b.val⟩ | 5 => ⟨0,1-b.val,0⟩
  | 6 => ⟨1,0,1+4*b.val⟩ | 7 => ⟨0,b.val,0⟩
  | _ => ⟨b.val,1,4+b.val⟩

private theorem phase_tick (i : Time) :
    phase80 (tick i)=(phase80 i+1)%80 := by
  dsimp only [phase80,tick]
  omega

private theorem epoch_tick (i : Time) (h : phase80 i<79) :
    epoch80 (tick i)=epoch80 i := by
  apply Fin.ext
  dsimp only [epoch80,phase80,tick] at *
  omega

private theorem at_phase (i : Time) (r : Fin 80) (h : phase80 i=r.val) :
    i=CompactDonorBranchPatch.at80 (epoch80 i) r := by
  apply Fin.ext
  dsimp only [phase80,epoch80,CompactDonorBranchPatch.at80] at *
  omega

private theorem profile_at (u : Nat) (j : Fin 3) (r : Fin 80) :
    donorProfile u (CompactDonorBranchPatch.at80 j r)=donorPort u r.val := by
  exact secondBranchPeriodic u j.val r.val

private theorem column_at (u : Nat) (j : Fin 3) (r : Fin 80) :
    donorColumn u (CompactDonorBranchPatch.at80 j r)=
      donorColumn u (CompactDonorBranchPatch.at80 0 r) := by
  have h8 : (80*j.val+r.val)%8=r.val%8 := by omega
  have hp : place ((80*j.val+r.val)/8+1) ((80*j.val+r.val)%8)=
      place (r.val/8+1) (r.val%8) := by
    unfold place offset
    omega
  rw [h8] at hp
  simp only [donorColumn,CompactDonorBranchPatch.at80,h8,hp,
    show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add]

private theorem column_lattice (u : Nat) (hu : u≤1) (i : Time) :
    donorColumn u i =
      digitAt (rp (tile (phaseIter 0 (i.val%8))) 4)
        (place (i.val/8+1) (i.val%8)+u) := by
  have hlen : (rp (tile (phaseIter 0 (i.val%8))) 4).length=80 := by
    simp only [length_rp,(phase_bounds (phaseIter 0 (i.val%8))).2.1]
  have hp : place (i.val/8+1) (i.val%8)+u<
      (rp (tile (phaseIter 0 (i.val%8))) 4).length := by
    rw [hlen]
    unfold place offset
    omega
  unfold donorColumn
  rw [CompactDonorGeometry.periodicDonor_phase_factorization (i.val%8) (by omega)]
  simpa only [List.append_assoc] using
    (digitAt_append hp (run [] (i.val%8) ++
      rp (tile (phaseIter 0 (i.val%8))).reverse 4))

private theorem zero_columns (r : Fin 11) :
    donorColumn 0 (CompactDonorBranchPatch.at80 0 ⟨40+r.val,by omega⟩)=
      zeroCoefficient r.val := by
  rcases r with ⟨r,hr⟩
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨
    r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hs := (secondBranchHeads ⟨9,by omega⟩).2.2.2
    change digitAt (run periodicDonor (40%8)) (place (40/8+1) (40%8))=2 at hs
    simpa only [donorColumn,CompactDonorBranchPatch.at80,zeroCoefficient,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hs
  · have hs := (secondBranchHeads ⟨10,by omega⟩).1
    change digitAt (run periodicDonor (41%8)) (place (41/8+1) (41%8))=2 at hs
    simpa only [donorColumn,CompactDonorBranchPatch.at80,zeroCoefficient,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hs
  · have hs := (secondBranchHeads ⟨10,by omega⟩).2.1
    change digitAt (run periodicDonor (42%8)) (place (42/8+1) (42%8))=4 at hs
    simpa only [donorColumn,CompactDonorBranchPatch.at80,zeroCoefficient,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hs
  · have hs := (secondBranchHeads ⟨10,by omega⟩).2.2.1
    change digitAt (run periodicDonor (43%8)) (place (43/8+1) (43%8))=11 at hs
    simpa only [donorColumn,CompactDonorBranchPatch.at80,zeroCoefficient,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hs
  · have hs := (secondBranchHeads ⟨10,by omega⟩).2.2.2
    change digitAt (run periodicDonor (44%8)) (place (44/8+1) (44%8))=3 at hs
    simpa only [donorColumn,CompactDonorBranchPatch.at80,zeroCoefficient,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hs
  · have hs := (secondBranchHeads ⟨11,by omega⟩).1
    change digitAt (run periodicDonor (45%8)) (place (45/8+1) (45%8))=4 at hs
    simpa only [donorColumn,CompactDonorBranchPatch.at80,zeroCoefficient,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hs
  · have hs := (secondBranchHeads ⟨11,by omega⟩).2.1
    change digitAt (run periodicDonor (46%8)) (place (46/8+1) (46%8))=9 at hs
    simpa only [donorColumn,CompactDonorBranchPatch.at80,zeroCoefficient,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hs
  · have hs := (secondBranchHeads ⟨11,by omega⟩).2.2.1
    change digitAt (run periodicDonor (47%8)) (place (47/8+1) (47%8))=13 at hs
    simpa only [donorColumn,CompactDonorBranchPatch.at80,zeroCoefficient,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hs
  · have hs := (secondBranchHeads ⟨11,by omega⟩).2.2.2
    change digitAt (run periodicDonor (48%8)) (place (48/8+1) (48%8))=7 at hs
    simpa only [donorColumn,CompactDonorBranchPatch.at80,zeroCoefficient,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hs
  · have hs := (secondBranchHeads ⟨12,by omega⟩).1
    change digitAt (run periodicDonor (49%8)) (place (49/8+1) (49%8))=10 at hs
    simpa only [donorColumn,CompactDonorBranchPatch.at80,zeroCoefficient,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hs
  · have hs := (secondBranchHeads ⟨12,by omega⟩).2.1
    change digitAt (run periodicDonor (50%8)) (place (50/8+1) (50%8))=0 at hs
    simpa only [donorColumn,CompactDonorBranchPatch.at80,zeroCoefficient,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hs

private theorem one_columns (r : Fin 11) :
    donorColumn 1 (CompactDonorBranchPatch.at80 0 ⟨40+r.val,by omega⟩)=
      oneCoefficient r.val := by
  rw [column_lattice 1 (by omega)]
  have h : ∀ s : Fin 11,
      digitAt (rp (tile (phaseIter 0 ((40+s.val)%8))) 4)
        (place ((40+s.val)/8+1) ((40+s.val)%8)+1)=oneCoefficient s.val := by
    decide +kernel
  simpa only [CompactDonorBranchPatch.at80,show (0 : Fin 3).val=0 from rfl,
    Nat.mul_zero,Nat.zero_add] using h r

private theorem zero_ports (r : Fin 10) :
    donorPort 0 (40+r.val)=zeroPort r.val := by
  have h40 : donorPort 0 40=(⟨0,0,2⟩ : Port) := by decide +kernel
  rcases r with ⟨r,hr⟩
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨
    r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h40
  · exact (secondBranchPorts ⟨10,by omega⟩).1
  · exact (secondBranchPorts ⟨10,by omega⟩).2.1
  · exact (secondBranchPorts ⟨10,by omega⟩).2.2
  · exact secondBranchPort44
  · exact (secondBranchPorts ⟨11,by omega⟩).1
  · exact (secondBranchPorts ⟨11,by omega⟩).2.1
  · exact (secondBranchPorts ⟨11,by omega⟩).2.2
  · exact secondBranchPort48
  · exact (secondBranchPorts ⟨12,by omega⟩).1

private theorem zero_column_window (i : Time) (r : Fin 11)
    (h : phase80 i=40+r.val) : donorColumn 0 i=zeroCoefficient r.val := by
  rw [at_phase i ⟨40+r.val,by omega⟩ h,column_at]
  exact zero_columns r

private theorem one_column_window (i : Time) (r : Fin 11)
    (h : phase80 i=40+r.val) : donorColumn 1 i=oneCoefficient r.val := by
  rw [at_phase i ⟨40+r.val,by omega⟩ h,column_at]
  exact one_columns r

private theorem zero_port_window (i : Time) (r : Fin 10)
    (h : phase80 i=40+r.val) : donorProfile 0 i=zeroPort r.val := by
  rw [at_phase i ⟨40+r.val,by omega⟩ h,profile_at]
  exact zero_ports r

private theorem middle_forced (r : Fin 10) (m : Port) (qh : Nat)
    (h : Step r.val (zeroPort r.val) (zeroCoefficient r.val)
      (zeroCoefficient (r.val+1)) m)
    (hm : Valid r.val m) (hq : qh≤1)
    (hc : (oneCoefficient r.val+qh)/10=m.hi) :
    m=onePort r.val := by
  rcases m with ⟨ml,mh,md⟩
  have hr : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨
    r.val=5 ∨ r.val=6 ∨ r.val=7 ∨ r.val=8 ∨ r.val=9 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr
  all_goals
    simp [zeroPort,zeroCoefficient,oneCoefficient,onePort,hr,
      Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,Port.mk.injEq] at h hm hc ⊢
  all_goals refine ⟨?_,?_,?_⟩ <;> omega

private theorem valid_phase (t s : Nat) (p : Port) (h : t%4=s%4) :
    Valid t p ↔ Valid s p := by
  have h2 : t%2=s%2 := by omega
  simp only [Valid,Legal,clock,h2]

private theorem middle_stock_window (i : Time) (r : Fin 10)
    (h : phase80 i=40+r.val) : donorProfile 1 i=onePort r.val := by
  have hn : phase80 (tick i)=40+(r.val+1) := by
    have hh:=phase_tick i
    omega
  have h4 : i.val%4=r.val%4 := by
    dsimp only [phase80] at h
    omega
  have hp:=zero_port_window i r h
  have hx:=zero_column_window i ⟨r.val,by omega⟩ h
  have hy:=zero_column_window (tick i) ⟨r.val+1,by omega⟩ hn
  have hz:=one_column_window i ⟨r.val,by omega⟩ h
  have ho:=donor_column_link 0 (by omega) i
  have hi:=donor_column_link 1 (by omega) i
  have hq:=(donor_profile_valid 2 i).2.1
  have hs : Step r.val (zeroPort r.val) (zeroCoefficient r.val)
      (zeroCoefficient (r.val+1)) (donorProfile 1 i) := by
    apply (secondBranchPhase r.val _ _ _ _).mpr
    have hh := (secondBranchPhase i.val _ _ _ _).mp ho
    simpa only [h4,hp,hx,hy] using hh
  have hm : Valid r.val (donorProfile 1 i) :=
    (valid_phase i.val r.val _ h4).mp hi.1
  have hc : (oneCoefficient r.val+(donorProfile 2 i).hi)/10=
      (donorProfile 1 i).hi := by
    simpa only [hz] using hi.2.2.2.2.1
  exact middle_forced r (donorProfile 1 i) (donorProfile 2 i).hi hs hm hq hc

private theorem middle_window (B : Branches) (i : Time) (r : Fin 10)
    (h : phase80 i=40+r.val) :
    middleProfile B i=middleWindow (B (epoch80 i)) r.val := by
  have hs:=middle_stock_window i r h
  have hr : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨
    r.val=5 ∨ r.val=6 ∨ r.val=7 ∨ r.val=8 ∨ r.val=9 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr
  all_goals simp [middleProfile,middleWindow,h,hr,hs]

private theorem second_window (B : Branches) (i : Time) (r : Fin 10)
    (h : phase80 i=40+r.val) :
    secondColumn B i=secondWindow (B (epoch80 i)) r.val := by
  have hs:=one_column_window i ⟨r.val,by omega⟩ h
  have hr : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨
    r.val=5 ∨ r.val=6 ∨ r.val=7 ∨ r.val=8 ∨ r.val=9 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr
  all_goals simp [secondColumn,secondWindow,oneCoefficient,h,hr,hs]

private theorem inner_window (B : Branches) (i : Time) (r : Fin 9)
    (h : phase80 i=40+r.val) :
    innerProfile B i=innerWindow (B (epoch80 i)) r.val := by
  have hr : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨
    r.val=5 ∨ r.val=6 ∨ r.val=7 ∨ r.val=8 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr|hr
  all_goals simp [innerProfile,innerWindow,h,hr]

private theorem new_forty_eight : ∀ b : Fin 2,
    Step 0 ⟨0,0,7⟩ 7 10 ⟨0,b.val,3-b.val⟩ := by
  unfold Step Valid Legal Emit W20Spatial.Bind
  decide +kernel

private theorem second_steps : ∀ b : Fin 2, ∀ r : Fin 9,
    Step r.val (middleWindow b r.val) (secondWindow b r.val)
      (secondWindow b (r.val+1)) (innerWindow b r.val) := by
  unfold Step Valid Legal Emit W20Spatial.Bind
  decide +kernel

private theorem inner_valid_table : ∀ b : Fin 2, ∀ r : Fin 9,
    Valid r.val (innerWindow b r.val) := by
  unfold Valid Legal
  decide +kernel

private theorem first_link (B : Branches) :
    Link (donorProfile 0) (firstColumn B) (middleProfile B) := by
  intro i
  have hi80 : phase80 i<80 := by unfold phase80; omega
  have hn:=phase_tick i
  by_cases h44 : phase80 i=44
  · have hn45 : phase80 (tick i)=45 := by omega
    have he:=epoch_tick i (by omega)
    have hp : donorProfile 0 i=(⟨1,0,4⟩ : Port) := by
      simpa only [zeroPort] using
        zero_port_window i (⟨4,by omega⟩ : Fin 10)
          (by change phase80 i=40+4; omega)
    have hx : donorColumn 0 i=3 := by
      simpa only [zeroCoefficient] using
        zero_column_window i (⟨4,by omega⟩ : Fin 11)
          (by change phase80 i=40+4; omega)
    have h4 : i.val%4=0 := by dsimp only [phase80] at h44; omega
    apply (secondBranchPhase i.val _ _ _ _).mpr
    have hs := (secondBranchWindow44 (B (epoch80 i)) 0).1
    simpa [firstColumn,middleProfile,h44,hn45,he,hp,hx,h4] using hs
  by_cases h45 : phase80 i=45
  · have hn46 : phase80 (tick i)=46 := by omega
    have hp : donorProfile 0 i=(⟨1,0,0⟩ : Port) := by
      simpa only [zeroPort] using
        zero_port_window i (⟨5,by omega⟩ : Fin 10)
          (by change phase80 i=40+5; omega)
    have hy : donorColumn 0 (tick i)=9 := by
      simpa only [zeroCoefficient] using
        zero_column_window (tick i) (⟨6,by omega⟩ : Fin 11)
          (by change phase80 (tick i)=40+6; omega)
    have h4 : i.val%4=1 := by dsimp only [phase80] at h45; omega
    apply (secondBranchPhase i.val _ _ _ _).mpr
    have hs := (secondBranchWindow44 (B (epoch80 i)) 0).2
    simpa [firstColumn,middleProfile,h45,hn46,hp,hy,h4] using hs
  by_cases h48 : phase80 i=48
  · have hn49 : phase80 (tick i)=49 := by omega
    have hp : donorProfile 0 i=(⟨0,0,7⟩ : Port) := by
      simpa only [zeroPort] using
        zero_port_window i (⟨8,by omega⟩ : Fin 10)
          (by change phase80 i=40+8; omega)
    have hx : donorColumn 0 i=7 := by
      simpa only [zeroCoefficient] using
        zero_column_window i (⟨8,by omega⟩ : Fin 11)
          (by change phase80 i=40+8; omega)
    have hy : donorColumn 0 (tick i)=10 := by
      simpa only [zeroCoefficient] using
        zero_column_window (tick i) (⟨9,by omega⟩ : Fin 11)
          (by change phase80 (tick i)=40+9; omega)
    have h4 : i.val%4=0 := by dsimp only [phase80] at h48; omega
    apply (secondBranchPhase i.val _ _ _ _).mpr
    simpa [firstColumn,middleProfile,h48,hn49,hp,hx,hy,h4] using
      new_forty_eight (B (epoch80 i))
  have hn45 : phase80 (tick i)≠45 := by omega
  simpa only [firstColumn,middleProfile,h44,h45,h48,hn45,ite_false] using
    donor_column_link 0 (by omega) i

private theorem second_link (B : Branches) :
    Link (middleProfile B) (secondColumn B) (innerProfile B) := by
  intro i
  have hi80 : phase80 i<80 := by unfold phase80; omega
  have hn:=phase_tick i
  by_cases hw : 40≤phase80 i ∧ phase80 i≤48
  · let r : Fin 9 := ⟨phase80 i-40,by omega⟩
    have hr : phase80 i=40+r.val := by dsimp only [r]; omega
    have hn' : phase80 (tick i)=40+(r.val+1) := by omega
    have he:=epoch_tick i (by omega)
    have h4 : i.val%4=r.val%4 := by
      dsimp only [phase80] at hr
      omega
    have hm:=middle_window B i ⟨r.val,by omega⟩ hr
    have hx:=second_window B i ⟨r.val,by omega⟩ hr
    have hy:=second_window B (tick i) ⟨r.val+1,by omega⟩ hn'
    have hq:=inner_window B i r hr
    rw [he] at hy
    apply (secondBranchPhase i.val _ _ _ _).mpr
    have hs := (secondBranchPhase r.val _ _ _ _).mp (second_steps (B (epoch80 i)) r)
    simpa only [h4,hm,hx,hy,hq] using hs
  have h40 : phase80 i≠40 := by omega
  have h41 : phase80 i≠41 := by omega
  have h42 : phase80 i≠42 := by omega
  have h43 : phase80 i≠43 := by omega
  have h44 : phase80 i≠44 := by omega
  have h45 : phase80 i≠45 := by omega
  have h46 : phase80 i≠46 := by omega
  have h47 : phase80 i≠47 := by omega
  have h48 : phase80 i≠48 := by omega
  have hn41 : phase80 (tick i)≠41 := by omega
  have hn42 : phase80 (tick i)≠42 := by omega
  have hn43 : phase80 (tick i)≠43 := by omega
  have hn44 : phase80 (tick i)≠44 := by omega
  have hn45 : phase80 (tick i)≠45 := by omega
  have hn46 : phase80 (tick i)≠46 := by omega
  have hn47 : phase80 (tick i)≠47 := by omega
  have hn48 : phase80 (tick i)≠48 := by omega
  simpa only [middleProfile,secondColumn,innerProfile,
    h40,h41,h42,h43,h44,h45,h46,h47,h48,
    hn41,hn42,hn43,hn44,hn45,hn46,hn47,hn48,ite_false] using
    donor_column_link 1 (by omega) i

private theorem inner_valid (B : Branches) :
    ∀ i : Time, Valid i.val (innerProfile B i) := by
  intro i
  by_cases hw : 40≤phase80 i ∧ phase80 i≤48
  · let r : Fin 9 := ⟨phase80 i-40,by omega⟩
    have hr : phase80 i=40+r.val := by dsimp only [r]; omega
    have h4 : i.val%4=r.val%4 := by
      dsimp only [phase80] at hr
      omega
    rw [inner_window B i r hr]
    exact (valid_phase i.val r.val _ h4).mpr (inner_valid_table (B (epoch80 i)) r)
  have h40 : phase80 i≠40 := by omega
  have h41 : phase80 i≠41 := by omega
  have h42 : phase80 i≠42 := by omega
  have h43 : phase80 i≠43 := by omega
  have h44 : phase80 i≠44 := by omega
  have h45 : phase80 i≠45 := by omega
  have h46 : phase80 i≠46 := by omega
  have h47 : phase80 i≠47 := by omega
  have h48 : phase80 i≠48 := by omega
  simpa only [innerProfile,h40,h41,h42,h43,h44,h45,h46,h47,h48,ite_false] using
    donor_profile_valid 2 i

/-- Two actual original Links for every choice of the three epoch bits.
The displayed middle port at48 is part of the SAME shared profile. -/
theorem donor_two_column_branch (B : Branches) :
    Link (donorProfile 0) (firstColumn B) (middleProfile B) ∧
    Link (middleProfile B) (secondColumn B) (innerProfile B) ∧
    (∀ i : Time, Valid i.val (middleProfile B i)) ∧
    (∀ i : Time, Valid i.val (innerProfile B i)) := by
  refine ⟨first_link B,second_link B,?_,inner_valid B⟩
  intro i
  exact (second_link B i).1

/-- Explicit branch readout: the high carry changes with the delay and
the second actual coefficient, rather than being fixed to donor stock. -/
theorem donor_branch_readout (B : Branches) (j : Fin 3) :
    firstColumn B (CompactDonorBranchPatch.at80 j 45)=4+5*(B j).val ∧
    middleProfile B (CompactDonorBranchPatch.at80 j 48)=
      (⟨0,(B j).val,3-(B j).val⟩ : Port) ∧
    secondColumn B (CompactDonorBranchPatch.at80 j 48)=3+9*(B j).val ∧
    innerProfile B (CompactDonorBranchPatch.at80 j 48)=
      (⟨(B j).val,1,4+(B j).val⟩ : Port) := by
  have h45 : phase80 (CompactDonorBranchPatch.at80 j 45)=45 := by
    dsimp only [phase80,CompactDonorBranchPatch.at80]
    omega
  have h48 : phase80 (CompactDonorBranchPatch.at80 j 48)=48 := by
    dsimp only [phase80,CompactDonorBranchPatch.at80]
    omega
  have e45 : epoch80 (CompactDonorBranchPatch.at80 j 45)=j := by
    apply Fin.ext
    dsimp only [epoch80,CompactDonorBranchPatch.at80]
    omega
  have e48 : epoch80 (CompactDonorBranchPatch.at80 j 48)=j := by
    apply Fin.ext
    dsimp only [epoch80,CompactDonorBranchPatch.at80]
    omega
  simp [firstColumn,middleProfile,secondColumn,innerProfile,h45,h48,e45,e48]

#print axioms donor_two_column_branch
#print axioms donor_branch_readout
end Rec0Rotation.CompactDonorSecondBranchPatch
