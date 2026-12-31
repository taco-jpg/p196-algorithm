import CompactDonorBOneActualWindow
import Lean.PrivateName

/-! The SAME actual first/second Links at phases49 through52.
The B=1 consequence retains both new high-carry fields. Spatial supplied
the initial paper seam formulas; the complete Lean proof below derives
them from the unchanged Steps and joins the previously explicit48 exit. -/
namespace Rec0Rotation.CompactDonorSecondSeam4952
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorBOneActualWindow
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "seamPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.port_eq))
macro "seamFirstCoefficient" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.first_coefficient))
macro "seamLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.link_at))
macro "seamDonorPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.ports_all))

private theorem local_seam
    (s50 s52 p49 p50 p51 p52 q49 q50 q51 q52 : Port)
    (x49 x50 x51 x52 x53 : Nat)
    (f49 : Step 1 (⟨0,1,0⟩ : Port) 10 0 p49)
    (f50 : Step 2 s50 0 6 p50)
    (f51 : Step 3 (⟨1,0,0⟩ : Port) 6 13 p51)
    (f52 : Step 0 s52 13 12 p52)
    (h49 : Step 1 p49 x49 x50 q49)
    (h50 : Step 2 p50 x50 x51 q50)
    (h51 : Step 3 p51 x51 x52 q51)
    (h52 : Step 0 p52 x52 x53 q52)
    (v49 : q49.hi≤1) (v50 : q50.hi≤1)
    (v51 : q51.hi≤1) (v52 : q52.hi≤1) :
    p49=(⟨1,0,0⟩ : Port) ∧ p50.lo=0 ∧ p50.delay=p50.hi ∧
    p51=(⟨0,0,0⟩ : Port) ∧ p52.lo=1 ∧ p52.delay+p52.hi=9 ∧
    x49=1+2*p52.hi+5*p50.hi ∧
    x50=4+4*p52.hi+9*p50.hi ∧
    x51=4+4*p52.hi ∧ x52=8+9*p52.hi ∧
    q49=(⟨0,1-p50.hi,0⟩ : Port) ∧
    q51=(⟨0,p52.hi,0⟩ : Port) ∧
    q50.lo=p50.hi ∧ q50.delay+p50.hi=4+4*p52.hi+q50.hi ∧
    q52.lo=p52.hi := by
  have b49:=h49.1.2.1
  have b50:=h50.1.2.1
  have b51:=h51.1.2.1
  have b52:=h52.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f49 f50 f51 f52
  have e49 : p49=(⟨1,0,0⟩ : Port) :=
    seamPortEq p49 1 0 0 (by omega) (by omega) (by omega)
  have l50 : p50.lo=0 := by omega
  have d50 : p50.delay=p50.hi := by omega
  have e51 : p51=(⟨0,0,0⟩ : Port) :=
    seamPortEq p51 0 0 0 (by omega) (by omega) (by omega)
  have l52 : p52.lo=1 := by omega
  have d52 : p52.delay+p52.hi=9 := by omega
  clear f49 f50 f51 f52
  rw [e49] at h49
  rw [e51] at h51
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h49 h50 h51 h52
  have a52 : x52=8+9*p52.hi := by omega
  have a51 : x51=4+4*p52.hi := by
    have cases52 : p52.hi=0 ∨ p52.hi=1 := by omega
    rcases cases52 with h52zero | h52one <;> omega
  have a50 : x50=4+4*p52.hi+9*p50.hi := by omega
  have a49 : x49=1+2*p52.hi+5*p50.hi := by
    have cases50 : p50.hi=0 ∨ p50.hi=1 := by omega
    have cases52 : p52.hi=0 ∨ p52.hi=1 := by omega
    rcases cases50 with h50zero | h50one <;>
      rcases cases52 with h52zero | h52one <;> omega
  have eq49 : q49=(⟨0,1-p50.hi,0⟩ : Port) :=
    seamPortEq q49 0 (1-p50.hi) 0 (by omega) (by omega) (by omega)
  have eq51 : q51=(⟨0,p52.hi,0⟩ : Port) :=
    seamPortEq q51 0 p52.hi 0 (by omega) (by omega) (by omega)
  exact ⟨e49,l50,d50,e51,l52,d52,a49,a50,a51,a52,eq49,eq51,
    by omega,by omega,by omega⟩

private theorem first_values (B : Branches) (j : Epoch) :
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 49)=10 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 50)=0 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 51)=6 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 52)=13 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 53)=12 := by
  have h49 : bWindowHead 49=10 := (bWindowHeads (12 : Fin 20)).1
  have h50 : bWindowHead 50=0 := (bWindowHeads (12 : Fin 20)).2.1
  have h51 : bWindowHead 51=6 := (bWindowHeads (12 : Fin 20)).2.2.1
  have h52 : bWindowHead 52=13 := (bWindowHeads (12 : Fin 20)).2.2.2
  have h53 : bWindowHead 53=12 := (bWindowHeads (13 : Fin 20)).1
  have val49 : (49 : Fin 80).val=49 := rfl
  have val50 : (50 : Fin 80).val=50 := rfl
  have val51 : (51 : Fin 80).val=51 := rfl
  have val52 : (52 : Fin 80).val=52 := rfl
  have val53 : (53 : Fin 80).val=53 := rfl
  simp [seamFirstCoefficient,val49,val50,val51,val52,val53,h49,h50,h51,h52,h53]

private theorem first_ports (j : Epoch) :
    donorProfile 0 (at80 j 49)=(⟨0,1,0⟩ : Port) ∧
    donorProfile 0 (at80 j 51)=(⟨1,0,0⟩ : Port) := by
  have h49 : donorPort 0 49=(⟨0,1,0⟩ : Port) :=
    (seamDonorPorts (12 : Fin 20)).1
  have h51 : donorPort 0 51=(⟨1,0,0⟩ : Port) :=
    (seamDonorPorts (12 : Fin 20)).2.2
  exact ⟨(bWindowDonorAt 0 j 49).trans h49,
    (bWindowDonorAt 0 j 51).trans h51⟩

structure SeamData (p q : Profile) (y : Column) (j : Epoch) : Prop where
  port49 : p (at80 j 49)=(⟨1,0,0⟩ : Port)
  low50 : (p (at80 j 50)).lo=0
  delay50 : (p (at80 j 50)).delay=(p (at80 j 50)).hi
  port51 : p (at80 j 51)=(⟨0,0,0⟩ : Port)
  low52 : (p (at80 j 52)).lo=1
  delay52 : (p (at80 j 52)).delay+(p (at80 j 52)).hi=9
  coefficient49 : y (at80 j 49)=1+2*(p (at80 j 52)).hi+5*(p (at80 j 50)).hi
  coefficient50 : y (at80 j 50)=4+4*(p (at80 j 52)).hi+9*(p (at80 j 50)).hi
  coefficient51 : y (at80 j 51)=4+4*(p (at80 j 52)).hi
  coefficient52 : y (at80 j 52)=8+9*(p (at80 j 52)).hi
  target49 : q (at80 j 49)=(⟨0,1-(p (at80 j 50)).hi,0⟩ : Port)
  target51 : q (at80 j 51)=(⟨0,(p (at80 j 52)).hi,0⟩ : Port)
  targetLow50 : (q (at80 j 50)).lo=(p (at80 j 50)).hi
  targetDelay50 : (q (at80 j 50)).delay+(p (at80 j 50)).hi=
    4+4*(p (at80 j 52)).hi+(q (at80 j 50)).hi
  targetLow52 : (q (at80 j 52)).lo=(p (at80 j 52)).hi

theorem donor_second_seam
    (B : Branches) (p q : Profile) (y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) : SeamData p q y j := by
  rcases first_values B j with ⟨c49,c50,c51,c52,c53⟩
  rcases first_ports j with ⟨s49,s51⟩
  have phase49 : (((49 : Fin 80).val)%4)=1 := by decide +kernel
  have f49 : Step 1 (donorProfile 0 (at80 j 49))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 49))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 50)) (p (at80 j 49)) := by
    simpa only [phase49] using
      (seamLinkAt _ _ _ hfirst j (49 : Fin 80) (50 : Fin 80) (by rfl))
  simp only [c49,c50,s49] at f49
  have g49 : Step 1 (p (at80 j 49)) (y (at80 j 49))
    (y (at80 j 50)) (q (at80 j 49)) := by
    simpa only [phase49] using
      (seamLinkAt _ _ _ hsecond j (49 : Fin 80) (50 : Fin 80) (by rfl))
  have phase50 : (((50 : Fin 80).val)%4)=2 := by decide +kernel
  have f50 : Step 2 (donorProfile 0 (at80 j 50))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 50))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 51)) (p (at80 j 50)) := by
    simpa only [phase50] using
      (seamLinkAt _ _ _ hfirst j (50 : Fin 80) (51 : Fin 80) (by rfl))
  simp only [c50,c51] at f50
  have g50 : Step 2 (p (at80 j 50)) (y (at80 j 50))
    (y (at80 j 51)) (q (at80 j 50)) := by
    simpa only [phase50] using
      (seamLinkAt _ _ _ hsecond j (50 : Fin 80) (51 : Fin 80) (by rfl))
  have phase51 : (((51 : Fin 80).val)%4)=3 := by decide +kernel
  have f51 : Step 3 (donorProfile 0 (at80 j 51))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 51))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 52)) (p (at80 j 51)) := by
    simpa only [phase51] using
      (seamLinkAt _ _ _ hfirst j (51 : Fin 80) (52 : Fin 80) (by rfl))
  simp only [c51,c52,s51] at f51
  have g51 : Step 3 (p (at80 j 51)) (y (at80 j 51))
    (y (at80 j 52)) (q (at80 j 51)) := by
    simpa only [phase51] using
      (seamLinkAt _ _ _ hsecond j (51 : Fin 80) (52 : Fin 80) (by rfl))
  have phase52 : (((52 : Fin 80).val)%4)=0 := by decide +kernel
  have f52 : Step 0 (donorProfile 0 (at80 j 52))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 52))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 53)) (p (at80 j 52)) := by
    simpa only [phase52] using
      (seamLinkAt _ _ _ hfirst j (52 : Fin 80) (53 : Fin 80) (by rfl))
  simp only [c52,c53] at f52
  have g52 : Step 0 (p (at80 j 52)) (y (at80 j 52))
    (y (at80 j 53)) (q (at80 j 52)) := by
    simpa only [phase52] using
      (seamLinkAt _ _ _ hsecond j (52 : Fin 80) (53 : Fin 80) (by rfl))
  obtain ⟨p49,l50,d50,p51,l52,d52,a49,a50,a51,a52,q49,q51,ql50,qd50,ql52⟩ :=
    local_seam (f49 := f49) (f50 := f50) (f51 := f51) (f52 := f52)
      (h49 := g49) (h50 := g50) (h51 := g51) (h52 := g52)
      (v49 := (hq (at80 j 49)).2.1) (v50 := (hq (at80 j 50)).2.1)
      (v51 := (hq (at80 j 51)).2.1) (v52 := (hq (at80 j 52)).2.1)
  exact ⟨p49,l50,d50,p51,l52,d52,a49,a50,a51,a52,q49,q51,ql50,qd50,ql52⟩

theorem b_one_high_seam
    (B : Branches) (p q : Profile) (y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port)) :
    SeamData p q y j ∧
    1≤(p (at80 j 50)).hi+(p (at80 j 52)).hi ∧
    (q (at80 j 48)).delay+(q (at80 j 48)).hi+1=
      2*(p (at80 j 52)).hi+5*(p (at80 j 50)).hi := by
  have hs:=donor_second_seam B p q y hfirst hsecond hq j
  rcases b_one_second_window B p q y hfirst hsecond hq j hB hp44 with
    ⟨p48,a40,a41,a42,a43,a44,a45,a46,a47,a48,rest⟩
  have phase48 : ((48 : Fin 80).val%4)=0 := by decide +kernel
  have h48 : Step 0 (p (at80 j 48)) (y (at80 j 48))
      (y (at80 j 49)) (q (at80 j 48)) := by
    simpa only [phase48] using
      (seamLinkAt _ _ _ hsecond j (48 : Fin 80) (49 : Fin 80) (by rfl))
  rw [p48,a48] at h48
  have v48 := (hq (at80 j 48)).2.1
  have hy49 := hs.coefficient49
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h48
  have he : (q (at80 j 48)).delay+(q (at80 j 48)).hi+1=
      2*(p (at80 j 52)).hi+5*(p (at80 j 50)).hi := by omega
  exact ⟨hs,by omega,he⟩


private theorem local_late_seam
    (s54 s56 p53 p54 p55 p56 q53 q54 q55 q56 : Port)
    (x53 x54 x55 x56 x57 : Nat)
    (f53 : Step 1 (⟨0,1,0⟩ : Port) 12 5 p53)
    (f54 : Step 2 s54 5 7 p54)
    (f55 : Step 3 (⟨0,0,0⟩ : Port) 7 14 p55)
    (f56 : Step 0 s56 14 8 p56)
    (h53 : Step 1 p53 x53 x54 q53)
    (h54 : Step 2 p54 x54 x55 q54)
    (h55 : Step 3 p55 x55 x56 q55)
    (h56 : Step 0 p56 x56 x57 q56)
    (v53 : q53.hi≤1) (v54 : q54.hi≤1)
    (v55 : q55.hi≤1) (v56 : q56.hi≤1) :
    p53=(⟨1,1,0⟩ : Port) ∧ p54.lo=0 ∧ p54.delay=5+p54.hi ∧
    p55=(⟨0,0,0⟩ : Port) ∧ p56=(⟨1,1,3⟩ : Port) ∧
    x53=10+4*p54.hi ∧ x54=1+9*p54.hi ∧ x55=6 ∧ x56=12 ∧
    q53=(⟨1,p54.hi,0⟩ : Port) ∧
    q54.lo=p54.hi ∧ q54.delay+p54.hi=1+q54.hi ∧
    q55=(⟨0,0,0⟩ : Port) ∧ q56.lo=1 ∧
    q56.delay+q56.hi+2=x57 := by
  have b53:=h53.1.2.1
  have b54:=h54.1.2.1
  have b55:=h55.1.2.1
  have b56:=h56.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f53 f54 f55 f56
  have e53 : p53=(⟨1,1,0⟩ : Port) :=
    seamPortEq p53 1 1 0 (by omega) (by omega) (by omega)
  have l54 : p54.lo=0 := by omega
  have d54 : p54.delay=5+p54.hi := by omega
  have e55 : p55=(⟨0,0,0⟩ : Port) :=
    seamPortEq p55 0 0 0 (by omega) (by omega) (by omega)
  have l56 : p56.lo=1 := by omega
  have d56 : p56.delay+p56.hi=4 := by omega
  clear f53 f54 f55 f56
  rw [e53] at h53
  rw [e55] at h55
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h53 h54 h55 h56
  have o56 : p56.hi=1 := by
    by_cases ho : p56.hi=1
    · exact ho
    have z56 : p56.hi=0 := by omega
    have a56 : x56=3 := by omega
    have a55 : x55=1 := by omega
    have lower : 5≤x55 := by omega
    omega
  have a56 : x56=12 := by omega
  have a55 : x55=6 := by omega
  have a54 : x54=1+9*p54.hi := by omega
  have a53 : x53=10+4*p54.hi := by
    have cases54 : p54.hi=0 ∨ p54.hi=1 := by omega
    rcases cases54 with h54zero | h54one <;> omega
  have e56 : p56=(⟨1,1,3⟩ : Port) :=
    seamPortEq p56 1 1 3 l56 o56 (by omega)
  have eq53 : q53=(⟨1,p54.hi,0⟩ : Port) :=
    seamPortEq q53 1 p54.hi 0 (by omega) (by omega) (by omega)
  have eq55 : q55=(⟨0,0,0⟩ : Port) :=
    seamPortEq q55 0 0 0 (by omega) (by omega) (by omega)
  exact ⟨e53,l54,d54,e55,e56,a53,a54,a55,a56,eq53,
    by omega,by omega,eq55,by omega,by omega⟩

private theorem late_values (B : Branches) (j : Epoch) :
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 53)=12 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 54)=5 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 55)=7 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 56)=14 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 57)=8 := by
  have h53 : bWindowHead 53=12 := (bWindowHeads (13 : Fin 20)).1
  have h54 : bWindowHead 54=5 := (bWindowHeads (13 : Fin 20)).2.1
  have h55 : bWindowHead 55=7 := (bWindowHeads (13 : Fin 20)).2.2.1
  have h56 : bWindowHead 56=14 := (bWindowHeads (13 : Fin 20)).2.2.2
  have h57 : bWindowHead 57=8 := (bWindowHeads (14 : Fin 20)).1
  have val53 : (53 : Fin 80).val=53 := rfl
  have val54 : (54 : Fin 80).val=54 := rfl
  have val55 : (55 : Fin 80).val=55 := rfl
  have val56 : (56 : Fin 80).val=56 := rfl
  have val57 : (57 : Fin 80).val=57 := rfl
  simp [seamFirstCoefficient,val53,val54,val55,val56,val57,h53,h54,h55,h56,h57]

private theorem late_ports (j : Epoch) :
    donorProfile 0 (at80 j 53)=(⟨0,1,0⟩ : Port) ∧
    donorProfile 0 (at80 j 55)=(⟨0,0,0⟩ : Port) := by
  have h53 : donorPort 0 53=(⟨0,1,0⟩ : Port) :=
    (seamDonorPorts (13 : Fin 20)).1
  have h55 : donorPort 0 55=(⟨0,0,0⟩ : Port) :=
    (seamDonorPorts (13 : Fin 20)).2.2
  exact ⟨(bWindowDonorAt 0 j 53).trans h53,
    (bWindowDonorAt 0 j 55).trans h55⟩

structure LateSeamData (p q : Profile) (y : Column) (j : Epoch) : Prop where
  port53 : p (at80 j 53)=(⟨1,1,0⟩ : Port)
  low54 : (p (at80 j 54)).lo=0
  delay54 : (p (at80 j 54)).delay=5+(p (at80 j 54)).hi
  port55 : p (at80 j 55)=(⟨0,0,0⟩ : Port)
  port56 : p (at80 j 56)=(⟨1,1,3⟩ : Port)
  coefficient53 : y (at80 j 53)=10+4*(p (at80 j 54)).hi
  coefficient54 : y (at80 j 54)=1+9*(p (at80 j 54)).hi
  coefficient55 : y (at80 j 55)=6
  coefficient56 : y (at80 j 56)=12
  target53 : q (at80 j 53)=(⟨1,(p (at80 j 54)).hi,0⟩ : Port)
  targetLow54 : (q (at80 j 54)).lo=(p (at80 j 54)).hi
  targetDelay54 : (q (at80 j 54)).delay+(p (at80 j 54)).hi=1+(q (at80 j 54)).hi
  target55 : q (at80 j 55)=(⟨0,0,0⟩ : Port)
  targetLow56 : (q (at80 j 56)).lo=1
  targetDelay56 : (q (at80 j 56)).delay+(q (at80 j 56)).hi+2=y (at80 j 57)

theorem donor_second_late_seam
    (B : Branches) (p q : Profile) (y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) : LateSeamData p q y j := by
  rcases late_values B j with ⟨c53,c54,c55,c56,c57⟩
  rcases late_ports j with ⟨s53,s55⟩
  have phase53 : ((53 : Fin 80).val%4)=1 := by decide +kernel
  have f53 : Step 1 (donorProfile 0 (at80 j 53))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 53))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 54)) (p (at80 j 53)) := by
    simpa only [phase53] using
      (seamLinkAt _ _ _ hfirst j (53 : Fin 80) (54 : Fin 80) (by rfl))
  simp only [c53,c54,s53] at f53
  have g53 : Step 1 (p (at80 j 53)) (y (at80 j 53))
    (y (at80 j 54)) (q (at80 j 53)) := by
    simpa only [phase53] using
      (seamLinkAt _ _ _ hsecond j (53 : Fin 80) (54 : Fin 80) (by rfl))
  have phase54 : ((54 : Fin 80).val%4)=2 := by decide +kernel
  have f54 : Step 2 (donorProfile 0 (at80 j 54))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 54))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 55)) (p (at80 j 54)) := by
    simpa only [phase54] using
      (seamLinkAt _ _ _ hfirst j (54 : Fin 80) (55 : Fin 80) (by rfl))
  simp only [c54,c55] at f54
  have g54 : Step 2 (p (at80 j 54)) (y (at80 j 54))
    (y (at80 j 55)) (q (at80 j 54)) := by
    simpa only [phase54] using
      (seamLinkAt _ _ _ hsecond j (54 : Fin 80) (55 : Fin 80) (by rfl))
  have phase55 : ((55 : Fin 80).val%4)=3 := by decide +kernel
  have f55 : Step 3 (donorProfile 0 (at80 j 55))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 55))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 56)) (p (at80 j 55)) := by
    simpa only [phase55] using
      (seamLinkAt _ _ _ hfirst j (55 : Fin 80) (56 : Fin 80) (by rfl))
  simp only [c55,c56,s55] at f55
  have g55 : Step 3 (p (at80 j 55)) (y (at80 j 55))
    (y (at80 j 56)) (q (at80 j 55)) := by
    simpa only [phase55] using
      (seamLinkAt _ _ _ hsecond j (55 : Fin 80) (56 : Fin 80) (by rfl))
  have phase56 : ((56 : Fin 80).val%4)=0 := by decide +kernel
  have f56 : Step 0 (donorProfile 0 (at80 j 56))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 56))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 57)) (p (at80 j 56)) := by
    simpa only [phase56] using
      (seamLinkAt _ _ _ hfirst j (56 : Fin 80) (57 : Fin 80) (by rfl))
  simp only [c56,c57] at f56
  have g56 : Step 0 (p (at80 j 56)) (y (at80 j 56))
    (y (at80 j 57)) (q (at80 j 56)) := by
    simpa only [phase56] using
      (seamLinkAt _ _ _ hsecond j (56 : Fin 80) (57 : Fin 80) (by rfl))
  obtain ⟨p53,l54,d54,p55,p56,a53,a54,a55,a56,q53,ql54,qd54,q55,ql56,qd56⟩ :=
    local_late_seam (f53 := f53) (f54 := f54) (f55 := f55) (f56 := f56)
      (h53 := g53) (h54 := g54) (h55 := g55) (h56 := g56)
      (v53 := (hq (at80 j 53)).2.1) (v54 := (hq (at80 j 54)).2.1)
      (v55 := (hq (at80 j 55)).2.1) (v56 := (hq (at80 j 56)).2.1)
  exact ⟨p53,l54,d54,p55,p56,a53,a54,a55,a56,q53,ql54,qd54,q55,ql56,qd56⟩

theorem donor_second_joined_seams
    (B : Branches) (p q : Profile) (y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) :
    SeamData p q y j ∧ LateSeamData p q y j ∧
    (q (at80 j 52)).delay+(q (at80 j 52)).hi=
      2+(p (at80 j 52)).hi+4*(p (at80 j 54)).hi := by
  have hs:=donor_second_seam B p q y hfirst hsecond hq j
  have hl:=donor_second_late_seam B p q y hfirst hsecond hq j
  have phase52 : ((52 : Fin 80).val%4)=0 := by decide +kernel
  have h52 : Step 0 (p (at80 j 52)) (y (at80 j 52))
      (y (at80 j 53)) (q (at80 j 52)) := by
    simpa only [phase52] using
      (seamLinkAt _ _ _ hsecond j (52 : Fin 80) (53 : Fin 80) (by rfl))
  have v52 := (hq (at80 j 52)).2.1
  have b52 := h52.1.2.1
  have a52 := hs.coefficient52
  have a53 := hl.coefficient53
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h52
  exact ⟨hs,hl,by omega⟩

#print axioms donor_second_late_seam
#print axioms donor_second_joined_seams

#print axioms donor_second_seam
#print axioms b_one_high_seam
end Rec0Rotation.CompactDonorSecondSeam4952
