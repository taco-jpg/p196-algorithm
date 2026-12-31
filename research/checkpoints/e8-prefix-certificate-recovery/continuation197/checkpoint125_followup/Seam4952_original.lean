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
  have a51 : x51=4+4*p52.hi := by omega
  have a50 : x50=4+4*p52.hi+9*p50.hi := by omega
  have a49 : x49=1+2*p52.hi+5*p50.hi := by omega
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
  simp [seamFirstCoefficient,h49,h50,h51,h52,h53]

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

#print axioms donor_second_seam
#print axioms b_one_high_seam
end Rec0Rotation.CompactDonorSecondSeam4952
