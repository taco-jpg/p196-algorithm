import CompactDonorSecondBranchPatch
import Lean.PrivateName

/-! Actual second-Link data for the B=1 window. The supplied first target
remains arbitrary. Its phase44 port is explicit; both phase42 high choices
and every unnamed target field remain available. The local44..48 proof
was supplied by Root197/Spatial and is retained with its helper renamed. -/
namespace Rec0Rotation.CompactDonorBOneActualWindow
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "bWindowPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "bWindowDonorAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.profile_at))
macro "bWindowPhaseAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.phase_at))
macro "bWindowEpochAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.epoch_at))
macro "bWindowZeroAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorColumn
    `Rec0Rotation.CompactDonorColumn.zero_column_at))
macro "bWindowHeads" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.heads_all))
macro "bWindowHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.donorHead))
macro "bWindowPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.zero_ports))

private theorem port_eq (p : Port) (a b c : Nat)
    (hl : p.lo=a) (hh : p.hi=b) (hd : p.delay=c) :
    p=(⟨a,b,c⟩ : Port) := by
  cases p
  cases hl
  cases hh
  cases hd
  rfl

private theorem local_b_tail
    (p45 p46 p47 p48 q44 q45 q46 q47 q48 : Port)
    (x44 x45 x46 x47 x48 x49 : Nat)
    (f45 : Step 1 (⟨1,0,0⟩ : Port) 9 9 p45)
    (f46 : Step 2 (⟨0,1,4⟩ : Port) 9 13 p46)
    (f47 : Step 3 (⟨1,1,0⟩ : Port) 13 7 p47)
    (f48 : Step 0 (⟨0,0,7⟩ : Port) 7 10 p48)
    (h44 : Step 0 (⟨0,0,6⟩ : Port) x44 x45 q44)
    (h45 : Step 1 p45 x45 x46 q45)
    (h46 : Step 2 p46 x46 x47 q46)
    (h47 : Step 3 p47 x47 x48 q47)
    (h48 : Step 0 p48 x48 x49 q48)
    (v44 : q44.hi≤1) (v45 : q45.hi≤1) (v46 : q46.hi≤1)
    (v47 : q47.hi≤1) (v48 : q48.hi≤1) :
    p48=(⟨0,1,2⟩ : Port) ∧
    x44=6 ∧ x45=7 ∧ x46=15 ∧ x47=5 ∧ x48=12 ∧
    q45=(⟨0,0,0⟩ : Port) ∧ q47=(⟨0,1,0⟩ : Port) ∧
    q44.lo=0 ∧ q44.delay+q44.hi=1 ∧
    q46.lo=1 ∧ q46.delay=5+q46.hi ∧ q48.lo=1 := by
  have b45:=h45.1.2.1
  have b46:=h46.1.2.1
  have b47:=h47.1.2.1
  have b48:=h48.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f45 f46 f47 f48
  have e45 : p45=(⟨1,0,0⟩ : Port) :=
    port_eq p45 1 0 0 (by omega) (by omega) (by omega)
  have e46 : p46=(⟨0,1,0⟩ : Port) :=
    port_eq p46 0 1 0 (by omega) (by omega) (by omega)
  have e47 : p47=(⟨1,0,0⟩ : Port) :=
    port_eq p47 1 0 0 (by omega) (by omega) (by omega)
  have l48 : p48.lo=0 := by omega
  have d48 : p48.delay+p48.hi=3 := by omega
  clear f45 f46 f47 f48
  rw [e45] at h45
  rw [e46] at h46
  rw [e47] at h47
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h44 h45 h46 h47 h48
  have a44 : x44=6 := by omega
  have o48 : p48.hi=1 := by
    by_cases ho : p48.hi=1
    · exact ho
    have z48 : p48.hi=0 := by omega
    have a48 : x48=3 := by omega
    have a47 : x47=1 := by omega
    have a46 : x46=11 := by omega
    have a45 : x45=5 := by omega
    omega
  have a48 : x48=12 := by omega
  have a47 : x47=5 := by omega
  have a46 : x46=15 := by omega
  have a45 : x45=7 := by omega
  have eq48 : p48=(⟨0,1,2⟩ : Port) :=
    port_eq p48 0 1 2 l48 o48 (by omega)
  have eq45 : q45=(⟨0,0,0⟩ : Port) :=
    port_eq q45 0 0 0 (by omega) (by omega) (by omega)
  have eq47 : q47=(⟨0,1,0⟩ : Port) :=
    port_eq q47 0 1 0 (by omega) (by omega) (by omega)
  exact ⟨eq48,a44,a45,a46,a47,a48,eq45,eq47,
    by omega,by omega,by omega,by omega,by omega⟩

private theorem local_b_prefix
    (p40 p41 p42 p43 q40 q41 q42 q43 : Port)
    (x40 x41 x42 x43 x44 : Nat)
    (f40 : Step 0 (⟨0,0,2⟩ : Port) 2 2 p40)
    (f41 : Step 1 (⟨0,0,0⟩ : Port) 2 4 p41)
    (f42 : Step 2 (⟨0,0,7⟩ : Port) 4 11 p42)
    (f43 : Step 3 (⟨0,1,0⟩ : Port) 11 3 p43)
    (h40 : Step 0 p40 x40 x41 q40)
    (h41 : Step 1 p41 x41 x42 q41)
    (h42 : Step 2 p42 x42 x43 q42)
    (h43 : Step 3 p43 x43 x44 q43)
    (v40 : q40.hi≤1) (v41 : q41.hi≤1)
    (v42 : q42.hi≤1) (v43 : q43.hi≤1)
    (a44 : x44=6) :
    x40=0 ∧ x41=4+4*p42.hi ∧ x42=8+9*p42.hi ∧ x43=12 ∧
    q40.lo=0 ∧ q40.delay+q40.hi=4+4*p42.hi ∧
    q41=(⟨0,p42.hi,0⟩ : Port) ∧
    q42.lo=p42.hi ∧ q42.delay+p42.hi=8+q42.hi ∧
    q43=(⟨1,1,0⟩ : Port) := by
  have b40:=h40.1.2.1
  have b41:=h41.1.2.1
  have b42:=h42.1.2.1
  have b43:=h43.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f40 f41 f42 f43
  have e40 : p40=(⟨0,0,0⟩ : Port) :=
    port_eq p40 0 0 0 (by omega) (by omega) (by omega)
  have e41 : p41=(⟨0,0,0⟩ : Port) :=
    port_eq p41 0 0 0 (by omega) (by omega) (by omega)
  have l42 : p42.lo=0 := by omega
  have d42 : p42.delay=4+p42.hi := by omega
  have e43 : p43=(⟨1,1,0⟩ : Port) :=
    port_eq p43 1 1 0 (by omega) (by omega) (by omega)
  clear f40 f41 f42 f43
  rw [e40] at h40
  rw [e41] at h41
  rw [e43] at h43
  have sum41 : x41+q41.hi≤9 := by
    have carry41:=h41.2.2.2.2.1
    change (x41+q41.hi)/10=0 at carry41
    omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h40 h41 h42 h43
  have a43 : x43=12 := by omega
  have a42 : x42=8+9*p42.hi := by omega
  have a41 : x41=4+4*p42.hi := by
    have linear41 : x42=2*x41+q41.hi := by omega
    by_cases hp42 : p42.hi=0
    · omega
    · have hp42one : p42.hi=1 := by omega
      omega
  have a40 : x40=0 := by omega
  have eq41 : q41=(⟨0,p42.hi,0⟩ : Port) :=
    port_eq q41 0 p42.hi 0 (by omega) (by omega) (by omega)
  have eq43 : q43=(⟨1,1,0⟩ : Port) :=
    port_eq q43 1 1 0 (by omega) (by omega) (by omega)
  exact ⟨a40,a41,a42,a43,by omega,by omega,eq41,by omega,by omega,eq43⟩

private theorem link_at (p q : Profile) (x : Column) (h : Link p x q)
    (j : Epoch) (r s : Fin 80) (hrs : r.val+1=s.val) :
    Step (r.val%4) (p (at80 j r)) (x (at80 j r))
      (x (at80 j s)) (q (at80 j r)) := by
  have hj:=j.isLt
  have hr:=r.isLt
  have hs:=s.isLt
  have ht : tick (at80 j r)=at80 j s := by
    apply Fin.ext
    dsimp only [tick,at80]
    omega
  have hm : (at80 j r).val%4=r.val%4 := by
    dsimp only [at80]
    omega
  have hz:=(bWindowPhase (at80 j r).val _ _ _ _).mp (h (at80 j r))
  simpa only [ht,hm] using hz

private theorem first_coefficient (B : Branches) (j : Epoch) (r : Fin 80) :
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j r) =
      if r.val=25 then 8
      else if r.val=26 then 17
      else if r.val=27 then 14
      else if r.val=45 then 4+5*(B j).val
      else bWindowHead r.val := by
  have hz:=bWindowZeroAt j r
  change donorColumn 0 (at80 j r)=bWindowHead r.val at hz
  simp [patchedColumn,bWindowPhaseAt,bWindowEpochAt,hz]

private theorem first_values (B : Branches) (j : Epoch) (hB : B j=1) :
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 40)=2 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 41)=2 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 42)=4 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 43)=11 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 44)=3 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 45)=9 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 46)=9 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 47)=13 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 48)=7 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 49)=10 := by
  have h40 : bWindowHead 40=2 := (bWindowHeads (9 : Fin 20)).2.2.2
  have h41 : bWindowHead 41=2 := (bWindowHeads (10 : Fin 20)).1
  have h42 : bWindowHead 42=4 := (bWindowHeads (10 : Fin 20)).2.1
  have h43 : bWindowHead 43=11 := (bWindowHeads (10 : Fin 20)).2.2.1
  have h44 : bWindowHead 44=3 := (bWindowHeads (10 : Fin 20)).2.2.2
  have h46 : bWindowHead 46=9 := (bWindowHeads (11 : Fin 20)).2.1
  have h47 : bWindowHead 47=13 := (bWindowHeads (11 : Fin 20)).2.2.1
  have h48 : bWindowHead 48=7 := (bWindowHeads (11 : Fin 20)).2.2.2
  have h49 : bWindowHead 49=10 := (bWindowHeads (12 : Fin 20)).1
  have val40 : (40 : Fin 80).val=40 := rfl
  have val41 : (41 : Fin 80).val=41 := rfl
  have val42 : (42 : Fin 80).val=42 := rfl
  have val43 : (43 : Fin 80).val=43 := rfl
  have val44 : (44 : Fin 80).val=44 := rfl
  have val45 : (45 : Fin 80).val=45 := rfl
  have val46 : (46 : Fin 80).val=46 := rfl
  have val47 : (47 : Fin 80).val=47 := rfl
  have val48 : (48 : Fin 80).val=48 := rfl
  have val49 : (49 : Fin 80).val=49 := rfl
  simp [first_coefficient,hB,val40,val41,val42,val43,val44,val45,val46,val47,val48,val49,
    h40,h41,h42,h43,h44,h46,h47,h48,h49]

private theorem first_ports (j : Epoch) :
    donorProfile 0 (at80 j 40)=(⟨0,0,2⟩ : Port) ∧
    donorProfile 0 (at80 j 41)=(⟨0,0,0⟩ : Port) ∧
    donorProfile 0 (at80 j 42)=(⟨0,0,7⟩ : Port) ∧
    donorProfile 0 (at80 j 43)=(⟨0,1,0⟩ : Port) ∧
    donorProfile 0 (at80 j 45)=(⟨1,0,0⟩ : Port) ∧
    donorProfile 0 (at80 j 46)=(⟨0,1,4⟩ : Port) ∧
    donorProfile 0 (at80 j 47)=(⟨1,1,0⟩ : Port) ∧
    donorProfile 0 (at80 j 48)=(⟨0,0,7⟩ : Port) := by
  simp only [bWindowDonorAt]
  exact ⟨bWindowPorts (0 : Fin 10),
    bWindowPorts (1 : Fin 10),
    bWindowPorts (2 : Fin 10),
    bWindowPorts (3 : Fin 10),
    bWindowPorts (5 : Fin 10),
    bWindowPorts (6 : Fin 10),
    bWindowPorts (7 : Fin 10),
    bWindowPorts (8 : Fin 10)⟩

def BOneReadout (p q : Profile) (y : Column) (j : Epoch) : Prop :=
    p (at80 j 48)=(⟨0,1,2⟩ : Port) ∧
    y (at80 j 40)=0 ∧
    y (at80 j 41)=4+4*(p (at80 j 42)).hi ∧
    y (at80 j 42)=8+9*(p (at80 j 42)).hi ∧
    y (at80 j 43)=12 ∧ y (at80 j 44)=6 ∧ y (at80 j 45)=7 ∧
    y (at80 j 46)=15 ∧ y (at80 j 47)=5 ∧ y (at80 j 48)=12 ∧
    (q (at80 j 40)).lo=0 ∧
    (q (at80 j 40)).delay+(q (at80 j 40)).hi=4+4*(p (at80 j 42)).hi ∧
    q (at80 j 41)=(⟨0,(p (at80 j 42)).hi,0⟩ : Port) ∧
    (q (at80 j 42)).lo=(p (at80 j 42)).hi ∧
    (q (at80 j 42)).delay+(p (at80 j 42)).hi=8+(q (at80 j 42)).hi ∧
    q (at80 j 43)=(⟨1,1,0⟩ : Port) ∧
    (q (at80 j 44)).lo=0 ∧
    (q (at80 j 44)).delay+(q (at80 j 44)).hi=1 ∧
    q (at80 j 45)=(⟨0,0,0⟩ : Port) ∧
    (q (at80 j 46)).lo=1 ∧
    (q (at80 j 46)).delay=5+(q (at80 j 46)).hi ∧
    q (at80 j 47)=(⟨0,1,0⟩ : Port) ∧
    (q (at80 j 48)).lo=1

theorem b_one_second_window
    (B : Branches) (p q : Profile) (y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port)) :
    BOneReadout p q y j := by
  rcases first_values B j hB with ⟨c40,c41,c42,c43,c44,c45,c46,c47,c48,c49⟩
  rcases first_ports j with ⟨s40,s41,s42,s43,s45,s46,s47,s48⟩
  have f40:=link_at _ _ _ hfirst j (40 : Fin 80) (41 : Fin 80) (by rfl)
  change Step 0 (donorProfile 0 (at80 j 40))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 40))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 41)) (p (at80 j 40)) at f40
  simp only [c40,c41,s40] at f40
  have f41:=link_at _ _ _ hfirst j (41 : Fin 80) (42 : Fin 80) (by rfl)
  change Step 1 (donorProfile 0 (at80 j 41))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 41))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 42)) (p (at80 j 41)) at f41
  simp only [c41,c42,s41] at f41
  have f42:=link_at _ _ _ hfirst j (42 : Fin 80) (43 : Fin 80) (by rfl)
  change Step 2 (donorProfile 0 (at80 j 42))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 42))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 43)) (p (at80 j 42)) at f42
  simp only [c42,c43,s42] at f42
  have f43:=link_at _ _ _ hfirst j (43 : Fin 80) (44 : Fin 80) (by rfl)
  change Step 3 (donorProfile 0 (at80 j 43))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 43))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 44)) (p (at80 j 43)) at f43
  simp only [c43,c44,s43] at f43
  have f45:=link_at _ _ _ hfirst j (45 : Fin 80) (46 : Fin 80) (by rfl)
  change Step 1 (donorProfile 0 (at80 j 45))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 45))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 46)) (p (at80 j 45)) at f45
  simp only [c45,c46,s45] at f45
  have f46:=link_at _ _ _ hfirst j (46 : Fin 80) (47 : Fin 80) (by rfl)
  change Step 2 (donorProfile 0 (at80 j 46))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 46))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 47)) (p (at80 j 46)) at f46
  simp only [c46,c47,s46] at f46
  have f47:=link_at _ _ _ hfirst j (47 : Fin 80) (48 : Fin 80) (by rfl)
  change Step 3 (donorProfile 0 (at80 j 47))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 47))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 48)) (p (at80 j 47)) at f47
  simp only [c47,c48,s47] at f47
  have f48:=link_at _ _ _ hfirst j (48 : Fin 80) (49 : Fin 80) (by rfl)
  change Step 0 (donorProfile 0 (at80 j 48))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 48))
    (patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 49)) (p (at80 j 48)) at f48
  simp only [c48,c49,s48] at f48
  have g40:=link_at _ _ _ hsecond j (40 : Fin 80) (41 : Fin 80) (by rfl)
  change Step 0 (p (at80 j 40)) (y (at80 j 40))
    (y (at80 j 41)) (q (at80 j 40)) at g40
  have g41:=link_at _ _ _ hsecond j (41 : Fin 80) (42 : Fin 80) (by rfl)
  change Step 1 (p (at80 j 41)) (y (at80 j 41))
    (y (at80 j 42)) (q (at80 j 41)) at g41
  have g42:=link_at _ _ _ hsecond j (42 : Fin 80) (43 : Fin 80) (by rfl)
  change Step 2 (p (at80 j 42)) (y (at80 j 42))
    (y (at80 j 43)) (q (at80 j 42)) at g42
  have g43:=link_at _ _ _ hsecond j (43 : Fin 80) (44 : Fin 80) (by rfl)
  change Step 3 (p (at80 j 43)) (y (at80 j 43))
    (y (at80 j 44)) (q (at80 j 43)) at g43
  have g44:=link_at _ _ _ hsecond j (44 : Fin 80) (45 : Fin 80) (by rfl)
  change Step 0 (p (at80 j 44)) (y (at80 j 44))
    (y (at80 j 45)) (q (at80 j 44)) at g44
  have g45:=link_at _ _ _ hsecond j (45 : Fin 80) (46 : Fin 80) (by rfl)
  change Step 1 (p (at80 j 45)) (y (at80 j 45))
    (y (at80 j 46)) (q (at80 j 45)) at g45
  have g46:=link_at _ _ _ hsecond j (46 : Fin 80) (47 : Fin 80) (by rfl)
  change Step 2 (p (at80 j 46)) (y (at80 j 46))
    (y (at80 j 47)) (q (at80 j 46)) at g46
  have g47:=link_at _ _ _ hsecond j (47 : Fin 80) (48 : Fin 80) (by rfl)
  change Step 3 (p (at80 j 47)) (y (at80 j 47))
    (y (at80 j 48)) (q (at80 j 47)) at g47
  have g48:=link_at _ _ _ hsecond j (48 : Fin 80) (49 : Fin 80) (by rfl)
  change Step 0 (p (at80 j 48)) (y (at80 j 48))
    (y (at80 j 49)) (q (at80 j 48)) at g48
  rw [hp44] at g44
  obtain ⟨p48,a44,a45,a46,a47,a48,q45,q47,q44l,q44d,q46l,q46d,q48l⟩ :=
    local_b_tail (f45 := f45) (f46 := f46) (f47 := f47) (f48 := f48)
      (h44 := g44) (h45 := g45) (h46 := g46) (h47 := g47) (h48 := g48)
      (v44 := (hq (at80 j 44)).2.1) (v45 := (hq (at80 j 45)).2.1)
      (v46 := (hq (at80 j 46)).2.1) (v47 := (hq (at80 j 47)).2.1)
      (v48 := (hq (at80 j 48)).2.1)
  obtain ⟨a40,a41,a42,a43,q40l,q40d,q41,q42l,q42d,q43⟩ :=
    local_b_prefix (f40 := f40) (f41 := f41) (f42 := f42) (f43 := f43)
      (h40 := g40) (h41 := g41) (h42 := g42) (h43 := g43)
      (v40 := (hq (at80 j 40)).2.1) (v41 := (hq (at80 j 41)).2.1)
      (v42 := (hq (at80 j 42)).2.1) (v43 := (hq (at80 j 43)).2.1)
      (a44 := a44)
  exact ⟨p48,a40,a41,a42,a43,a44,a45,a46,a47,a48,q40l,q40d,q41,q42l,q42d,
    q43,q44l,q44d,q45,q46l,q46d,q47,q48l⟩

theorem b_one_third_window
    (B : Branches) (p q r : Profile) (y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port)) :
    BOneReadout p q y j := by
  exact b_one_second_window B p q y hfirst hsecond (fun i => (hthird i).1) j hB hp44

#print axioms b_one_second_window
#print axioms b_one_third_window
end Rec0Rotation.CompactDonorBOneActualWindow
