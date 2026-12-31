import CompactDonorSecondSeam4952

/-! The SAME first three Links bound the actual third coefficient at55/56.
A fourth actual Link then excludes the third coefficient13 at53. -/
namespace Rec0Rotation.CompactDonorLateExitObstruction
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorSecondSeam4952
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem first_values57 (B : Branches) (j : Epoch) :
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 57)=8 ∧
    patchedColumn (fun _ => 1) B (donorColumn 0) (at80 j 58)=16 := by
  have h57 : bWindowHead 57=8 := (bWindowHeads (14 : Fin 20)).1
  have h58 : bWindowHead 58=16 := (bWindowHeads (14 : Fin 20)).2.1
  have val57 : (57 : Fin 80).val=57 := rfl
  have val58 : (58 : Fin 80).val=58 := rfl
  simp [seamFirstCoefficient,val57,val58,h57,h58]

private theorem first_port57 (j : Epoch) :
    donorProfile 0 (at80 j 57)=(⟨0,0,0⟩ : Port) := by
  have h57 : donorPort 0 57=(⟨0,0,0⟩ : Port) :=
    (seamDonorPorts (14 : Fin 20)).1
  exact (bWindowDonorAt 0 j 57).trans h57

private theorem local_first57
    (p57 : Port) (f57 : Step 1 (⟨0,0,0⟩ : Port) 8 16 p57)
    (bp57 : p57.hi≤1) : p57=(⟨0,0,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f57
  exact seamPortEq _ 0 0 0 (by omega) (by omega) (by omega)

private theorem local_third56
    (q56 r56 : Port) (y56 y57 : Nat)
    (lq56 : q56.lo=1) (exitBound : q56.delay+q56.hi≤7)
    (g56 : Step 0 q56 y56 y57 r56) : y56≤15 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lq56] at g56
  by_cases small : y56≤15
  · exact small
  have large : 16≤y56 := by omega
  have high : q56.hi=1 := by omega
  have delay : 7≤q56.delay := by omega
  omega

private theorem local_third55
    (r55 : Port) (y55 y56 : Nat)
    (g55 : Step 3 (⟨0,0,0⟩ : Port) y55 y56 r55)
    (small56 : y56≤15) : y55≤7 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g55
  omega

private theorem local_thirteen
    (q53 q54 r53 r54 : Port) (h y54 y55 : Nat)
    (qh53 : q53=(⟨1,h,0⟩ : Port))
    (ql54 : q54.lo=h) (qd54 : q54.delay+h=1+q54.hi)
    (g53 : Step 1 q53 13 y54 r53)
    (g54 : Step 2 q54 y54 y55 r54)
    (br53 : r53.hi≤1) (br54 : r54.hi≤1) : 8≤y55 := by
  rw [qh53] at g53
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g53
  have one : h=1 := by omega
  have ey54 : y54=7+r53.hi := by omega
  have low54 : q54.lo=1 := by omega
  have delay54 : q54.delay=q54.hi := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,low54] at g54
  have high54 : q54.hi=0 := by omega
  omega

theorem donor_three_links_late_exit_bound
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) (j : Epoch) :
    p (at80 j 57)=(⟨0,0,0⟩ : Port) ∧ x (at80 j 57)≤9 ∧
    (q (at80 j 56)).delay+(q (at80 j 56)).hi≤7 ∧
    y (at80 j 56)≤15 ∧ y (at80 j 55)≤7 := by
  obtain ⟨c57,c58⟩ := first_values57 B j
  have p57 := first_port57 j
  have phase55 : (55 : Fin 80).val%4=3 := by
    change (55 : Nat)%4=3
    decide +kernel
  have phase56 : (56 : Fin 80).val%4=0 := by
    change (56 : Nat)%4=0
    decide +kernel
  have phase57 : (57 : Fin 80).val%4=1 := by
    change (57 : Nat)%4=1
    decide +kernel
  have first57 : Step 1 (⟨0,0,0⟩ : Port) 8 16 (p (at80 j 57)) := by
    simpa only [phase57,p57,c57,c58] using
      (seamLinkAt _ _ _ hfirst j (57 : Fin 80) (58 : Fin 80) (by rfl))
  have ep57 : p (at80 j 57)=(⟨0,0,0⟩ : Port) :=
    local_first57 _ first57 (hsecond (at80 j 57)).1.2.1
  have second57 : Step 1 (⟨0,0,0⟩ : Port) (x (at80 j 57))
      (x (at80 j 58)) (q (at80 j 57)) := by
    simpa only [phase57,ep57] using
      (seamLinkAt _ _ _ hsecond j (57 : Fin 80) (58 : Fin 80) (by rfl))
  have highQuotient := second57.2.2.2.2.1
  change (x (at80 j 57)+(q (at80 j 57)).hi)/10=0 at highQuotient
  have hx57 : x (at80 j 57)≤9 := by omega
  have late := donor_second_late_seam B p q x hfirst hsecond
    (fun i => (hthird i).1) j
  have exit56 := late.targetDelay56
  have exitBound : (q (at80 j 56)).delay+(q (at80 j 56)).hi≤7 := by omega
  have third56 : Step 0 (q (at80 j 56)) (y (at80 j 56))
      (y (at80 j 57)) (r (at80 j 56)) := by
    simpa only [phase56] using
      (seamLinkAt _ _ _ hthird j (56 : Fin 80) (57 : Fin 80) (by rfl))
  have small56 : y (at80 j 56)≤15 :=
    local_third56 _ _ _ _ late.targetLow56 exitBound third56
  have third55 : Step 3 (⟨0,0,0⟩ : Port) (y (at80 j 55))
      (y (at80 j 56)) (r (at80 j 55)) := by
    simpa only [phase55,late.target55] using
      (seamLinkAt _ _ _ hthird j (55 : Fin 80) (56 : Fin 80) (by rfl))
  have small55 : y (at80 j 55)≤7 :=
    local_third55 _ _ _ third55 small56
  exact ⟨ep57,hx57,exitBound,small56,small55⟩

theorem donor_four_links_thirteen_impossible
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (j : Epoch)
    (hthirteen : y (at80 j 53)=13) : False := by
  obtain ⟨_,_,_,_,small55⟩ :=
    donor_three_links_late_exit_bound B p q r x y hfirst hsecond hthird j
  have late := donor_second_late_seam B p q x hfirst hsecond
    (fun i => (hthird i).1) j
  have phase53 : (53 : Fin 80).val%4=1 := by
    change (53 : Nat)%4=1
    decide +kernel
  have phase54 : (54 : Fin 80).val%4=2 := by
    change (54 : Nat)%4=2
    decide +kernel
  have third53 : Step 1 (q (at80 j 53)) 13
      (y (at80 j 54)) (r (at80 j 53)) := by
    simpa only [phase53,hthirteen] using
      (seamLinkAt _ _ _ hthird j (53 : Fin 80) (54 : Fin 80) (by rfl))
  have third54 : Step 2 (q (at80 j 54)) (y (at80 j 54))
      (y (at80 j 55)) (r (at80 j 54)) := by
    simpa only [phase54] using
      (seamLinkAt _ _ _ hthird j (54 : Fin 80) (55 : Fin 80) (by rfl))
  have large55 : 8≤y (at80 j 55) :=
    local_thirteen _ _ _ _ _ _ _
      late.target53 late.targetLow54 late.targetDelay54 third53 third54
      (hfourth (at80 j 53)).1.2.1 (hfourth (at80 j 54)).1.2.1
  omega

#print axioms donor_three_links_late_exit_bound
#print axioms donor_four_links_thirteen_impossible
end Rec0Rotation.CompactDonorLateExitObstruction
