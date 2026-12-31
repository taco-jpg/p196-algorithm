import CompactDonorZero50High48Contact

namespace Rec0Rotation.CompactDonorZero50High48Sixth
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactDonorZero50High48Contact
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_fourth46
    (r46 s46 : Port) (F w46 : Nat)
    (rl : r46.lo=F) (rd : r46.delay+F=8+r46.hi)
    (bs : s46.hi≤1) (h : Step 2 r46 w46 18 s46) :
    F=0 ∧ r46=(⟨0,1,9⟩ : Port) ∧ w46=9 ∧ s46=(⟨0,1,0⟩ : Port) := by
  have bl : r46.lo≤1 := h.1.1
  have bh : r46.hi≤1 := h.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  have f0 : F=0 := by omega
  have r1 : r46.hi=1 := by omega
  have x9 : w46=9 := by omega
  exact ⟨f0,thirdSeamPortEq r46 0 1 9 (by omega) r1 (by omega),x9,
    thirdSeamPortEq s46 0 1 0 (by omega) (by omega) (by omega)⟩

private theorem local_fourth45 (s45 : Port) (w45 : Nat)
    (h : Step 1 (⟨0,0,0⟩ : Port) w45 9 s45) (b : s45.hi≤1) :
    w45=4 ∧ s45=(⟨0,1,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  exact ⟨by omega,thirdSeamPortEq s45 0 1 0 (by omega) (by omega) (by omega)⟩

private theorem local_fifth
    (s48 t46 t47 t48 : Port) (w49 v46 v47 v48 v49 : Nat)
    (g48 : Step 0 (⟨1,1,9⟩ : Port) 18 w49 s48)
    (f46 : Step 2 (⟨0,1,0⟩ : Port) v46 v47 t46)
    (f47 : Step 3 (⟨1,1,0⟩ : Port) v47 v48 t47)
    (f48 : Step 0 s48 v48 v49 t48)
    (b47 : t47.hi≤1) (b48 : t48.hi≤1) :
    s48=(⟨1,0,1⟩ : Port) ∧ w49=9 ∧ v47=9 ∧ v48=0 ∧
    t47=(⟨1,1,0⟩ : Port) ∧ t48.lo=0 ∧ v49=t48.hi+t48.delay := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g48 f46 f47
  have vl47 : v47=9 := by omega
  have vl48 : v48=0 := by omega
  have sl48 : s48.lo=1 := by omega
  have p47 : t47=(⟨1,1,0⟩ : Port) :=
    thirdSeamPortEq t47 1 1 0 (by omega) (by omega) (by omega)
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f48
  have sh48 : s48.hi=0 := by omega
  have sd48 : s48.delay=1 := by omega
  exact ⟨thirdSeamPortEq s48 1 0 1 sl48 sh48 sd48,
    by omega,vl47,vl48,p47,by omega,by omega⟩

theorem b_one_zero50_high48_six_links
    (B : Branches) (p q r s t u : Profile) (y z w v x : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hfourth : Link r w s) (hfifth : Link s v t) (hsixth : Link t x u)
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0)
    (hhigh : (q (at80 j 48)).hi=1) :
    (q (at80 j 46)).hi=0 ∧ r (at80 j 46)=(⟨0,1,9⟩ : Port) ∧
    w (at80 j 45)=4 ∧ w (at80 j 46)=9 ∧
    s (at80 j 45)=(⟨0,1,0⟩ : Port) ∧ s (at80 j 46)=(⟨0,1,0⟩ : Port) ∧
    w (at80 j 47)=18 ∧ w (at80 j 48)=18 ∧
    s (at80 j 48)=(⟨1,0,1⟩ : Port) ∧ w (at80 j 49)=9 ∧
    v (at80 j 47)=9 ∧ v (at80 j 48)=0 ∧
    t (at80 j 47)=(⟨1,1,0⟩ : Port) ∧ (t (at80 j 48)).lo=0 ∧
    v (at80 j 49)=(t (at80 j 48)).hi+(t (at80 j 48)).delay := by
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  obtain ⟨_,_,_,r45,_,rl46,rd46,r48,w47,w48,s47⟩ :=
    b_one_zero50_high48_contact B p q r s y z w hfirst hsecond hthird
      hfourth hs j hB hzero hhigh
  have phase45 : ((45 : Fin 80).val%4)=1 := by
    change (45 : Nat)%4=1
    decide +kernel
  have phase46 : ((46 : Fin 80).val%4)=2 := by
    change (46 : Nat)%4=2
    decide +kernel
  have phase47 : ((47 : Fin 80).val%4)=3 := by
    change (47 : Nat)%4=3
    decide +kernel
  have phase48 : ((48 : Fin 80).val%4)=0 := by
    change (48 : Nat)%4=0
    decide +kernel
  have g46 : Step 2 (r (at80 j 46)) (w (at80 j 46)) 18 (s (at80 j 46)) := by
    simpa only [phase46,w47] using
      (thirdSeamLinkAt r s w hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  obtain ⟨f0,r46,w46,s46⟩ := local_fourth46 _ _ _ _ rl46 rd46
    (hs (at80 j 46)).2.1 g46
  have g45 : Step 1 (⟨0,0,0⟩ : Port) (w (at80 j 45)) 9 (s (at80 j 45)) := by
    simpa only [phase45,r45,f0,w46] using
      (thirdSeamLinkAt r s w hfourth j (45 : Fin 80) (46 : Fin 80) (by rfl))
  obtain ⟨w45,s45⟩ := local_fourth45 _ _ g45 (hs (at80 j 45)).2.1
  have g48 : Step 0 (⟨1,1,9⟩ : Port) 18 (w (at80 j 49)) (s (at80 j 48)) := by
    simpa only [phase48,r48,w48] using
      (thirdSeamLinkAt r s w hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  have f46 : Step 2 (⟨0,1,0⟩ : Port) (v (at80 j 46)) (v (at80 j 47)) (t (at80 j 46)) := by
    simpa only [phase46,s46] using
      (thirdSeamLinkAt s t v hfifth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  have f47 : Step 3 (⟨1,1,0⟩ : Port) (v (at80 j 47)) (v (at80 j 48)) (t (at80 j 47)) := by
    simpa only [phase47,s47] using
      (thirdSeamLinkAt s t v hfifth j (47 : Fin 80) (48 : Fin 80) (by rfl))
  have f48 : Step 0 (s (at80 j 48)) (v (at80 j 48)) (v (at80 j 49)) (t (at80 j 48)) := by
    simpa only [phase48] using
      (thirdSeamLinkAt s t v hfifth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  obtain ⟨s48,w49,v47,v48,t47,tl48,v49⟩ :=
    local_fifth _ _ _ _ _ _ _ _ _ g48 f46 f47 f48
      (ht (at80 j 47)).2.1 (ht (at80 j 48)).2.1
  exact ⟨f0,r46,w45,w46,s45,s46,w47,w48,s48,w49,v47,v48,t47,tl48,v49⟩

end Rec0Rotation.CompactDonorZero50High48Sixth
