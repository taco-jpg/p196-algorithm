import CompactDonorZero50Low48Contact
import CompactDonorZeroFiftyNextLink

namespace Rec0Rotation.CompactDonorZero50Low48Fifth
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactDonorZero50Low48Contact
open Rec0Rotation.CompactDonorZeroFiftyNextLink
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_no_nine
    (r46 s46 s48 t46 t47 t48 : Port)
    (A w46 w49 v46 v47 v48 v49 : Nat)
    (rl46 : r46.lo=A) (rd46 : r46.delay+A=4+r46.hi)
    (bs46 : s46.hi≤1) (up49 : w49≤14)
    (g46 : Step 2 r46 w46 9 s46)
    (g48 : Step 0 (⟨0,0,9⟩ : Port) 9 w49 s48)
    (f46 : Step 2 s46 v46 v47 t46)
    (f47 : Step 3 (⟨1,0,0⟩ : Port) v47 v48 t47)
    (f48 : Step 0 s48 v48 v49 t48) : False := by
  have br46 : r46.hi≤1 := g46.1.2.1
  have bl46 : r46.lo≤1 := g46.1.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g46 g48
  have lowerDelay : 4≤s46.delay := by
    have hbit : r46.hi=0 ∨ r46.hi=1 := by omega
    rcases hbit with hzero | hone <;> omega
  have lo48 : s48.lo=0 := by omega
  have hi48 : s48.hi=0 := by omega
  have upperDelay : s48.delay≤5 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f46 f47 f48
  have lower47 : 4≤v47 := by omega
  have upper47 : v47≤9 := by omega
  have lower48 : 9≤v48 := by omega
  have upper48 : v48≤5 := by omega
  omega

theorem b_one_zero50_low48_five_links
    (B : Branches) (p q r s t : Profile) (y z w v : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hfourth : Link r w s) (hfifth : Link s v t)
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0)
    (hlow : (q (at80 j 48)).hi=0) :
    (r (at80 j 48)=(⟨0,0,9⟩ : Port) ∧
      w (at80 j 47)=4 ∧ w (at80 j 48)=9 ∧
      s (at80 j 47)=(⟨0,0,0⟩ : Port) ∧ (s (at80 j 48)).hi=0) ∨
    (r (at80 j 48)=(⟨0,1,8⟩ : Port) ∧
      w (at80 j 47)=8 ∧ w (at80 j 48)=18 ∧
      s (at80 j 47)=(⟨0,1,0⟩ : Port)) := by
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  obtain ⟨_,_,_,_,_,rl46,rd46,modes⟩ :=
    b_one_zero50_low48_contact B p q r s y z w hfirst hsecond hthird
      hfourth hs j hB hzero hlow
  have next := b_one_five_links_zero_fifty B p q r s t y z w v
    hfirst hsecond hthird hfourth hfifth j hB hzero
  rcases modes with low | high
  · rcases low with ⟨r48,w48,sh48,choices⟩
    rcases choices with easy | bad
    · exact Or.inl ⟨r48,easy.1,w48,easy.2,sh48⟩
    · exfalso
      have phase46 : ((46 : Fin 80).val%4)=2 := by
        change (46 : Nat)%4=2
        decide +kernel
      have phase47 : ((47 : Fin 80).val%4)=3 := by
        change (47 : Nat)%4=3
        decide +kernel
      have phase48 : ((48 : Fin 80).val%4)=0 := by
        change (48 : Nat)%4=0
        decide +kernel
      have g46 : Step 2 (r (at80 j 46)) (w (at80 j 46)) 9
          (s (at80 j 46)) := by
        simpa only [phase46,bad.1] using
          (thirdSeamLinkAt r s w hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl))
      have g48 : Step 0 (⟨0,0,9⟩ : Port) 9 (w (at80 j 49))
          (s (at80 j 48)) := by
        simpa only [phase48,r48,w48] using
          (thirdSeamLinkAt r s w hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl))
      have f46 : Step 2 (s (at80 j 46)) (v (at80 j 46)) (v (at80 j 47))
          (t (at80 j 46)) := by
        simpa only [phase46] using
          (thirdSeamLinkAt s t v hfifth j (46 : Fin 80) (47 : Fin 80) (by rfl))
      have f47 : Step 3 (⟨1,0,0⟩ : Port) (v (at80 j 47)) (v (at80 j 48))
          (t (at80 j 47)) := by
        simpa only [phase47,bad.2] using
          (thirdSeamLinkAt s t v hfifth j (47 : Fin 80) (48 : Fin 80) (by rfl))
      have f48 : Step 0 (s (at80 j 48)) (v (at80 j 48)) (v (at80 j 49))
          (t (at80 j 48)) := by
        simpa only [phase48] using
          (thirdSeamLinkAt s t v hfifth j (48 : Fin 80) (49 : Fin 80) (by rfl))
      exact local_no_nine _ _ _ _ _ _ _ _ _ _ _ _ _ rl46 rd46
        (hs (at80 j 46)).2.1 next.coefficient49Upper g46 g48 f46 f47 f48
  · rcases high with ⟨r48,w48,w47,s47⟩
    exact Or.inr ⟨r48,w47,w48,s47⟩

end Rec0Rotation.CompactDonorZero50Low48Fifth
