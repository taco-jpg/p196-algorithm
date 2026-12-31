import CompactDonorLow30One38ModeTwoLow48
import CompactDonorZeroFiftyNextLink

/-! The actual49 constraint removes the fourth high48 choice on the
retained coefficient-two branch. The complete seven-Link chain is kept. -/
namespace Rec0Rotation.CompactDonorLow30One38ModeTwoTail49
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactDonorLow30One38ModeTwoZeroFifty
open Rec0Rotation.CompactDonorLow30One38ModeTwoLow48
open Rec0Rotation.CompactDonorZeroFiftyNextLink
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_charge_four (r s : Port) (w : Nat)
    (rl : r.lo=0) (rd : r.delay=4+r.hi)
    (h : Step 2 r w 8 s) (bs : s.hi≤1) :
    s.delay+s.lo=4+s.hi ∧ s.delay≤5 := by
  have br := h.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,rl] at h
  exact ⟨by omega,by omega⟩

private theorem local_high_contact
    (s46 s48 s49 t46 t47 t48 t49 : Port)
    (w49 w50 a46 a47 a48 a49 a50 : Nat)
    (ds46 : s46.delay≤5) (hs48 : s48.hi=1)
    (g48 : Step 0 (⟨0,1,8⟩ : Port) 18 w49 s48)
    (g49 : Step 1 (⟨0,1,0⟩ : Port) w49 w50 s49)
    (f46 : Step 2 s46 a46 a47 t46)
    (f47 : Step 3 (⟨0,1,0⟩ : Port) a47 a48 t47)
    (f48 : Step 0 s48 a48 a49 t48)
    (f49 : Step 1 s49 a49 a50 t49)
    (bt47 : t47.hi≤1) (bt48 : t48.hi≤1)
    (dt48 : t48.delay≤9) (bt49 : t49.hi≤1) :
    w49=9 ∧ a48=9 ∧ t48=(⟨1,1,9⟩ : Port) := by
  have bs49 := f49.1.2.1
  have bound47 : a47≤14 := by
    have h := f46
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    omega
  have bound48 : a48≤9 := by
    have h := f47
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hs48] at
    g48 g49 f48 f49
  have ea48 : a48=9 := by omega
  have ds48 : s48.delay=0 := by omega
  have ew49 : w49=9 := by omega
  have hs49 : s49.hi=1 := by omega
  have low49 : 9≤a49 := by omega
  exact ⟨ew49,ea48,zeroFiftyNextPortEq t48 1 1 9
    (by omega) (by omega) (by omega)⟩

private theorem local_high_impossible
    (s46 t46 t47 t48 u46 u47 u48 : Port)
    (a46 a47 b46 b47 b48 b49 : Nat)
    (charge : s46.delay+s46.lo=4+s46.hi)
    (et48 : t48=(⟨1,1,9⟩ : Port))
    (f46 : Step 2 s46 a46 a47 t46)
    (f47 : Step 3 (⟨0,1,0⟩ : Port) a47 9 t47)
    (n46 : Step 2 t46 b46 b47 u46)
    (n47 : Step 3 t47 b47 b48 u47)
    (n48 : Step 0 t48 b48 b49 u48)
    (bu47 : u47.hi≤1) (bu48 : u48.hi≤1) : False := by
  have bt46 := n46.1.2.1
  have bt47 := n47.1.2.1
  have eb48 : b48=18 := by
    have h := n48
    rw [et48] at h
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    omega
  have modes : a47=9 ∨ a47=14 := by
    have h := f47
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    omega
  rcases modes with ea47 | ea47
  · have et47 : t47=(⟨0,1,0⟩ : Port) := by
      have h := f47
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,ea47] at h
      exact zeroFiftyNextPortEq t47 0 1 0 (by omega) (by omega) (by omega)
    have h := n47
    rw [et47,eb48] at h
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    omega
  · have et46 : t46=(⟨0,1,0⟩ : Port) := by
      have h := f46
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,ea47] at h
      have ds46 : s46.delay=5 := by omega
      have ls46 : s46.lo=0 := by omega
      have hs46 : s46.hi=1 := by omega
      exact zeroFiftyNextPortEq t46 0 1 0 (by omega) (by omega) (by omega)
    have et47 : t47=(⟨1,1,0⟩ : Port) := by
      have h := f47
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,ea47] at h
      exact zeroFiftyNextPortEq t47 1 1 0 (by omega) (by omega) (by omega)
    have bound47 : b47≤9 := by
      have h := n46
      rw [et46] at h
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
      omega
    have h := n47
    rw [et47,eb48] at h
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    omega

private theorem local_low_readout
    (s48 t47 t48 : Port) (w49 a47 a48 a49 : Nat)
    (hs48 : s48.hi=0) (lower49 : 9≤w49) (upper49 : w49≤14)
    (g48 : Step 0 (⟨0,1,8⟩ : Port) 18 w49 s48)
    (f47 : Step 3 (⟨0,1,0⟩ : Port) a47 a48 t47)
    (f48 : Step 0 s48 a48 a49 t48)
    (bt47 : t47.hi≤1) (bt48 : t48.hi≤1) :
    s48.lo=1 ∧ s48.delay+8=w49 ∧
    a48+9=w49 ∧ a48≤5 ∧ 10≤a47 ∧ a47≤12 ∧
    t47=(⟨1,t47.hi,0⟩ : Port) ∧
    2*a47+t47.hi=w49+11 ∧ t48.lo=0 ∧
    a49=a48+t48.hi+t48.delay := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hs48] at g48 f47 f48
  have ls48 : s48.lo=1 := by omega
  have ds48 : s48.delay+8=w49 := by omega
  have eq48 : a48+9=w49 := by omega
  have bound48 : a48≤5 := by omega
  have low47 : 10≤a47 := by omega
  have up47 : a47≤12 := by omega
  have lt47 : t47.lo=1 := by omega
  have dt47 : t47.delay=0 := by omega
  exact ⟨ls48,ds48,eq48,bound48,low47,up47,
    zeroFiftyNextPortEq t47 1 t47.hi 0 lt47 rfl dt47,
    by omega,by omega,by omega⟩

theorem b_one_mode_two_zero50_tail49
    (B : Branches) (p q r s t u v : Profile) (x y z a b c : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hB : B j=1)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0)
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=1)
    (hmode : a (at80 j ⟨38,by omega⟩)=2)
    (hzero : (p (at80 j 50)).hi=0) :
    (s (at80 j 48)).hi=0 ∧ (s (at80 j 48)).lo=1 ∧
    (s (at80 j 48)).delay+8=z (at80 j 49) ∧
    a (at80 j 48)+9=z (at80 j 49) ∧ a (at80 j 48)≤5 ∧
    10≤a (at80 j 47) ∧ a (at80 j 47)≤12 ∧
    t (at80 j 47)=(⟨1,(t (at80 j 47)).hi,0⟩ : Port) ∧
    2*a (at80 j 47)+(t (at80 j 47)).hi=z (at80 j 49)+11 ∧
    (t (at80 j 48)).lo=0 ∧
    a (at80 j 49)=a (at80 j 48)+(t (at80 j 48)).hi+(t (at80 j 48)).delay := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rl46,rd46⟩ :=
    b_one_mode_two_zero_fifty B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hzero
  obtain ⟨r48,z47,z48,s47⟩ :=
    b_one_mode_two_zero50_forced_eight B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hzero
  have hread := b_one_zero_fifty B p q r x y hfirst hsecond hthird hr j hB hzero
  have hnext := b_one_five_links_zero_fifty B p q r s t x y z a
    hfirst hsecond hthird hfourth hfifth j hB hzero
  have phase46 : ((46 : Fin 80).val%4)=2 := by
    change (46 : Nat)%4=2
    decide +kernel
  have phase47 : ((47 : Fin 80).val%4)=3 := by
    change (47 : Nat)%4=3
    decide +kernel
  have phase48 : ((48 : Fin 80).val%4)=0 := by
    change (48 : Nat)%4=0
    decide +kernel
  have phase49 : ((49 : Fin 80).val%4)=1 := by
    change (49 : Nat)%4=1
    decide +kernel
  have g46 : Step 2 (r (at80 j 46)) (z (at80 j 46)) 8 (s (at80 j 46)) := by
    simpa only [phase46,z47] using
      (zeroFiftyNextLinkAt r s z hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  have g48 : Step 0 (⟨0,1,8⟩ : Port) 18 (z (at80 j 49)) (s (at80 j 48)) := by
    simpa only [phase48,r48,z48] using
      (zeroFiftyNextLinkAt r s z hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  have g49 : Step 1 (⟨0,1,0⟩ : Port) (z (at80 j 49))
      (z (at80 j 50)) (s (at80 j 49)) := by
    simpa only [phase49,hread.third49] using
      (zeroFiftyNextLinkAt r s z hfourth j (49 : Fin 80) (50 : Fin 80) (by rfl))
  have f46 : Step 2 (s (at80 j 46)) (a (at80 j 46))
      (a (at80 j 47)) (t (at80 j 46)) := by
    simpa only [phase46] using
      (zeroFiftyNextLinkAt s t a hfifth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  have f47 : Step 3 (⟨0,1,0⟩ : Port) (a (at80 j 47))
      (a (at80 j 48)) (t (at80 j 47)) := by
    simpa only [phase47,s47] using
      (zeroFiftyNextLinkAt s t a hfifth j (47 : Fin 80) (48 : Fin 80) (by rfl))
  have f48 : Step 0 (s (at80 j 48)) (a (at80 j 48))
      (a (at80 j 49)) (t (at80 j 48)) := by
    simpa only [phase48] using
      (zeroFiftyNextLinkAt s t a hfifth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  have f49 : Step 1 (s (at80 j 49)) (a (at80 j 49))
      (a (at80 j 50)) (t (at80 j 49)) := by
    simpa only [phase49] using
      (zeroFiftyNextLinkAt s t a hfifth j (49 : Fin 80) (50 : Fin 80) (by rfl))
  have n46 : Step 2 (t (at80 j 46)) (b (at80 j 46))
      (b (at80 j 47)) (u (at80 j 46)) := by
    simpa only [phase46] using
      (zeroFiftyNextLinkAt t u b hsixth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  have n47 : Step 3 (t (at80 j 47)) (b (at80 j 47))
      (b (at80 j 48)) (u (at80 j 47)) := by
    simpa only [phase47] using
      (zeroFiftyNextLinkAt t u b hsixth j (47 : Fin 80) (48 : Fin 80) (by rfl))
  have n48 : Step 0 (t (at80 j 48)) (b (at80 j 48))
      (b (at80 j 49)) (u (at80 j 48)) := by
    simpa only [phase48] using
      (zeroFiftyNextLinkAt t u b hsixth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  obtain ⟨charge,delayBound⟩ :=
    local_charge_four _ _ _ rl46 rd46 g46 (hs (at80 j 46)).2.1
  have sh48 : (s (at80 j 48)).hi=0 := by
    by_cases hz : (s (at80 j 48)).hi=0
    · exact hz
    · have bh := (hs (at80 j 48)).2.1
      have ho : (s (at80 j 48)).hi=1 := by omega
      obtain ⟨_,ea48,et48⟩ :=
        local_high_contact _ _ _ _ _ _ _ _ _ _ _ _ _ _
          delayBound ho g48 g49 f46 f47 f48 f49
          (ht (at80 j 47)).2.1 (ht (at80 j 48)).2.1
          (ht (at80 j 48)).2.2.1 (ht (at80 j 49)).2.1
      have f47' : Step 3 (⟨0,1,0⟩ : Port) (a (at80 j 47)) 9 (t (at80 j 47)) := by
        simpa only [ea48] using f47
      exact False.elim (local_high_impossible _ _ _ _ _ _ _ _ _ _ _ _ _
        charge et48 f46 f47' n46 n47 n48
        (hu (at80 j 47)).2.1 (hu (at80 j 48)).2.1)
  obtain ⟨sl48,sd48,ea48,ba48,la47,ua47,et47,balance,tl48,ea49⟩ :=
    local_low_readout _ _ _ _ _ _ _ sh48
      hnext.coefficient49Lower hnext.coefficient49Upper
      g48 f47 f48 (ht (at80 j 47)).2.1 (ht (at80 j 48)).2.1
  exact ⟨sh48,sl48,sd48,ea48,ba48,la47,ua47,et47,balance,tl48,ea49⟩

end Rec0Rotation.CompactDonorLow30One38ModeTwoTail49
