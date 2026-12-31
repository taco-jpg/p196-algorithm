import CompactDonorZero50High48Sixth

/-! The actual49 input closes the retained high48 branch.
Six supplied Links force a nonbinary final high at47. A seventh
supplied Link therefore forces the actual second high at48 to zero. -/
namespace Rec0Rotation.CompactDonorZero50High48Seventh
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactDonorZero50High48Sixth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_odd_nine (s : Port) (y : Nat)
    (h : Step 1 (⟨0,1,0⟩ : Port) 9 y s) (hs : s.hi≤1) :
    s=(⟨0,1,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  exact thirdSeamPortEq s 0 1 0 (by omega) (by omega) (by omega)

private theorem local_grow_nine (t : Port) (x : Nat)
    (h : Step 2 (⟨0,1,0⟩ : Port) x 9 t) (ht : t.hi≤1) :
    t=(⟨0,1,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  exact thirdSeamPortEq t 0 1 0 (by omega) (by omega) (by omega)

private theorem local_input_lower (t : Port) (x y : Nat)
    (h : Step 1 (⟨0,1,0⟩ : Port) x y t) (ht : t.hi≤1) :
    9≤x := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  omega

private theorem local_nonbinary_high
    (t48 u46 u47 u48 : Port) (x46 x47 x48 x49 : Nat)
    (hl : t48.lo=0) (hd : 8≤t48.delay)
    (h46 : Step 2 (⟨0,1,0⟩ : Port) x46 x47 u46)
    (h47 : Step 3 (⟨1,1,0⟩ : Port) x47 x48 u47)
    (h48 : Step 0 t48 x48 x49 u48) :
    2≤u47.hi := by
  by_cases hu : u47.hi≤1
  · simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h46 h47 h48
    have hx : x47≤9 := by omega
    have hz : x48=0 := by omega
    omega
  · omega

/-- Final target validity is not assumed. The stated high belongs to
the actual target u of the supplied sixth Link. -/
theorem b_one_zero50_high48_sixth_nonbinary
    (B : Branches) (p q r s t u : Profile) (y z w v x : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hfourth : Link r w s) (hfifth : Link s v t) (hsixth : Link t x u)
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0)
    (hhigh : (q (at80 j 48)).hi=1) :
    2≤(u (at80 j 47)).hi := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  have hread := b_one_zero_fifty B p q r y z hfirst hsecond hthird hr j hB hzero
  obtain ⟨_,_,_,_,_,s46,_,_,_,w49,v47,_,t47,tl48,v49⟩ :=
    b_one_zero50_high48_six_links B p q r s t u y z w v x
      hfirst hsecond hthird hfourth hfifth hsixth j hB hzero hhigh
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
  have g49 : Step 1 (⟨0,1,0⟩ : Port) 9 (w (at80 j 50)) (s (at80 j 49)) := by
    simpa only [phase49,hread.third49,w49] using
      (thirdSeamLinkAt r s w hfourth j (49 : Fin 80) (50 : Fin 80)
        (by change (49 : Nat)+1=50; omega))
  have s49 := local_odd_nine _ _ g49 (hs (at80 j 49)).2.1
  have f46 : Step 2 (⟨0,1,0⟩ : Port) (v (at80 j 46)) 9 (t (at80 j 46)) := by
    simpa only [phase46,s46,v47] using
      (thirdSeamLinkAt s t v hfifth j (46 : Fin 80) (47 : Fin 80)
        (by change (46 : Nat)+1=47; omega))
  have t46 := local_grow_nine _ _ f46 (ht (at80 j 46)).2.1
  have f49 : Step 1 (⟨0,1,0⟩ : Port) (v (at80 j 49))
      (v (at80 j 50)) (t (at80 j 49)) := by
    simpa only [phase49,s49] using
      (thirdSeamLinkAt s t v hfifth j (49 : Fin 80) (50 : Fin 80)
        (by change (49 : Nat)+1=50; omega))
  have vl49 : 9≤v (at80 j 49) :=
    local_input_lower _ _ _ f49 (ht (at80 j 49)).2.1
  have td48 : 8≤(t (at80 j 48)).delay := by
    have th48 := (ht (at80 j 48)).2.1
    omega
  have n46 : Step 2 (⟨0,1,0⟩ : Port) (x (at80 j 46))
      (x (at80 j 47)) (u (at80 j 46)) := by
    simpa only [phase46,t46] using
      (thirdSeamLinkAt t u x hsixth j (46 : Fin 80) (47 : Fin 80)
        (by change (46 : Nat)+1=47; omega))
  have n47 : Step 3 (⟨1,1,0⟩ : Port) (x (at80 j 47))
      (x (at80 j 48)) (u (at80 j 47)) := by
    simpa only [phase47,t47] using
      (thirdSeamLinkAt t u x hsixth j (47 : Fin 80) (48 : Fin 80)
        (by change (47 : Nat)+1=48; omega))
  have n48 : Step 0 (t (at80 j 48)) (x (at80 j 48))
      (x (at80 j 49)) (u (at80 j 48)) := by
    simpa only [phase48] using
      (thirdSeamLinkAt t u x hsixth j (48 : Fin 80) (49 : Fin 80)
        (by change (48 : Nat)+1=49; omega))
  exact local_nonbinary_high _ _ _ _ _ _ _ _ tl48 td48 n46 n47 n48

/-- The seventh supplied Link supplies validity of u. No value of the
second-target high48 is chosen in the premises. -/
theorem b_one_seven_links_zero50_low48
    (B : Branches) (p q r s t u a : Profile) (y z w v x c : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hfourth : Link r w s) (hfifth : Link s v t) (hsixth : Link t x u)
    (hseventh : Link u c a)
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0) :
    (q (at80 j 48)).hi=0 := by
  by_cases hz : (q (at80 j 48)).hi=0
  · exact hz
  · have qb := (hthird (at80 j 48)).1.2.1
    have qh : (q (at80 j 48)).hi=1 := by omega
    have uh := b_one_zero50_high48_sixth_nonbinary B p q r s t u y z w v x
      hfirst hsecond hthird hfourth hfifth hsixth j hB hzero qh
    have ub := (hseventh (at80 j 47)).1.2.1
    omega

end Rec0Rotation.CompactDonorZero50High48Seventh
