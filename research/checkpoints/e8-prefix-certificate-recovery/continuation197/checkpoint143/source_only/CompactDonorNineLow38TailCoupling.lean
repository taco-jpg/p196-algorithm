import CompactDonorNineLow38RightWindow

/-! The actual third and fourth columns couple the two remaining carries
at phases53 and55. Every conclusion uses the supplied profiles and the
same terminal Joined witness. No c44 branch is selected. -/
namespace Rec0Rotation.CompactDonorNineLow38TailCoupling
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactDonorNineLow38RightWindow
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_lower53
    (s52 : Port) (z53 : Nat)
    (f52 : Step 0 (⟨1,1,7⟩ : Port) 16 z53 s52)
    (bs52 : s52.hi≤1) : 6≤z53 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f52
  omega

private theorem local_third54_55
    (e : Nat) (r54 r55 : Port) (y54 y55 y56 : Nat)
    (be : e≤1) (entry : y54=7+e)
    (f54 : Step 2 (⟨1,0,0⟩ : Port) y54 y55 r54)
    (f55 : Step 3 (⟨0,0,0⟩ : Port) y55 y56 r55)
    (br54 : r54.hi≤1) (br55 : r55.hi≤1) :
    r54.lo=0 ∧ r54.delay=7+e+r54.hi ∧
    y55=8+e ∧ r55.lo=0 ∧ r55.delay=0 ∧
    e+r55.hi≤1 ∧ y56=16+2*e+r55.hi := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f54 f55
  have upper54 : y54≤8 := by omega
  have eq55 : y55=8+e := by omega
  have upper55 : y55≤9 := by omega
  have sum_bits : e+r55.hi≤1 := by omega
  exact ⟨by omega,by omega,eq55,by omega,by omega,sum_bits,by omega⟩

private theorem local_zero53
    (r54 s53 s54 : Port) (z53 z54 z55 : Nat)
    (lower53 : 6≤z53) (lr54 : r54.lo=0)
    (dr54 : r54.delay=7+r54.hi)
    (f53 : Step 1 (⟨1,0,0⟩ : Port) z53 z54 s53)
    (f54 : Step 2 r54 z54 z55 s54)
    (bs53 : s53.hi≤1) (bs54 : s54.hi≤1) : 11≤z55 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f53 f54
  have upper53 : z53≤9 := by omega
  have gap54 : z54=9 ∨ 13≤z54 := by
    by_cases nine : z53=9
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rcases gap54 with nine | high
  · omega
  · have hr54 : r54.hi=1 := by omega
    omega

private theorem local_high55
    (r55 s55 : Port) (z55 z56 : Nat)
    (lower55 : 11≤z55)
    (f55 : Step 3 r55 z55 z56 s55) : r55.hi=1 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f55
  omega

private theorem local_high53_modes
    (r54 s53 s54 s55 : Port) (z53 z54 z55 z56 : Nat)
    (lr54 : r54.lo=0) (dr54 : r54.delay=8+r54.hi)
    (f53 : Step 1 (⟨1,1,0⟩ : Port) z53 z54 s53)
    (f54 : Step 2 r54 z54 z55 s54)
    (f55 : Step 3 (⟨0,0,0⟩ : Port) z55 z56 s55)
    (bs53 : s53.hi≤1) (bs54 : s54.hi≤1) (bs55 : s55.hi≤1) :
    (z53=9 ∧ z54=0 ∧ z55=8 ∧ r54=(⟨0,0,8⟩ : Port)) ∨
    (z53=10 ∧ z54=1 ∧ z55=9 ∧ r54=(⟨0,0,8⟩ : Port)) ∨
    (z53=14 ∧ z54=10 ∧ z55=9 ∧ r54=(⟨0,1,9⟩ : Port)) := by
  have bit54 : r54.hi=0 ∨ r54.hi=1 := by
    have h:=f54.1.2.1
    omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f53 f54 f55
  have upper55 : z55≤9 := by omega
  have choices54 : z54=0 ∨ z54=1 ∨ z54=10 := by
    rcases bit54 with low | high <;> omega
  rcases choices54 with zero | one | ten
  · exact Or.inl ⟨by omega,zero,by omega,
      lowThirtyPortEq _ 0 0 8 lr54 (by omega) (by omega)⟩
  · exact Or.inr (Or.inl ⟨by omega,one,by omega,
      lowThirtyPortEq _ 0 0 8 lr54 (by omega) (by omega)⟩)
  · exact Or.inr (Or.inr ⟨by omega,ten,by omega,
      lowThirtyPortEq _ 0 1 9 lr54 (by omega) (by omega)⟩)

private theorem local_56
    (e : Nat) (q56 r56 : Port) (y56 y57 : Nat)
    (be : e≤1) (entry : y56=17+e) (lq56 : q56.lo=1)
    (f56 : Step 0 q56 y56 y57 r56) (br56 : r56.hi≤1) :
    q56=(⟨1,1,8+e⟩ : Port) ∧ r56.lo=1 ∧
    y57=7+e+r56.hi+r56.delay := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f56
  have hq56 : q56.hi=1 := by omega
  have dq56 : q56.delay=8+e := by omega
  exact ⟨lowThirtyPortEq _ 1 1 (8+e) lq56 hq56 dq56,by omega,by omega⟩


theorem b_one_one38_nine_low38_tail_coupling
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
    (hmode : a (at80 j ⟨38,by omega⟩)≠2)
    (hnine : z (at80 j ⟨41,by omega⟩)=9)
    (h8 : b (at80 j ⟨39,by omega⟩)=8)
    (hK0 : (t (at80 j ⟨38,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    r (at80 j 53)=(⟨1,(r (at80 j 53)).hi,0⟩ : Port) ∧
    y (at80 j 54)=7+(r (at80 j 53)).hi ∧
    (r (at80 j 54)).lo=0 ∧
    (r (at80 j 54)).delay=7+(r (at80 j 53)).hi+(r (at80 j 54)).hi ∧
    y (at80 j 55)=8+(r (at80 j 53)).hi ∧
    (r (at80 j 53)).hi+(r (at80 j 55)).hi=1 ∧
    y (at80 j 56)=17+(r (at80 j 53)).hi ∧
    q (at80 j 56)=(⟨1,1,8+(r (at80 j 53)).hi⟩ : Port) ∧
    (r (at80 j 56)).lo=1 ∧
    y (at80 j 57)=7+(r (at80 j 53)).hi+(r (at80 j 56)).hi+
      (r (at80 j 56)).delay ∧
    ((r (at80 j 53)).hi=0 → 11≤z (at80 j 55)) ∧
    ((r (at80 j 53)).hi=1 →
      (z (at80 j 53)=9 ∧ z (at80 j 54)=0 ∧ z (at80 j 55)=8 ∧
        r (at80 j 54)=(⟨0,0,8⟩ : Port)) ∨
      (z (at80 j 53)=10 ∧ z (at80 j 54)=1 ∧ z (at80 j 55)=9 ∧
        r (at80 j 54)=(⟨0,0,8⟩ : Port)) ∨
      (z (at80 j 53)=14 ∧ z (at80 j 54)=10 ∧ z (at80 j 55)=9 ∧
        r (at80 j 54)=(⟨0,1,9⟩ : Port))) ∧
    ((r (at80 j 53)=(⟨1,0,0⟩ : Port) ∧
        r (at80 j 55)=(⟨0,1,0⟩ : Port) ∧
        y (at80 j 56)=17 ∧ q (at80 j 56)=(⟨1,1,8⟩ : Port)) ∨
     (r (at80 j 53)=(⟨1,1,0⟩ : Port) ∧
        r (at80 j 55)=(⟨0,0,0⟩ : Port) ∧
        y (at80 j 56)=18 ∧ q (at80 j 56)=(⟨1,1,9⟩ : Port))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ez52,_,_,er52,ey53,eq54⟩ :=
    b_one_one38_nine_low38_right_window B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail
  have hp50 := (b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine E cs htail).1
  have seam := b_one_zero_fifty B p q r x y hfirst hsecond hthird
    (fun i => (hfourth i).1) j hB hp50
  have be : (r (at80 j 53)).hi≤1 := (hfourth (at80 j 53)).1.2.1
  have er53 : r (at80 j 53)=(⟨1,(r (at80 j 53)).hi,0⟩ : Port) :=
    lowThirtyPortEq _ 1 _ 0 seam.thirdLow53 rfl seam.thirdDelay53
  have ey54 : y (at80 j 54)=7+(r (at80 j 53)).hi := by
    have h:=seam.coefficient54Relation
    omega
  have phase52 : (52 : Fin 80).val%4=0 := by
    change (52 : Nat)%4=0
    decide +kernel
  have phase53 : (53 : Fin 80).val%4=1 := by
    change (53 : Nat)%4=1
    decide +kernel
  have phase54 : (54 : Fin 80).val%4=2 := by
    change (54 : Nat)%4=2
    decide +kernel
  have phase55 : (55 : Fin 80).val%4=3 := by
    change (55 : Nat)%4=3
    decide +kernel
  have phase56 : (56 : Fin 80).val%4=0 := by
    change (56 : Nat)%4=0
    decide +kernel
  have f4_52 : Step 0 (⟨1,1,7⟩ : Port) 16 (z (at80 j 53)) (s (at80 j 52)) := by
    simpa only [phase52,er52,ez52] using
      (lowThirtyLinkAt _ _ _ hfourth j (52 : Fin 80) (53 : Fin 80) (by rfl))
  have f3_54 : Step 2 (⟨1,0,0⟩ : Port) (y (at80 j 54)) (y (at80 j 55)) (r (at80 j 54)) := by
    simpa only [phase54,eq54] using
      (lowThirtyLinkAt _ _ _ hthird j (54 : Fin 80) (55 : Fin 80) (by rfl))
  have f3_55 : Step 3 (⟨0,0,0⟩ : Port) (y (at80 j 55)) (y (at80 j 56)) (r (at80 j 55)) := by
    simpa only [phase55,seam.second55] using
      (lowThirtyLinkAt _ _ _ hthird j (55 : Fin 80) (56 : Fin 80) (by rfl))
  have f4_53 : Step 1 (r (at80 j 53)) (z (at80 j 53)) (z (at80 j 54)) (s (at80 j 53)) := by
    simpa only [phase53] using
      (lowThirtyLinkAt _ _ _ hfourth j (53 : Fin 80) (54 : Fin 80) (by rfl))
  have f4_54 : Step 2 (r (at80 j 54)) (z (at80 j 54)) (z (at80 j 55)) (s (at80 j 54)) := by
    simpa only [phase54] using
      (lowThirtyLinkAt _ _ _ hfourth j (54 : Fin 80) (55 : Fin 80) (by rfl))
  have f4_55 : Step 3 (r (at80 j 55)) (z (at80 j 55)) (z (at80 j 56)) (s (at80 j 55)) := by
    simpa only [phase55] using
      (lowThirtyLinkAt _ _ _ hfourth j (55 : Fin 80) (56 : Fin 80) (by rfl))
  have f3_56 : Step 0 (q (at80 j 56)) (y (at80 j 56)) (y (at80 j 57)) (r (at80 j 56)) := by
    simpa only [phase56] using
      (lowThirtyLinkAt _ _ _ hthird j (56 : Fin 80) (57 : Fin 80) (by rfl))
  have lower53 : 6≤z (at80 j 53) :=
    local_lower53 (f52 := f4_52) (bs52 := (hfifth (at80 j 52)).1.2.1)
  obtain ⟨lr54,dr54,ey55,lr55,dr55,sum_bound,relation56⟩ :=
    local_third54_55 (be := be) (entry := ey54) (f54 := f3_54) (f55 := f3_55)
      (br54 := (hfourth (at80 j 54)).1.2.1)
      (br55 := (hfourth (at80 j 55)).1.2.1)
  have zeroBranch : (r (at80 j 53)).hi=0 → 11≤z (at80 j 55) := by
    intro hz
    have er53zero : r (at80 j 53)=(⟨1,0,0⟩ : Port) := by
      simpa only [hz] using er53
    have f53zero : Step 1 (⟨1,0,0⟩ : Port)
        (z (at80 j 53)) (z (at80 j 54)) (s (at80 j 53)) := by
      simpa only [er53zero] using f4_53
    have dr54zero : (r (at80 j 54)).delay=7+(r (at80 j 54)).hi := by omega
    exact local_zero53 (lower53 := lower53) (lr54 := lr54) (dr54 := dr54zero)
      (f53 := f53zero) (f54 := f4_54)
      (bs53 := (hfifth (at80 j 53)).1.2.1)
      (bs54 := (hfifth (at80 j 54)).1.2.1)
  have sum_bits : (r (at80 j 53)).hi+(r (at80 j 55)).hi=1 := by
    by_cases hz : (r (at80 j 53)).hi=0
    · have h := local_high55 (lower55 := zeroBranch hz) (f55 := f4_55)
      omega
    · omega
  have ey56 : y (at80 j 56)=17+(r (at80 j 53)).hi := by omega
  obtain ⟨eq56,lr56,ey57⟩ :=
    local_56 (be := be) (entry := ey56) (lq56 := seam.secondLow56)
      (f56 := f3_56) (br56 := (hfourth (at80 j 56)).1.2.1)
  have highBranch : (r (at80 j 53)).hi=1 →
      (z (at80 j 53)=9 ∧ z (at80 j 54)=0 ∧ z (at80 j 55)=8 ∧
        r (at80 j 54)=(⟨0,0,8⟩ : Port)) ∨
      (z (at80 j 53)=10 ∧ z (at80 j 54)=1 ∧ z (at80 j 55)=9 ∧
        r (at80 j 54)=(⟨0,0,8⟩ : Port)) ∨
      (z (at80 j 53)=14 ∧ z (at80 j 54)=10 ∧ z (at80 j 55)=9 ∧
        r (at80 j 54)=(⟨0,1,9⟩ : Port)) := by
    intro he
    have h55zero : (r (at80 j 55)).hi=0 := by omega
    have er53high : r (at80 j 53)=(⟨1,1,0⟩ : Port) := by
      simpa only [he] using er53
    have er55zero : r (at80 j 55)=(⟨0,0,0⟩ : Port) :=
      lowThirtyPortEq _ 0 0 0 lr55 h55zero dr55
    have f53high : Step 1 (⟨1,1,0⟩ : Port)
        (z (at80 j 53)) (z (at80 j 54)) (s (at80 j 53)) := by
      simpa only [er53high] using f4_53
    have f55zero : Step 3 (⟨0,0,0⟩ : Port)
        (z (at80 j 55)) (z (at80 j 56)) (s (at80 j 55)) := by
      simpa only [er55zero] using f4_55
    have dr54high : (r (at80 j 54)).delay=8+(r (at80 j 54)).hi := by omega
    exact local_high53_modes (lr54 := lr54) (dr54 := dr54high)
      (f53 := f53high) (f54 := f4_54) (f55 := f55zero)
      (bs53 := (hfifth (at80 j 53)).1.2.1)
      (bs54 := (hfifth (at80 j 54)).1.2.1)
      (bs55 := (hfifth (at80 j 55)).1.2.1)
  have correlated :
      (r (at80 j 53)=(⟨1,0,0⟩ : Port) ∧
        r (at80 j 55)=(⟨0,1,0⟩ : Port) ∧
        y (at80 j 56)=17 ∧ q (at80 j 56)=(⟨1,1,8⟩ : Port)) ∨
      (r (at80 j 53)=(⟨1,1,0⟩ : Port) ∧
        r (at80 j 55)=(⟨0,0,0⟩ : Port) ∧
        y (at80 j 56)=18 ∧ q (at80 j 56)=(⟨1,1,9⟩ : Port)) := by
    by_cases hz : (r (at80 j 53)).hi=0
    · have h55one : (r (at80 j 55)).hi=1 := by omega
      exact Or.inl ⟨by simpa only [hz] using er53,
        lowThirtyPortEq _ 0 1 0 lr55 h55one dr55,
        by omega,by simpa only [hz,Nat.add_zero] using eq56⟩
    · have he : (r (at80 j 53)).hi=1 := by omega
      have h55zero : (r (at80 j 55)).hi=0 := by omega
      exact Or.inr ⟨by simpa only [he] using er53,
        lowThirtyPortEq _ 0 0 0 lr55 h55zero dr55,
        by omega,by simpa only [he] using eq56⟩
  exact ⟨er53,ey54,lr54,dr54,ey55,sum_bits,ey56,eq56,lr56,ey57,
    zeroBranch,highBranch,correlated⟩

#print axioms b_one_one38_nine_low38_tail_coupling
end Rec0Rotation.CompactDonorNineLow38TailCoupling
