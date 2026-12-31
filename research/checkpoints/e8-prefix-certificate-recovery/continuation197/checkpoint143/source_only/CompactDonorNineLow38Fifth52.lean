import CompactDonorNineLow38RightWindow

/-! The actual fourth/fifth52 balance retains the shared low quotient.
The z53=9 specialization has both original source-high alternatives;
neither alternative is selected in the universal balance. -/
namespace Rec0Rotation.CompactDonorNineLow38Fifth52
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorNineLow38RightWindow
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_fifth52_balance
    (s52 t52 : Port) (a52 a53 z53 : Nat)
    (f52 : Step 0 (⟨1,1,7⟩ : Port) 16 z53 s52)
    (g52 : Step 0 s52 a52 a53 t52)
    (bs52 : s52.hi≤1) (bt52 : t52.hi≤1) :
    s52.lo=1 ∧ z53=6+s52.hi+s52.delay ∧
    z53+10*t52.lo=7+a52+s52.hi := by
  have lowQuotient:=g52.2.2.2.1
  have originalEmit:=g52.2.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f52
  have ls52 : s52.lo=1 := by omega
  have relation : z53=6+s52.hi+s52.delay := by omega
  change (a52+s52.lo)/10=t52.lo at lowQuotient
  change (a52+s52.lo)%10=s52.delay at originalEmit
  rw [ls52] at lowQuotient originalEmit
  exact ⟨ls52,relation,by omega⟩

private theorem local_nine52
    (k h49 h51 : Nat) (s52 t52 : Port) (a52 a53 : Nat)
    (bk : k≤3) (bh49 : h49≤1) (bh51 : h51≤1)
    (entry : a52=1+4*k+2*h49+h51)
    (f52 : Step 0 (⟨1,1,7⟩ : Port) 16 9 s52)
    (g52 : Step 0 s52 a52 a53 t52)
    (bs52 : s52.hi≤1) (bt52 : t52.hi≤1) :
    (k=0 ∧ h49=0 ∧ h51=1 ∧ a52=2 ∧
      s52=(⟨1,0,3⟩ : Port) ∧ t52.lo=0) ∨
    (k=2 ∧ h49=1 ∧ h51=0 ∧ a52=11 ∧
      s52=(⟨1,1,2⟩ : Port) ∧ t52.lo=1) := by
  have hs : s52.hi=0 ∨ s52.hi=1 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f52 g52
  have ls52 : s52.lo=1 := by omega
  have ds52 : s52.delay+s52.hi=3 := by omega
  rcases hs with zero | one
  · have ea52 : a52=2 := by omega
    exact Or.inl ⟨by omega,by omega,by omega,ea52,
      lowThirtyPortEq _ 1 0 3 ls52 zero (by omega),by omega⟩
  · have ea52 : a52=11 := by omega
    exact Or.inr ⟨by omega,by omega,by omega,ea52,
      lowThirtyPortEq _ 1 1 2 ls52 one (by omega),by omega⟩

theorem b_one_one38_nine_low38_fifth52_balance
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
    (s (at80 j 52)).lo=1 ∧
    z (at80 j 53)=6+(s (at80 j 52)).hi+(s (at80 j 52)).delay ∧
    z (at80 j 53)+10*(t (at80 j 52)).lo=
      8+4*b (at80 j 48)+2*(t (at80 j 49)).hi+
        (t (at80 j 51)).hi+(s (at80 j 52)).hi := by
  obtain ⟨_,_,_,_,small48,_,_,_,_,_,_,_,_,_,_,_,_,_,ez52,_,ea52,er52,_,_⟩ :=
    b_one_one38_nine_low38_right_window B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail
  have phase52 : (52 : Fin 80).val%4=0 := by
    change (52 : Nat)%4=0
    decide +kernel
  have f4_52 : Step 0 (⟨1,1,7⟩ : Port) 16 (z (at80 j 53)) (s (at80 j 52)) := by
    simpa only [phase52,er52,ez52] using
      (lowThirtyLinkAt _ _ _ hfourth j (52 : Fin 80) (53 : Fin 80) (by rfl))
  have f5_52 : Step 0 (s (at80 j 52)) (a (at80 j 52)) (a (at80 j 53)) (t (at80 j 52)) := by
    simpa only [phase52] using
      (lowThirtyLinkAt _ _ _ hfifth j (52 : Fin 80) (53 : Fin 80) (by rfl))
  obtain ⟨ls52,balance,carry_balance⟩ :=
    local_fifth52_balance (f52 := f4_52) (g52 := f5_52)
      (bs52 := (hfifth (at80 j 52)).1.2.1)
      (bt52 := (hsixth (at80 j 52)).1.2.1)
  exact ⟨ls52,balance,by omega⟩

theorem b_one_one38_nine_low38_nine52_modes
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
    (htail : Joined cs v (fun i => portFamily i.val (E i)))
    (hz : z (at80 j 53)=9) :
    (b (at80 j 48)=0 ∧ (t (at80 j 49)).hi=0 ∧
      (t (at80 j 51)).hi=1 ∧ a (at80 j 52)=2 ∧
      s (at80 j 52)=(⟨1,0,3⟩ : Port) ∧ (t (at80 j 52)).lo=0) ∨
    (b (at80 j 48)=2 ∧ (t (at80 j 49)).hi=1 ∧
      (t (at80 j 51)).hi=0 ∧ a (at80 j 52)=11 ∧
      s (at80 j 52)=(⟨1,1,2⟩ : Port) ∧ (t (at80 j 52)).lo=1) := by
  obtain ⟨_,_,_,_,small48,_,_,_,_,_,_,_,_,_,_,_,_,_,ez52,_,ea52,er52,_,_⟩ :=
    b_one_one38_nine_low38_right_window B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail
  have phase52 : (52 : Fin 80).val%4=0 := by
    change (52 : Nat)%4=0
    decide +kernel
  have f4_52 : Step 0 (⟨1,1,7⟩ : Port) 16 9 (s (at80 j 52)) := by
    simpa only [phase52,er52,ez52,hz] using
      (lowThirtyLinkAt _ _ _ hfourth j (52 : Fin 80) (53 : Fin 80) (by rfl))
  have f5_52 : Step 0 (s (at80 j 52)) (a (at80 j 52)) (a (at80 j 53)) (t (at80 j 52)) := by
    simpa only [phase52] using
      (lowThirtyLinkAt _ _ _ hfifth j (52 : Fin 80) (53 : Fin 80) (by rfl))
  exact local_nine52
    (bk := small48) (bh49 := (hsixth (at80 j 49)).1.2.1)
    (bh51 := (hsixth (at80 j 51)).1.2.1) (entry := ea52)
    (f52 := f4_52) (g52 := f5_52)
    (bs52 := (hfifth (at80 j 52)).1.2.1)
    (bt52 := (hsixth (at80 j 52)).1.2.1)

#print axioms b_one_one38_nine_low38_fifth52_balance
#print axioms b_one_one38_nine_low38_nine52_modes
end Rec0Rotation.CompactDonorNineLow38Fifth52
