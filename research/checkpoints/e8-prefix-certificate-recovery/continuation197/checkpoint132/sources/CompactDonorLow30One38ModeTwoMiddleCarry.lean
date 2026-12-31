import CompactDonorLow30One38ModeTwoLow48

/-! Actual middle carries of the coefficient-two C1/zero-H50 branch.
The phase46 high field remains the same original source carry. -/
namespace Rec0Rotation.CompactDonorLow30One38ModeTwoMiddleCarry
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38ModeTwo
open Rec0Rotation.CompactDonorLow30One38ModeTwoZeroFifty
open Rec0Rotation.CompactDonorLow30One38ModeTwoLow48
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_fourth_middle
    (r46 s44 s45 s46 : Port) (z44 z45 z46 : Nat)
    (lr46 : r46.lo=0) (dr46 : r46.delay=4+r46.hi)
    (bs44 : s44.hi≤1) (bs45 : s45.hi≤1) (bs46 : s46.hi≤1)
    (g44 : Step 0 (⟨0,1,0⟩ : Port) z44 z45 s44)
    (g45 : Step 1 (⟨0,0,0⟩ : Port) z45 z46 s45)
    (g46 : Step 2 r46 z46 8 s46) :
    z45=2+4*r46.hi ∧ z46=4+9*r46.hi ∧
    s45=(⟨0,r46.hi,0⟩ : Port) ∧ s44.lo=1 ∧
    s44.delay+s44.hi=2+4*r46.hi ∧
    s46.lo=r46.hi ∧ s46.delay+r46.hi=4+s46.hi := by
  have br46:=g46.1.2.1
  have carry44:=g44.2.2.2.2.1
  have carry45:=g45.2.2.2.2.1
  have carry46:=g46.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lr46]
    at g44 g45 g46
  have casesF : r46.hi=0 ∨ r46.hi=1 := by omega
  have ez46 : z46=4+9*r46.hi := by
    rcases casesF with f0 | f1 <;> omega
  have sh45 : s45.hi=r46.hi := by
    rcases casesF with f0 | f1 <;> omega
  have ez45 : z45=2+4*r46.hi := by omega
  have ez44 : z44=10 := by omega
  have sl46 : s46.lo=r46.hi := by
    rcases casesF with f0 | f1 <;> omega
  have sd46 : s46.delay+r46.hi=4+s46.hi := by
    rcases casesF with f0 | f1 <;> omega
  exact ⟨ez45,ez46,lowThirtyPortEq s45 0 r46.hi 0
      (by omega) sh45 (by omega),by omega,by omega,sl46,sd46⟩

private theorem local_fifth_middle
    (F : Nat) (s42 s44 t42 t43 t44 : Port) (a42 a43 a44 a45 : Nat)
    (bF : F≤1)
    (ls42 : s42.lo=0) (ds42 : s42.delay=2+s42.hi)
    (ls44 : s44.lo=1) (ds44 : s44.delay+s44.hi=2+4*F)
    (bt43 : t43.hi≤1) (bt44 : t44.hi≤1)
    (f42 : Step 2 s42 a42 a43 t42)
    (f43 : Step 3 (⟨0,1,0⟩ : Port) a43 a44 t43)
    (f44 : Step 0 s44 a44 a45 t44) :
    s44=(⟨1,0,2+4*F⟩ : Port) ∧
    a44=1+4*F ∧ a43=10+2*F ∧ t43=(⟨1,1,0⟩ : Port) := by
  have bs42:=f42.1.2.1
  have bs44:=f44.1.2.1
  have carry42:=f42.2.2.2.2.1
  have carry43:=f43.2.2.2.2.1
  have carry44:=f44.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,ls42,ls44,ds42]
    at f42 f43 f44
  have upper43 : a43≤12 := by omega
  have lower43 : 9≤a43 := by omega
  have ne9 : a43≠9 := by
    intro h9
    have equal44 : a44=9 := by omega
    have zeroDelay : s44.delay=0 := by omega
    omega
  have ten43 : 10≤a43 := by omega
  have upper44 : a44≤5 := by omega
  have zeroHigh : s44.hi=0 := by omega
  have equal44 : a44=1+4*F := by omega
  have casesF : F=0 ∨ F=1 := by omega
  have high43 : t43.hi=1 := by
    rcases casesF with f0 | f1 <;> omega
  have equal43 : a43=10+2*F := by omega
  exact ⟨lowThirtyPortEq s44 1 0 (2+4*F) ls44 zeroHigh (by omega),
    equal44,equal43,lowThirtyPortEq t43 1 1 0 (by omega) high43 (by omega)⟩

theorem b_one_mode_two_zero50_middle_carries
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
    z (at80 j 45)=2+4*(r (at80 j 46)).hi ∧
    z (at80 j 46)=4+9*(r (at80 j 46)).hi ∧
    s (at80 j 45)=(⟨0,(r (at80 j 46)).hi,0⟩ : Port) ∧
    s (at80 j 44)=(⟨1,0,2+4*(r (at80 j 46)).hi⟩ : Port) ∧
    (s (at80 j 46)).lo=(r (at80 j 46)).hi ∧
    (s (at80 j 46)).delay+(r (at80 j 46)).hi=4+(s (at80 j 46)).hi ∧
    a (at80 j 44)=1+4*(r (at80 j 46)).hi ∧
    a (at80 j 43)=10+2*(r (at80 j 46)).hi ∧
    t (at80 j 43)=(⟨1,1,0⟩ : Port) := by
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  obtain ⟨es40,es41,es43,er44,_,_,_,_,_,er45,_,lr46,dr46⟩ :=
    b_one_mode_two_zero_fifty B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hzero
  have eight := b_one_mode_two_zero50_forced_eight B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero
  have ez47 := eight.2.1
  have index40 : (⟨40,by omega⟩ : Fin 80)=(40 : Fin 80) := by
    apply Fin.ext
    change (40 : Nat)=(40 : Fin 80).val
    decide +kernel
  have index41 : (⟨41,by omega⟩ : Fin 80)=(41 : Fin 80) := by
    apply Fin.ext
    change (41 : Nat)=(41 : Fin 80).val
    decide +kernel
  have index42 : (⟨42,by omega⟩ : Fin 80)=(42 : Fin 80) := by
    apply Fin.ext
    change (42 : Nat)=(42 : Fin 80).val
    decide +kernel
  have mode := b_one_one38_mode_two_right B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode
  simp only [index40,index41,index42] at mode
  rcases mode with ⟨_,_,_,ls42,rawDelay42,_,_,_,_,_,_,_⟩
  have sh40 := congrArg Port.hi es40
  have sh41 := congrArg Port.hi es41
  change (s (at80 j 40)).hi=1 at sh40
  change (s (at80 j 41)).hi=0 at sh41
  have ds42 : (s (at80 j 42)).delay=2+(s (at80 j 42)).hi := by omega
  have phase42 : ((42 : Fin 80).val%4)=2 := by
    change (42 : Nat)%4=2
    decide +kernel
  have phase43 : ((43 : Fin 80).val%4)=3 := by
    change (43 : Nat)%4=3
    decide +kernel
  have phase44 : ((44 : Fin 80).val%4)=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have phase45 : ((45 : Fin 80).val%4)=1 := by
    change (45 : Nat)%4=1
    decide +kernel
  have phase46 : ((46 : Fin 80).val%4)=2 := by
    change (46 : Nat)%4=2
    decide +kernel
  have g44 : Step 0 (⟨0,1,0⟩ : Port) (z (at80 j 44))
      (z (at80 j 45)) (s (at80 j 44)) := by
    simpa only [phase44,er44] using
      (lowThirtyLinkAt r s z hfourth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have g45 : Step 1 (⟨0,0,0⟩ : Port) (z (at80 j 45))
      (z (at80 j 46)) (s (at80 j 45)) := by
    simpa only [phase45,er45] using
      (lowThirtyLinkAt r s z hfourth j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have g46 : Step 2 (r (at80 j 46)) (z (at80 j 46)) 8
      (s (at80 j 46)) := by
    simpa only [phase46,ez47] using
      (lowThirtyLinkAt r s z hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  obtain ⟨ez45,ez46,es45,ls44,ds44,ls46,ds46⟩ :=
    local_fourth_middle (r (at80 j 46)) (s (at80 j 44))
      (s (at80 j 45)) (s (at80 j 46))
      (z (at80 j 44)) (z (at80 j 45)) (z (at80 j 46))
      lr46 dr46 (hs (at80 j 44)).2.1 (hs (at80 j 45)).2.1
      (hs (at80 j 46)).2.1 g44 g45 g46
  have f42 : Step 2 (s (at80 j 42)) (a (at80 j 42))
      (a (at80 j 43)) (t (at80 j 42)) := by
    simpa only [phase42] using
      (lowThirtyLinkAt s t a hfifth j (42 : Fin 80) (43 : Fin 80) (by rfl))
  have f43 : Step 3 (⟨0,1,0⟩ : Port) (a (at80 j 43))
      (a (at80 j 44)) (t (at80 j 43)) := by
    simpa only [phase43,es43] using
      (lowThirtyLinkAt s t a hfifth j (43 : Fin 80) (44 : Fin 80) (by rfl))
  have f44 : Step 0 (s (at80 j 44)) (a (at80 j 44))
      (a (at80 j 45)) (t (at80 j 44)) := by
    simpa only [phase44] using
      (lowThirtyLinkAt s t a hfifth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  obtain ⟨es44,ea44,ea43,et43⟩ :=
    local_fifth_middle (r (at80 j 46)).hi
      (s (at80 j 42)) (s (at80 j 44))
      (t (at80 j 42)) (t (at80 j 43)) (t (at80 j 44))
      (a (at80 j 42)) (a (at80 j 43)) (a (at80 j 44)) (a (at80 j 45))
      (hfourth (at80 j 46)).1.2.1 ls42 ds42 ls44 ds44
      (ht (at80 j 43)).2.1 (ht (at80 j 44)).2.1 f42 f43 f44
  exact ⟨ez45,ez46,es45,es44,ls46,ds46,ea44,ea43,et43⟩

#print axioms b_one_mode_two_zero50_middle_carries
end Rec0Rotation.CompactDonorLow30One38ModeTwoMiddleCarry
