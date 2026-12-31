import CompactDonorLow30One38Middle

/-! Actual right continuation of the coefficient-two C1 middle mode.
Every profile and column is the one appearing in the same seven-Link chain.
The phase40 high carry is retained. The sixth Link excludes one low-high
combination; no canonical target, cap witness, or global exclusion is asserted. -/
namespace Rec0Rotation.CompactDonorLow30One38ModeTwo
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorBOneRightWindow
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38Middle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_fourth_right
    (k : Nat) (bk : k≤1)
    (r42 r44 s41 s42 s43 s44 : Port)
    (z42 z43 z44 z45 : Nat)
    (lr42 : r42.lo=1) (dr42 : r42.delay=1+r42.hi)
    (lr44 : r44.lo=0)
    (f41 : Step 1 (⟨0,1,0⟩ : Port) (10+k) z42 s41)
    (f42 : Step 2 r42 z42 z43 s42)
    (f43 : Step 3 (⟨1,0,0⟩ : Port) z43 z44 s43)
    (f44 : Step 0 r44 z44 z45 s44)
    (b41 : s41.hi≤1) (b42 : s42.hi≤1)
    (b43 : s43.hi≤1) (b44 : s44.hi≤1) :
    r42=(⟨1,0,1⟩ : Port) ∧
    s41.lo=1 ∧ s41.delay=0 ∧
    s42.lo=0 ∧ s42.delay=2*k+s41.hi+s42.hi ∧
    s43.lo=0 ∧ s43.delay=0 ∧
    z42=2*k+s41.hi ∧ z43=2+2*k+s41.hi ∧
    z44=5+4*k+2*s41.hi+s43.hi := by
  have br42:=f42.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at f41 f42 f43 f44
  have ez42 : z42=2*k+s41.hi := by omega
  have bz42 : z42≤3 := by omega
  have zr42 : r42.hi=0 := by omega
  have er42 : r42=(⟨1,0,1⟩ : Port) :=
    lowThirtyPortEq r42 1 0 1 lr42 zr42 (by omega)
  have ez43 : z43=2+2*k+s41.hi := by omega
  have bz43 : z43≤5 := by omega
  exact ⟨er42,by omega,by omega,by omega,by omega,
    by omega,by omega,ez42,ez43,by omega⟩

private theorem local_low40_forces_high41
    (s41 t38 t40 t41 u38 u39 u40 : Port)
    (a41 a42 b38 b39 b40 b41 : Nat)
    (ls41 : s41.lo=1) (ds41 : s41.delay=0)
    (lt38 : t38.lo=0) (dt38 : t38.delay=2+t38.hi)
    (g40 : Step 0 (⟨0,0,9⟩ : Port) 9 a41 t40)
    (g41 : Step 1 s41 a41 a42 t41)
    (k38 : Step 2 t38 b38 b39 u38)
    (k39 : Step 3 (⟨0,0,0⟩ : Port) b39 b40 u39)
    (k40 : Step 0 t40 b40 b41 u40)
    (bs41 : s41.hi≤1) (bt40 : t40.hi≤1) (bt41 : t41.hi≤1) :
    s41=(⟨1,1,0⟩ : Port) := by
  have one41 : s41.hi=1 := by
    by_cases hz : s41.hi=0
    · have h40:=g40
      have h41:=g41
      have l38:=k38
      have l39:=k39
      have l40:=k40
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
        at h40 h41 l38 l39 l40
      have ea41 : a41=9 := by omega
      have ht40 : t40.hi=0 := by omega
      have dt40 : t40.delay=0 := by omega
      have eb40 : b40=0 := by omega
      have eb39 : b39=0 := by omega
      have lower39 : 2≤b39 := by omega
      omega
    · omega
  exact lowThirtyPortEq s41 1 1 0 ls41 one41 ds41

private theorem local_high40_high41
    (s42 s43 t40 t41 t42 t43 : Port)
    (a41 a42 a43 a44 : Nat)
    (ls42 : s42.lo=0) (ds42 : s42.delay=3+s42.hi)
    (ls43 : s43.lo=0) (ds43 : s43.delay=0)
    (g40 : Step 0 (⟨0,1,9⟩ : Port) 9 a41 t40)
    (g41 : Step 1 (⟨1,1,0⟩ : Port) a41 a42 t41)
    (g42 : Step 2 s42 a42 a43 t42)
    (g43 : Step 3 s43 a43 a44 t43)
    (bt40 : t40.hi≤1) (dt40 : t40.delay≤9)
    (bt41 : t41.hi≤1) (bt42 : t42.hi≤1) (bt43 : t43.hi≤1) :
    s42=(⟨0,0,3⟩ : Port) ∧ s43=(⟨0,0,0⟩ : Port) ∧
    a41=9 ∧ a42=0 ∧ a43=3 ∧
    t40=(⟨0,1,9⟩ : Port) ∧ t41=(⟨1,1,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g40 g41 g42 g43
  have ea41 : a41=9 := by omega
  have ea42 : a42=0 := by omega
  have es42 : s42.hi=0 := by omega
  have ea43 : a43=3 := by omega
  have es43 : s43.hi=0 := by omega
  exact ⟨lowThirtyPortEq s42 0 0 3 ls42 es42 (by omega),
    lowThirtyPortEq s43 0 0 0 ls43 es43 ds43,
    ea41,ea42,ea43,
    lowThirtyPortEq t40 0 1 9 (by omega) (by omega) (by omega),
    lowThirtyPortEq t41 1 1 0 (by omega) (by omega) (by omega)⟩

private theorem local_exit44
    (r44 s44 : Port) (z44 z45 : Nat)
    (lr44 : r44.lo=0)
    (f44 : Step 0 r44 z44 z45 s44)
    (bs44 : s44.hi≤1) :
    (∀ n : Nat, n≤1 → z44=7+n → r44=(⟨0,0,7+n⟩ : Port)) ∧
    (z44=9 → r44=(⟨0,0,9⟩ : Port) ∨ r44=(⟨0,1,9⟩ : Port)) ∧
    (z44=10 → r44=(⟨0,1,0⟩ : Port)) ∧
    (z44=11 → r44=(⟨0,1,1⟩ : Port)) := by
  have br44:=f44.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44
  refine ⟨?_,?_,?_,?_⟩
  · intro n bn hn
    exact lowThirtyPortEq r44 0 0 (7+n) lr44 (by omega) (by omega)
  · intro hn
    by_cases hh : r44.hi=0
    · exact Or.inl (lowThirtyPortEq r44 0 0 9 lr44 hh (by omega))
    · exact Or.inr (lowThirtyPortEq r44 0 1 9 lr44 (by omega) (by omega))
  · intro hn
    exact lowThirtyPortEq r44 0 1 0 lr44 (by omega) (by omega)
  · intro hn
    exact lowThirtyPortEq r44 0 1 1 lr44 (by omega) (by omega)
theorem b_one_one38_mode_two_right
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
    (hmode : a (at80 j ⟨38,by omega⟩)=2) :
    r (at80 j ⟨42,by omega⟩)=(⟨1,0,1⟩ : Port) ∧
    (s (at80 j ⟨41,by omega⟩)).lo=1 ∧
    (s (at80 j ⟨41,by omega⟩)).delay=0 ∧
    (s (at80 j ⟨42,by omega⟩)).lo=0 ∧
    (s (at80 j ⟨42,by omega⟩)).delay=
      2*(s (at80 j ⟨40,by omega⟩)).hi+(s (at80 j ⟨41,by omega⟩)).hi+(s (at80 j ⟨42,by omega⟩)).hi ∧
    (s (at80 j ⟨43,by omega⟩)).lo=0 ∧
    (s (at80 j ⟨43,by omega⟩)).delay=0 ∧
    z (at80 j ⟨41,by omega⟩)=10+(s (at80 j ⟨40,by omega⟩)).hi ∧
    z (at80 j ⟨42,by omega⟩)=2*(s (at80 j ⟨40,by omega⟩)).hi+(s (at80 j ⟨41,by omega⟩)).hi ∧
    z (at80 j ⟨43,by omega⟩)=2+2*(s (at80 j ⟨40,by omega⟩)).hi+(s (at80 j ⟨41,by omega⟩)).hi ∧
    z (at80 j ⟨44,by omega⟩)=5+4*(s (at80 j ⟨40,by omega⟩)).hi+
      2*(s (at80 j ⟨41,by omega⟩)).hi+(s (at80 j ⟨43,by omega⟩)).hi ∧
    ((s (at80 j ⟨40,by omega⟩)=(⟨0,0,9⟩ : Port) ∧
      s (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
      r (at80 j ⟨44,by omega⟩)=(⟨0,0,7+(s (at80 j ⟨43,by omega⟩)).hi⟩ : Port)) ∨
     (s (at80 j ⟨40,by omega⟩)=(⟨0,1,9⟩ : Port) ∧
       ((s (at80 j ⟨41,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
         (r (at80 j ⟨44,by omega⟩)=(⟨0,0,9⟩ : Port) ∨
          r (at80 j ⟨44,by omega⟩)=(⟨0,1,9⟩ : Port) ∨
          r (at80 j ⟨44,by omega⟩)=(⟨0,1,0⟩ : Port))) ∨
        (s (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
         s (at80 j ⟨42,by omega⟩)=(⟨0,0,3⟩ : Port) ∧
         s (at80 j ⟨43,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
         r (at80 j ⟨44,by omega⟩)=(⟨0,1,1⟩ : Port) ∧
         a (at80 j ⟨41,by omega⟩)=9 ∧ a (at80 j ⟨42,by omega⟩)=0 ∧
         a (at80 j ⟨43,by omega⟩)=3 ∧
         t (at80 j ⟨40,by omega⟩)=(⟨0,1,9⟩ : Port) ∧
         t (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port))))) := by
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  obtain ⟨es38,lt38,dt38,modes⟩ :=
    b_one_one38_middle_modes B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  have selected : a (at80 j ⟨40,by omega⟩)=9 ∧
      (s (at80 j ⟨40,by omega⟩)).delay=9 ∧
      t (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) := by
    rcases modes with m1 | m2 | m3
    · have impossible:=m1.2.1
      omega
    · rcases m2 with ⟨_,_,_,ha40,hd40,_,ht39⟩
      exact ⟨ha40,hd40,ht39⟩
    · have impossible:=m3.2.1
      omega
  rcases selected with ⟨ha40,hd40,ht39⟩
  obtain ⟨zeroE,_,_,_,_,_,_,_,_,ls40,exit40,
      _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ :=
    b_one_one38_seven_links B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  have ez41 : z (at80 j ⟨41,by omega⟩)=10+(s (at80 j ⟨40,by omega⟩)).hi := by omega
  obtain ⟨aa,bb,cc,ha,hb,hc,hp,hw⟩ :=
    donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have hp44ctor:=(patched_third_first_carries B p q r x y
    hfirst hsecond hthird j).2.2 hB
  have index41 : (⟨41,by omega⟩ : Fin 80)=(41 : Fin 80) := by
    apply Fin.ext
    change (41 : Nat)=(41 : Fin 80).val
    decide +kernel
  have index42 : (⟨42,by omega⟩ : Fin 80)=(42 : Fin 80) := by
    apply Fin.ext
    change (42 : Nat)=(42 : Fin 80).val
    decide +kernel
  have index43 : (⟨43,by omega⟩ : Fin 80)=(43 : Fin 80) := by
    apply Fin.ext
    change (43 : Nat)=(43 : Fin 80).val
    decide +kernel
  have index44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat)=(44 : Fin 80).val
    decide +kernel
  have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
    simpa only [index44] using hp44ctor
  have zeroE' : (q (at80 j 44)).hi=0 := by
    simpa only [index44] using zeroE
  have right:=b_one_five_links_right_window B p q r s t x y z a
    hfirst hsecond hthird hfourth hfifth j hB hp44 aa bb cc hp
  have er41 : r (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa only [index41] using right.port41
  have lr42 : (r (at80 j ⟨42,by omega⟩)).lo=1 := by
    simpa only [index42] using right.low42
  have dr42 : (r (at80 j ⟨42,by omega⟩)).delay=1+(r (at80 j ⟨42,by omega⟩)).hi := by
    simpa only [index42,zeroE',Nat.mul_zero,Nat.add_zero] using right.delay42
  have er43 : r (at80 j ⟨43,by omega⟩)=(⟨1,0,0⟩ : Port) := by
    simpa only [index43,zeroE'] using right.port43
  have lr44 : (r (at80 j ⟨44,by omega⟩)).lo=0 := by
    simpa only [index44,zeroE'] using right.low44
  have phase38 : ((⟨38,by omega⟩ : Fin 80).val%4)=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have phase39 : ((⟨39,by omega⟩ : Fin 80).val%4)=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have phase40 : ((⟨40,by omega⟩ : Fin 80).val%4)=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have phase41 : ((⟨41,by omega⟩ : Fin 80).val%4)=1 := by
    change (41 : Nat)%4=1
    decide +kernel
  have phase42 : ((⟨42,by omega⟩ : Fin 80).val%4)=2 := by
    change (42 : Nat)%4=2
    decide +kernel
  have phase43 : ((⟨43,by omega⟩ : Fin 80).val%4)=3 := by
    change (43 : Nat)%4=3
    decide +kernel
  have phase44 : ((⟨44,by omega⟩ : Fin 80).val%4)=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have f41:=lowThirtyLinkAt _ _ _ hfourth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
  simp only [phase41] at f41
  have f42:=lowThirtyLinkAt _ _ _ hfourth j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl)
  simp only [phase42] at f42
  have f43:=lowThirtyLinkAt _ _ _ hfourth j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl)
  simp only [phase43] at f43
  have f44:=lowThirtyLinkAt _ _ _ hfourth j ⟨44,by omega⟩ ⟨45,by omega⟩ (by rfl)
  simp only [phase44] at f44
  have g40:=lowThirtyLinkAt _ _ _ hfifth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
  simp only [phase40] at g40
  have g41:=lowThirtyLinkAt _ _ _ hfifth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
  simp only [phase41] at g41
  have g42:=lowThirtyLinkAt _ _ _ hfifth j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl)
  simp only [phase42] at g42
  have g43:=lowThirtyLinkAt _ _ _ hfifth j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl)
  simp only [phase43] at g43
  have k38:=lowThirtyLinkAt _ _ _ hsixth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at k38
  have k39:=lowThirtyLinkAt _ _ _ hsixth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at k39
  have k40:=lowThirtyLinkAt _ _ _ hsixth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
  simp only [phase40] at k40
  rw [er41,ez41] at f41
  rw [er43] at f43
  rw [ha40] at g40
  rw [ht39] at k39
  obtain ⟨er42,ls41,ds41,ls42,ds42,ls43,ds43,ez42,ez43,ez44⟩ :=
    local_fourth_right (k := (s (at80 j ⟨40,by omega⟩)).hi)
      (bk := (hs (at80 j ⟨40,by omega⟩)).2.1)
      (lr42 := lr42) (dr42 := dr42) (lr44 := lr44)
      (f41 := f41) (f42 := f42) (f43 := f43) (f44 := f44)
      (b41 := (hs (at80 j ⟨41,by omega⟩)).2.1)
      (b42 := (hs (at80 j ⟨42,by omega⟩)).2.1)
      (b43 := (hs (at80 j ⟨43,by omega⟩)).2.1)
      (b44 := (hs (at80 j ⟨44,by omega⟩)).2.1)
  obtain ⟨exit7,exit9,exit10,exit11⟩ :=
    local_exit44 (lr44 := lr44) (f44 := f44)
      (bs44 := (hs (at80 j ⟨44,by omega⟩)).2.1)
  have bs40:=(hs (at80 j ⟨40,by omega⟩)).2.1
  have bs41:=(hs (at80 j ⟨41,by omega⟩)).2.1
  have bs43:=(hs (at80 j ⟨43,by omega⟩)).2.1
  refine ⟨er42,ls41,ds41,ls42,ds42,ls43,ds43,ez41,ez42,ez43,ez44,?_⟩
  by_cases hz40 : (s (at80 j ⟨40,by omega⟩)).hi=0
  · have es40 : s (at80 j ⟨40,by omega⟩)=(⟨0,0,9⟩ : Port) :=
      lowThirtyPortEq _ 0 0 9 ls40 hz40 hd40
    have gg40:=g40
    rw [es40] at gg40
    have es41 :=
      local_low40_forces_high41 (ls41 := ls41) (ds41 := ds41)
        (lt38 := lt38) (dt38 := by omega)
        (g40 := gg40) (g41 := g41)
        (k38 := k38) (k39 := k39) (k40 := k40)
        (bs41 := bs41)
        (bt40 := (ht (at80 j ⟨40,by omega⟩)).2.1)
        (bt41 := (ht (at80 j ⟨41,by omega⟩)).2.1)
    have ho41 : (s (at80 j ⟨41,by omega⟩)).hi=1 := congrArg Port.hi es41
    exact Or.inl ⟨es40,es41,exit7 _ bs43 (by omega)⟩
  · have ho40 : (s (at80 j ⟨40,by omega⟩)).hi=1 := by omega
    have es40 : s (at80 j ⟨40,by omega⟩)=(⟨0,1,9⟩ : Port) :=
      lowThirtyPortEq _ 0 1 9 ls40 ho40 hd40
    refine Or.inr ⟨es40,?_⟩
    by_cases hz41 : (s (at80 j ⟨41,by omega⟩)).hi=0
    · have es41 : s (at80 j ⟨41,by omega⟩)=(⟨1,0,0⟩ : Port) :=
        lowThirtyPortEq _ 1 0 0 ls41 hz41 ds41
      refine Or.inl ⟨es41,?_⟩
      by_cases hz43 : (s (at80 j ⟨43,by omega⟩)).hi=0
      · rcases exit9 (by omega) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have ho43 : (s (at80 j ⟨43,by omega⟩)).hi=1 := by omega
        exact Or.inr (Or.inr (exit10 (by omega)))
    · have ho41 : (s (at80 j ⟨41,by omega⟩)).hi=1 := by omega
      have es41 : s (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port) :=
        lowThirtyPortEq _ 1 1 0 ls41 ho41 ds41
      have gg40:=g40
      have gg41:=g41
      rw [es40] at gg40
      rw [es41] at gg41
      obtain ⟨es42,es43,ea41,ea42,ea43,et40,et41⟩ :=
        local_high40_high41 (ls42 := ls42) (ds42 := by omega)
          (ls43 := ls43) (ds43 := ds43)
          (g40 := gg40) (g41 := gg41) (g42 := g42) (g43 := g43)
          (bt40 := (ht (at80 j ⟨40,by omega⟩)).2.1)
          (dt40 := (ht (at80 j ⟨40,by omega⟩)).2.2.1)
          (bt41 := (ht (at80 j ⟨41,by omega⟩)).2.1)
          (bt42 := (ht (at80 j ⟨42,by omega⟩)).2.1)
          (bt43 := (ht (at80 j ⟨43,by omega⟩)).2.1)
      have hz43 : (s (at80 j ⟨43,by omega⟩)).hi=0 := congrArg Port.hi es43
      exact Or.inr ⟨es41,es42,es43,exit11 (by omega),
        ea41,ea42,ea43,et40,et41⟩

#print axioms b_one_one38_mode_two_right
end Rec0Rotation.CompactDonorLow30One38ModeTwo
