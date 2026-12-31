import CompactDonorLow30One38ModeTwoMiddleCarry
import CompactDonorLow30One38ModeTwoTail49

/-! Actual fifth/sixth contacts of the coefficient-two C1 branch.
All profiles and columns remain the same seven-Link chain. -/
namespace Rec0Rotation.CompactDonorLow30One38ModeTwoFifthContact
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38ModeTwo
open Rec0Rotation.CompactDonorLow30One38ModeTwoZeroFifty
open Rec0Rotation.CompactDonorLow30One38ModeTwoMiddleCarry
open Rec0Rotation.CompactDonorLow30One38ModeTwoTail49
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_high42_fifth
    (t40 t41 t42 : Port) (a40 a41 a42 : Nat)
    (f40 : Step 0 (⟨0,1,9⟩ : Port) a40 a41 t40)
    (f41 : Step 1 (⟨1,0,0⟩ : Port) a41 a42 t41)
    (f42 : Step 2 (⟨0,1,3⟩ : Port) a42 10 t42)
    (b40 : t40.hi≤1) (b41 : t41.hi≤1) (b42 : t42.hi≤1) :
    t40=(⟨0,1,8⟩ : Port) ∧ t41=(⟨0,0,0⟩ : Port) := by
  have high40:=f40.2.2.2.2.1
  have high41:=f41.2.2.2.2.1
  have high42:=f42.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f40 f41 f42
  have ea42 : a42=17 := by omega
  have ea41 : a41=8 := by omega
  have ea40 : a40=9 := by omega
  exact ⟨lowThirtyPortEq t40 0 1 8 (by omega) (by omega) (by omega),
    lowThirtyPortEq t41 0 0 0 (by omega) (by omega) (by omega)⟩

private theorem local_high42_sixth
    (t36 t38 u36 u37 u38 u39 u40 u41 : Port)
    (b36 b37 b38 b39 b40 b41 b42 : Nat)
    (lt36 : t36.lo=0) (dt36 : t36.delay+t36.hi=6)
    (lt38 : t38.lo=0) (dt38 : t38.delay=2+t38.hi)
    (k36 : Step 0 t36 b36 b37 u36)
    (k37 : Step 1 (⟨1,1,0⟩ : Port) b37 b38 u37)
    (k38 : Step 2 t38 b38 b39 u38)
    (k39 : Step 3 (⟨0,0,0⟩ : Port) b39 b40 u39)
    (k40 : Step 0 (⟨0,1,8⟩ : Port) b40 b41 u40)
    (k41 : Step 1 (⟨0,0,0⟩ : Port) b41 b42 u41)
    (bu36 : u36.hi≤1) (du36 : u36.delay≤9)
    (bu37 : u37.hi≤1) (bu38 : u38.hi≤1)
    (bu39 : u39.hi≤1) (bu40 : u40.hi≤1) (bu41 : u41.hi≤1) :
    7≤u38.delay ∧ u39=(⟨0,0,0⟩ : Port) ∧
    u40.lo=1 ∧ u40.delay+u40.hi≤1 := by
  have bt36:=k36.1.2.1
  have bt38:=k38.1.2.1
  have high36:=k36.2.2.2.2.1
  have high37:=k37.2.2.2.2.1
  have high38:=k38.2.2.2.2.1
  have high39:=k39.2.2.2.2.1
  have high40:=k40.2.2.2.2.1
  have high41:=k41.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lt36,lt38]
    at k36 k37 k38 k39 k40 k41
  have eb40 : b40=18 := by omega
  have eb39 : b39=9 := by omega
  have bit36 : t36.hi=0 ∨ t36.hi=1 := by omega
  have bit38 : t38.hi=0 ∨ t38.hi=1 := by omega
  have eb36 : b36=6+9*t36.hi := by
    rcases bit36 with h0 | h1 <;> omega
  have eb38 : b38=7+9*t38.hi := by
    rcases bit38 with h0 | h1 <;> omega
  have eb37 : b37=13+4*t38.hi := by
    rcases bit38 with h0 | h1 <;> omega
  have zero38 : t38.hi=0 := by
    rcases bit36 with h0 | h1 <;> omega
  exact ⟨by omega,lowThirtyPortEq u39 0 0 0 (by omega) (by omega) (by omega),
    by omega,by omega⟩

private theorem local_high42_seventh
    (u38 u40 v38 v39 v40 : Port) (c38 c39 c40 c41 : Nat)
    (du38 : 7≤u38.delay) (lu40 : u40.lo=1)
    (du40 : u40.delay+u40.hi≤1)
    (n38 : Step 2 u38 c38 c39 v38)
    (n39 : Step 3 (⟨0,0,0⟩ : Port) c39 c40 v39)
    (n40 : Step 0 u40 c40 c41 v40) : False := by
  have high39:=n39.2.2.2.2.1
  have high40:=n40.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lu40] at n38 n39 n40
  have lower39 : 7≤c39 := by omega
  have lower40 : 14≤c40 := by omega
  have upper40 : c40≤9 := by omega
  omega

theorem b_one_mode_two_zero50_port42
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
    s (at80 j 42)=(⟨0,0,2⟩ : Port) := by
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
  have index36 : (⟨36,by omega⟩ : Fin 80)=(36 : Fin 80) := by
    apply Fin.ext
    change (36 : Nat)=(36 : Fin 80).val
    decide +kernel
  have index37 : (⟨37,by omega⟩ : Fin 80)=(37 : Fin 80) := by
    apply Fin.ext
    change (37 : Nat)=(37 : Fin 80).val
    decide +kernel
  have index38 : (⟨38,by omega⟩ : Fin 80)=(38 : Fin 80) := by
    apply Fin.ext
    change (38 : Nat)=(38 : Fin 80).val
    decide +kernel
  have index39 : (⟨39,by omega⟩ : Fin 80)=(39 : Fin 80) := by
    apply Fin.ext
    change (39 : Nat)=(39 : Fin 80).val
    decide +kernel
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
  have phase36 : ((36 : Fin 80).val%4)=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have phase37 : ((37 : Fin 80).val%4)=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have phase38 : ((38 : Fin 80).val%4)=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have phase39 : ((39 : Fin 80).val%4)=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have phase40 : ((40 : Fin 80).val%4)=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have phase41 : ((41 : Fin 80).val%4)=1 := by
    change (41 : Nat)%4=1
    decide +kernel
  have phase42 : ((42 : Fin 80).val%4)=2 := by
    change (42 : Nat)%4=2
    decide +kernel
  have hm : a (at80 j 38)=2 := by
    simpa only [index38] using hmode
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,lt36,dt36⟩ :=
    b_one_one38_seven_links B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38
  simp only [index36,index37] at lt36 dt36
  have middle := b_one_one38_middle_modes B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38
  simp only [index37,index38,index39,index40] at middle
  obtain ⟨_,lt38,dt38,modes⟩ := middle
  have selected : a (at80 j 37)=10 ∧
      t (at80 j 37)=(⟨1,1,0⟩ : Port) ∧
      t (at80 j 39)=(⟨0,0,0⟩ : Port) := by
    rcases modes with m1 | m2 | m3
    · have h := m1.2.1
      omega
    · rcases m2 with ⟨ha,_,_,_,_,hp,hq⟩
      exact ⟨ha,hp,hq⟩
    · have h := m3.2.1
      omega
  obtain ⟨ea37,et37,et39⟩ := selected
  have dt36six : (t (at80 j 36)).delay+(t (at80 j 36)).hi=6 := by omega
  have dt38two : (t (at80 j 38)).delay=2+(t (at80 j 38)).hi := by omega
  have joined := b_one_mode_two_zero_fifty B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero
  have es40 := joined.1
  have es41 := joined.2.1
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
  obtain ⟨_,_,_,_,_,_,_,_,ea43,_⟩ :=
    b_one_mode_two_zero50_zero46 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero
  have zero42 : (s (at80 j 42)).hi=0 := by
    by_cases hz : (s (at80 j 42)).hi=0
    · exact hz
    · have bound42 := (hs (at80 j 42)).2.1
      have ho : (s (at80 j 42)).hi=1 := by omega
      exfalso
      have es42 : s (at80 j 42)=(⟨0,1,3⟩ : Port) :=
        lowThirtyPortEq _ 0 1 3 ls42 ho (by omega)
      have f40 : Step 0 (⟨0,1,9⟩ : Port) (a (at80 j 40))
          (a (at80 j 41)) (t (at80 j 40)) := by
        simpa only [phase40,es40] using
          (lowThirtyLinkAt s t a hfifth j (40 : Fin 80) (41 : Fin 80) (by rfl))
      have f41 : Step 1 (⟨1,0,0⟩ : Port) (a (at80 j 41))
          (a (at80 j 42)) (t (at80 j 41)) := by
        simpa only [phase41,es41] using
          (lowThirtyLinkAt s t a hfifth j (41 : Fin 80) (42 : Fin 80) (by rfl))
      have f42 : Step 2 (⟨0,1,3⟩ : Port) (a (at80 j 42)) 10
          (t (at80 j 42)) := by
        simpa only [phase42,es42,ea43] using
          (lowThirtyLinkAt s t a hfifth j (42 : Fin 80) (43 : Fin 80) (by rfl))
      obtain ⟨et40,et41⟩ := local_high42_fifth _ _ _ _ _ _ f40 f41 f42
        (ht (at80 j 40)).2.1 (ht (at80 j 41)).2.1 (ht (at80 j 42)).2.1
      have k36 : Step 0 (t (at80 j 36)) (b (at80 j 36))
          (b (at80 j 37)) (u (at80 j 36)) := by
        simpa only [phase36] using
          (lowThirtyLinkAt t u b hsixth j (36 : Fin 80) (37 : Fin 80) (by rfl))
      have k37 : Step 1 (⟨1,1,0⟩ : Port) (b (at80 j 37))
          (b (at80 j 38)) (u (at80 j 37)) := by
        simpa only [phase37,et37] using
          (lowThirtyLinkAt t u b hsixth j (37 : Fin 80) (38 : Fin 80) (by rfl))
      have k38 : Step 2 (t (at80 j 38)) (b (at80 j 38))
          (b (at80 j 39)) (u (at80 j 38)) := by
        simpa only [phase38] using
          (lowThirtyLinkAt t u b hsixth j (38 : Fin 80) (39 : Fin 80) (by rfl))
      have k39 : Step 3 (⟨0,0,0⟩ : Port) (b (at80 j 39))
          (b (at80 j 40)) (u (at80 j 39)) := by
        simpa only [phase39,et39] using
          (lowThirtyLinkAt t u b hsixth j (39 : Fin 80) (40 : Fin 80) (by rfl))
      have k40 : Step 0 (⟨0,1,8⟩ : Port) (b (at80 j 40))
          (b (at80 j 41)) (u (at80 j 40)) := by
        simpa only [phase40,et40] using
          (lowThirtyLinkAt t u b hsixth j (40 : Fin 80) (41 : Fin 80) (by rfl))
      have k41 : Step 1 (⟨0,0,0⟩ : Port) (b (at80 j 41))
          (b (at80 j 42)) (u (at80 j 41)) := by
        simpa only [phase41,et41] using
          (lowThirtyLinkAt t u b hsixth j (41 : Fin 80) (42 : Fin 80) (by rfl))
      obtain ⟨du38,eu39,lu40,du40⟩ := local_high42_sixth
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lt36 dt36six lt38 dt38two
        k36 k37 k38 k39 k40 k41
        (hu (at80 j 36)).2.1 (hu (at80 j 36)).2.2.1
        (hu (at80 j 37)).2.1 (hu (at80 j 38)).2.1
        (hu (at80 j 39)).2.1 (hu (at80 j 40)).2.1 (hu (at80 j 41)).2.1
      have n38 : Step 2 (u (at80 j 38)) (c (at80 j 38))
          (c (at80 j 39)) (v (at80 j 38)) := by
        simpa only [phase38] using
          (lowThirtyLinkAt u v c hseventh j (38 : Fin 80) (39 : Fin 80) (by rfl))
      have n39 : Step 3 (⟨0,0,0⟩ : Port) (c (at80 j 39))
          (c (at80 j 40)) (v (at80 j 39)) := by
        simpa only [phase39,eu39] using
          (lowThirtyLinkAt u v c hseventh j (39 : Fin 80) (40 : Fin 80) (by rfl))
      have n40 : Step 0 (u (at80 j 40)) (c (at80 j 40))
          (c (at80 j 41)) (v (at80 j 40)) := by
        simpa only [phase40] using
          (lowThirtyLinkAt u v c hseventh j (40 : Fin 80) (41 : Fin 80) (by rfl))
      exact local_high42_seventh _ _ _ _ _ _ _ _ _ du38 lu40 du40 n38 n39 n40
  exact lowThirtyPortEq _ 0 0 2 ls42 zero42 (by omega)

private theorem local_tail_modes
    (s46 t45 t46 : Port) (a45 a46 a47 : Nat)
    (ls46 : s46.lo=0) (ds46 : s46.delay=4+s46.hi)
    (lower47 : 10≤a47) (upper47 : a47≤12)
    (f45 : Step 1 (⟨0,0,0⟩ : Port) a45 a46 t45)
    (f46 : Step 2 s46 a46 a47 t46)
    (bt45 : t45.hi≤1) (bt46 : t46.hi≤1) :
    a45≤8 ∧ t45.lo=0 ∧ t45.delay=0 ∧
    t46.lo=s46.hi ∧ t46.delay+s46.hi+4=a47+t46.hi ∧
    ((s46.hi=0 ∧ a45=3 ∧ a46=6 ∧ a47=10 ∧ t45.hi=0) ∨
     (s46.hi=0 ∧ a45=3 ∧ a46=7 ∧ a47=11 ∧ t45.hi=1) ∨
     (s46.hi=0 ∧ a45=4 ∧ a46=8 ∧ a47=12 ∧ t45.hi=0) ∨
     (s46.hi=1 ∧ a45=7 ∧ a46=15 ∧ a47=10 ∧ t45.hi=1) ∨
     (s46.hi=1 ∧ a45=8 ∧ a46=16 ∧ a47=11 ∧ t45.hi=0) ∨
     (s46.hi=1 ∧ a45=8 ∧ a46=17 ∧ a47=12 ∧ t45.hi=1)) := by
  have bs46:=f46.1.2.1
  have high45:=f45.2.2.2.2.1
  have high46:=f46.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,ls46] at f45 f46
  have bit46 : s46.hi=0 ∨ s46.hi=1 := by omega
  have choices47 : a47=10 ∨ a47=11 ∨ a47=12 := by omega
  have equation46 : a46+4=a47+9*s46.hi := by
    rcases bit46 with h0 | h1 <;> omega
  have equation45 : a46=2*a45+t45.hi := by omega
  have bound45 : a45≤8 := by omega
  have low46 : t46.lo=s46.hi := by
    rcases bit46 with h0 | h1 <;> omega
  have delay46 : t46.delay+s46.hi+4=a47+t46.hi := by
    rcases bit46 with h0 | h1 <;> omega
  refine ⟨bound45,by omega,by omega,low46,delay46,?_⟩
  rcases bit46 with h0 | h1 <;> rcases choices47 with h10 | h11 | h12 <;> omega

private theorem local_low42_fifth
    (t40 t41 t42 : Port) (a40 a41 a42 : Nat)
    (f40 : Step 0 (⟨0,1,9⟩ : Port) a40 a41 t40)
    (f41 : Step 1 (⟨1,0,0⟩ : Port) a41 a42 t41)
    (f42 : Step 2 (⟨0,0,2⟩ : Port) a42 10 t42)
    (bt40 : t40.hi≤1) (bt41 : t41.hi≤1) (bt42 : t42.hi≤1) :
    a41=3 ∧ a42=8 ∧
    t40=(⟨0,1,3⟩ : Port) ∧ t41=(⟨0,1,0⟩ : Port) ∧
    t42.lo=0 ∧ t42.delay=8+t42.hi := by
  have high40:=f40.2.2.2.2.1
  have high41:=f41.2.2.2.2.1
  have high42:=f42.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f40 f41 f42
  have ea42 : a42=8 := by omega
  have ea41 : a41=3 := by omega
  have ea40 : a40=9 := by omega
  exact ⟨ea41,ea42,
    lowThirtyPortEq t40 0 1 3 (by omega) (by omega) (by omega),
    lowThirtyPortEq t41 0 1 0 (by omega) (by omega) (by omega),by omega,by omega⟩

private theorem local_high_t42_impossible
    (t42 t44 u40 u41 u42 u43 u44 : Port)
    (a45 b40 b41 b42 b43 b44 b45 : Nat)
    (lt42 : t42.lo=0) (dt42 : t42.delay=8+t42.hi) (ht42 : t42.hi=1)
    (lt44 : t44.lo=0) (dt44 : t44.delay+t44.hi+1=a45) (ba45 : a45≤8)
    (g40 : Step 0 (⟨0,1,3⟩ : Port) b40 b41 u40)
    (g41 : Step 1 (⟨0,1,0⟩ : Port) b41 b42 u41)
    (g42 : Step 2 t42 b42 b43 u42)
    (g43 : Step 3 (⟨1,1,0⟩ : Port) b43 b44 u43)
    (g44 : Step 0 t44 b44 b45 u44)
    (bu40 : u40.hi≤1) (du40 : u40.delay≤9)
    (bu41 : u41.hi≤1) (bu42 : u42.hi≤1)
    (bu43 : u43.hi≤1) (bu44 : u44.hi≤1) : False := by
  have bt44:=g44.1.2.1
  have high40:=g40.2.2.2.2.1
  have high41:=g41.2.2.2.2.1
  have high42:=g42.2.2.2.2.1
  have high43:=g43.2.2.2.2.1
  have high44:=g44.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lt42,lt44,ht42]
    at g40 g41 g42 g43 g44
  have eb40 : b40=13 := by omega
  have upper41 : b41≤13 := by omega
  have eb42 : b42=9 := by omega
  have eb43 : b43=18 := by omega
  have lower44 : 17≤b44 := by omega
  have bit44 : t44.hi=0 ∨ t44.hi=1 := by omega
  have upper44 : b44≤16 := by
    rcases bit44 with h0 | h1 <;> omega
  omega

theorem b_one_mode_two_zero50_fifth_contact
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
    s (at80 j 42)=(⟨0,0,2⟩ : Port) ∧
    a (at80 j 41)=3 ∧ a (at80 j 42)=8 ∧
    t (at80 j 40)=(⟨0,1,3⟩ : Port) ∧
    t (at80 j 41)=(⟨0,1,0⟩ : Port) ∧
    t (at80 j 42)=(⟨0,0,8⟩ : Port) ∧
    (t (at80 j 45)).lo=0 ∧ (t (at80 j 45)).delay=0 ∧
    (t (at80 j 46)).lo=(s (at80 j 46)).hi ∧
    (t (at80 j 46)).delay+(s (at80 j 46)).hi+4=
      a (at80 j 47)+(t (at80 j 46)).hi ∧
    (((s (at80 j 46)).hi=0 ∧ a (at80 j 45)=3 ∧ a (at80 j 46)=6 ∧
        a (at80 j 47)=10 ∧ (t (at80 j 45)).hi=0) ∨
     ((s (at80 j 46)).hi=0 ∧ a (at80 j 45)=3 ∧ a (at80 j 46)=7 ∧
        a (at80 j 47)=11 ∧ (t (at80 j 45)).hi=1) ∨
     ((s (at80 j 46)).hi=0 ∧ a (at80 j 45)=4 ∧ a (at80 j 46)=8 ∧
        a (at80 j 47)=12 ∧ (t (at80 j 45)).hi=0) ∨
     ((s (at80 j 46)).hi=1 ∧ a (at80 j 45)=7 ∧ a (at80 j 46)=15 ∧
        a (at80 j 47)=10 ∧ (t (at80 j 45)).hi=1) ∨
     ((s (at80 j 46)).hi=1 ∧ a (at80 j 45)=8 ∧ a (at80 j 46)=16 ∧
        a (at80 j 47)=11 ∧ (t (at80 j 45)).hi=0) ∨
     ((s (at80 j 46)).hi=1 ∧ a (at80 j 45)=8 ∧ a (at80 j 46)=17 ∧
        a (at80 j 47)=12 ∧ (t (at80 j 45)).hi=1)) := by
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
  have es42 := b_one_mode_two_zero50_port42 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero
  obtain ⟨_,_,_,es45,es44,ls46,ds46,ea44,ea43,et43⟩ :=
    b_one_mode_two_zero50_zero46 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero
  have joined := b_one_mode_two_zero_fifty B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero
  have es40 := joined.1
  have es41 := joined.2.1
  obtain ⟨_,_,_,_,_,lower47,upper47,_,_,_,_⟩ :=
    b_one_mode_two_zero50_tail49 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hzero
  have phase40 : ((40 : Fin 80).val%4)=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have phase41 : ((41 : Fin 80).val%4)=1 := by
    change (41 : Nat)%4=1
    decide +kernel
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
  have f40 : Step 0 (⟨0,1,9⟩ : Port) (a (at80 j 40))
      (a (at80 j 41)) (t (at80 j 40)) := by
    simpa only [phase40,es40] using
      (lowThirtyLinkAt s t a hfifth j (40 : Fin 80) (41 : Fin 80) (by rfl))
  have f41 : Step 1 (⟨1,0,0⟩ : Port) (a (at80 j 41))
      (a (at80 j 42)) (t (at80 j 41)) := by
    simpa only [phase41,es41] using
      (lowThirtyLinkAt s t a hfifth j (41 : Fin 80) (42 : Fin 80) (by rfl))
  have f42 : Step 2 (⟨0,0,2⟩ : Port) (a (at80 j 42)) 10
      (t (at80 j 42)) := by
    simpa only [phase42,es42,ea43] using
      (lowThirtyLinkAt s t a hfifth j (42 : Fin 80) (43 : Fin 80) (by rfl))
  have f44 : Step 0 (⟨1,0,2⟩ : Port) 1 (a (at80 j 45))
      (t (at80 j 44)) := by
    simpa only [phase44,es44,ea44] using
      (lowThirtyLinkAt s t a hfifth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have f45 : Step 1 (⟨0,0,0⟩ : Port) (a (at80 j 45))
      (a (at80 j 46)) (t (at80 j 45)) := by
    simpa only [phase45,es45] using
      (lowThirtyLinkAt s t a hfifth j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have f46 : Step 2 (s (at80 j 46)) (a (at80 j 46))
      (a (at80 j 47)) (t (at80 j 46)) := by
    simpa only [phase46] using
      (lowThirtyLinkAt s t a hfifth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  obtain ⟨ea41,ea42,et40,et41,lt42,dt42⟩ :=
    local_low42_fifth _ _ _ _ _ _ f40 f41 f42
      (ht (at80 j 40)).2.1 (ht (at80 j 41)).2.1 (ht (at80 j 42)).2.1
  obtain ⟨bound45,lt45,dt45,lt46,dt46,modes⟩ :=
    local_tail_modes _ _ _ _ _ _ ls46 ds46 lower47 upper47 f45 f46
      (ht (at80 j 45)).2.1 (ht (at80 j 46)).2.1
  have data44 : (t (at80 j 44)).lo=0 ∧
      (t (at80 j 44)).delay+(t (at80 j 44)).hi+1=a (at80 j 45) := by
    have bt44 := (ht (at80 j 44)).2.1
    have high44 := f44.2.2.2.2.1
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44
    exact ⟨by omega,by omega⟩
  have zero42 : (t (at80 j 42)).hi=0 := by
    by_cases hz : (t (at80 j 42)).hi=0
    · exact hz
    · have bound42 := (ht (at80 j 42)).2.1
      have ho : (t (at80 j 42)).hi=1 := by omega
      exfalso
      have g40 : Step 0 (⟨0,1,3⟩ : Port) (b (at80 j 40))
          (b (at80 j 41)) (u (at80 j 40)) := by
        simpa only [phase40,et40] using
          (lowThirtyLinkAt t u b hsixth j (40 : Fin 80) (41 : Fin 80) (by rfl))
      have g41 : Step 1 (⟨0,1,0⟩ : Port) (b (at80 j 41))
          (b (at80 j 42)) (u (at80 j 41)) := by
        simpa only [phase41,et41] using
          (lowThirtyLinkAt t u b hsixth j (41 : Fin 80) (42 : Fin 80) (by rfl))
      have g42 : Step 2 (t (at80 j 42)) (b (at80 j 42))
          (b (at80 j 43)) (u (at80 j 42)) := by
        simpa only [phase42] using
          (lowThirtyLinkAt t u b hsixth j (42 : Fin 80) (43 : Fin 80) (by rfl))
      have g43 : Step 3 (⟨1,1,0⟩ : Port) (b (at80 j 43))
          (b (at80 j 44)) (u (at80 j 43)) := by
        simpa only [phase43,et43] using
          (lowThirtyLinkAt t u b hsixth j (43 : Fin 80) (44 : Fin 80) (by rfl))
      have g44 : Step 0 (t (at80 j 44)) (b (at80 j 44))
          (b (at80 j 45)) (u (at80 j 44)) := by
        simpa only [phase44] using
          (lowThirtyLinkAt t u b hsixth j (44 : Fin 80) (45 : Fin 80) (by rfl))
      exact local_high_t42_impossible
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ lt42 dt42 ho data44.1 data44.2 bound45
        g40 g41 g42 g43 g44
        (hu (at80 j 40)).2.1 (hu (at80 j 40)).2.2.1
        (hu (at80 j 41)).2.1 (hu (at80 j 42)).2.1
        (hu (at80 j 43)).2.1 (hu (at80 j 44)).2.1
  have et42 : t (at80 j 42)=(⟨0,0,8⟩ : Port) :=
    lowThirtyPortEq _ 0 0 8 lt42 zero42 (by omega)
  exact ⟨es42,ea41,ea42,et40,et41,et42,lt45,dt45,lt46,dt46,modes⟩

#print axioms b_one_mode_two_zero50_port42
#print axioms b_one_mode_two_zero50_fifth_contact
end Rec0Rotation.CompactDonorLow30One38ModeTwoFifthContact
