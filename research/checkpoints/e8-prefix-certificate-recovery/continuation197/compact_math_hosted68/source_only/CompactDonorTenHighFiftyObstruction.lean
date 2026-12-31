import CompactDonorLow30One38TenCarry
import CompactDonorHighFiftySeam
import CompactDonorHighFiftyHigh52

/-! The SAME coefficient-ten/high-H50 branch cannot reach the full
terminal family. Both actual T36 carries remain. The original right
contact either contradicts the SAME sixth/fifth Steps or produces the
existing moving019/odd110 pair in the SAME fourth target. -/
namespace Rec0Rotation.CompactDonorTenHighFiftyObstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38OtherModes
open Rec0Rotation.CompactDonorLow30One38TenCarry
open Rec0Rotation.CompactDonorHighFiftySeam
open Rec0Rotation.CompactDonorHighFiftyHigh52
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_left_modes
    (s42 t40 t41 t42 t43 : Port) (a41 a42 a43 a44 : Nat)
    (ls42 : s42.lo=0) (ds42 : s42.delay=s42.hi)
    (g40 : Step 0 (⟨0,1,8⟩ : Port) 18 a41 t40)
    (g41 : Step 1 (⟨1,0,0⟩ : Port) a41 a42 t41)
    (g42 : Step 2 s42 a42 a43 t42)
    (g43 : Step 3 (⟨0,1,0⟩ : Port) a43 a44 t43)
    (bt40 : t40.hi≤1) (bt41 : t41.hi≤1)
    (bt42 : t42.hi≤1) (bt43 : t43.hi≤1) :
    a44=0 ∨
      (a44=1 ∧ t42=(⟨0,1,0⟩ : Port) ∧ t43=(⟨1,1,0⟩ : Port)) ∨
      a44=9 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g40 g41
  have range41 : 8≤a41 ∧ a41≤9 := by omega
  have modes42 : a42=9 ∨ a42=17 ∨ a42=18 := by omega
  have bs42:=g42.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g42 g43
  rcases modes42 with h9 | h17 | h18
  · by_cases hz : s42.hi=0
    · have ea43 : a43=9 := by omega
      exact Or.inr (Or.inr (by omega))
    · have ho : s42.hi=1 := by omega
      have ea43 : a43=10 := by omega
      have ea44 : a44=t43.hi := by omega
      by_cases hzero : t43.hi=0
      · exact Or.inl (by omega)
      · have hone : t43.hi=1 := by omega
        have et42 : t42=(⟨0,1,0⟩ : Port) :=
          lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega)
        have et43 : t43=(⟨1,1,0⟩ : Port) :=
          lowThirtyPortEq _ 1 1 0 (by omega) hone (by omega)
        exact Or.inr (Or.inl ⟨by omega,et42,et43⟩)
  · have ho : s42.hi=1 := by omega
    have ea43 : a43=8 := by omega
    omega
  · have ho : s42.hi=1 := by omega
    have ea43 : a43=9 := by omega
    exact Or.inr (Or.inr (by omega))

private theorem local_small_right
    (h k A : Nat) (bh : h≤1) (bk : k≤1) (small : A≤1)
    (r46 r48 s44 s45 s46 s47 s48 t44 : Port)
    (z45 z46 z47 z48 z49 a45 y49 : Nat)
    (lr46 : r46.lo=1) (dr46 : r46.delay=4+h+r46.hi)
    (lr48 : r48.lo=0) (dr48 : r48.delay+r48.hi+3+2*h=y49)
    (boundary : h=0 → y49=5+k)
    (f44 : Step 0 (⟨0,0,6⟩ : Port) 6 z45 s44)
    (f45 : Step 1 (⟨0,h,0⟩ : Port) z45 z46 s45)
    (f46 : Step 2 r46 z46 z47 s46)
    (f47 : Step 3 (⟨1,1,0⟩ : Port) z47 z48 s47)
    (f48 : Step 0 r48 z48 z49 s48)
    (g44 : Step 0 s44 A a45 t44)
    (bs45 : s45.hi≤1) (bs46 : s46.hi≤1)
    (bs47 : s47.hi≤1) (bs48 : s48.hi≤1) (bt44 : t44.hi≤1) :
    A=1 ∧ s44=(⟨0,0,1⟩ : Port) ∧
    s45.lo=0 ∧ s45.delay=0 ∧
    s46.lo=1 ∧ s46.delay=4+s45.hi+s46.hi ∧
    (s45.hi=0 → s47=(⟨1,1,0⟩ : Port)) := by
  have br46:=f46.1.2.1
  have br48:=f48.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44 g44
  have ls44 : s44.lo=0 := by omega
  have ds44 : s44.delay=A := by omega
  have hs44 : s44.hi=0 := by omega
  have ez45 : z45=6+A := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f45
  have hzero : h=0 := by omega
  have ez46 : z46=12+2*A+s45.hi := by omega
  have ey49:=boundary hzero
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f46
  have hr46 : r46.hi=1 := by omega
  have ez47 : z47+4=z46 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f47
  have lower47 : 9≤z47 := by omega
  have upper48 : z48≤4 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f48
  have hr48 : r48.hi=0 := by omega
  have ed48 : r48.delay=z48 := by omega
  have ez48 : z48=2+k := by omega
  have oneA : A=1 := by
    by_cases hA : A=0
    · have ez47nine : z47=9 := by omega
      have ez48zero : z48=0 := by omega
      omega
    · omega
  have es44 : s44=(⟨0,0,1⟩ : Port) :=
    lowThirtyPortEq _ 0 0 1 ls44 hs44 (by omega)
  have conditional : s45.hi=0 → s47=(⟨1,1,0⟩ : Port) := by
    intro hz
    have ez47ten : z47=10 := by omega
    have hkzero : k=0 := by omega
    exact lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)
  exact ⟨oneA,es44,by omega,by omega,by omega,by omega,conditional⟩

private theorem local_one_no_next
    (s45 s46 s47 t44 t45 t46 t47 u42 u43 u44 : Port)
    (a45 a46 a47 a48 b42 b43 b44 b45 : Nat)
    (ls45 : s45.lo=0) (ds45 : s45.delay=0)
    (ls46 : s46.lo=1) (ds46 : s46.delay=4+s45.hi+s46.hi)
    (contact47 : s45.hi=0 → s47=(⟨1,1,0⟩ : Port))
    (g44 : Step 0 (⟨0,0,1⟩ : Port) 1 a45 t44)
    (g45 : Step 1 s45 a45 a46 t45)
    (g46 : Step 2 s46 a46 a47 t46)
    (g47 : Step 3 s47 a47 a48 t47)
    (k42 : Step 2 (⟨0,1,0⟩ : Port) b42 b43 u42)
    (k43 : Step 3 (⟨1,1,0⟩ : Port) b43 b44 u43)
    (k44 : Step 0 t44 b44 b45 u44)
    (bt45 : t45.hi≤1) (bt46 : t46.hi≤1) (bt47 : t47.hi≤1)
    (bu43 : u43.hi≤1) (bu44 : u44.hi≤1) : False := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at k42 k43
  have eb43 : b43=9 := by omega
  have eb42 : b42=9 := by omega
  have eb44 : b44=0 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g44 k44
  have lt44 : t44.lo=0 := by omega
  have dt44 : t44.delay=0 := by omega
  have ht44 : t44.hi=0 := by omega
  have ea45 : a45=1 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g45
  have hs45 : s45.hi=0 := by omega
  have ea46 : a46=2+t45.hi := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g46
  have hs46 : s46.hi=0 := by omega
  have ea47 : a47=a46+5 := by omega
  have bound47 : a47≤8 := by omega
  have es47:=contact47 hs45
  rw [es47] at g47
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g47
  omega

private theorem local_nine_pair
    (h : Nat) (bh : h≤1)
    (r46 r48 s44 s45 s46 s47 s48 t44 : Port)
    (z45 z46 z47 z48 z49 a45 y49 : Nat)
    (lr46 : r46.lo=1) (dr46 : r46.delay=4+h+r46.hi)
    (lr48 : r48.lo=0) (dr48 : r48.delay+r48.hi+3+2*h=y49)
    (boundary : h=1 → 6≤y49)
    (f44 : Step 0 (⟨0,0,6⟩ : Port) 6 z45 s44)
    (f45 : Step 1 (⟨0,h,0⟩ : Port) z45 z46 s45)
    (f46 : Step 2 r46 z46 z47 s46)
    (f47 : Step 3 (⟨1,1,0⟩ : Port) z47 z48 s47)
    (f48 : Step 0 r48 z48 z49 s48)
    (g44 : Step 0 s44 9 a45 t44)
    (bs45 : s45.hi≤1) (bs46 : s46.hi≤1)
    (bs47 : s47.hi≤1) (bs48 : s48.hi≤1) (bt44 : t44.hi≤1) :
    s44=(⟨0,1,9⟩ : Port) ∧ s45=(⟨1,1,0⟩ : Port) := by
  have bs44:=g44.1.2.1
  have br46:=f46.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44 g44
  have ls44 : s44.lo=0 := by omega
  have ds44 : s44.delay=9 := by omega
  have ez45 : z45=15+s44.hi := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f45
  have hone : h=1 := by omega
  have ey49:=boundary hone
  have ez46 : z46=10+2*s44.hi+s45.hi := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f46
  have hr46 : r46.hi=1 := by omega
  have ez47 : z47=7+2*s44.hi+s45.hi := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f47
  have hs44 : s44.hi=1 := by omega
  have ez47' : z47=9+s45.hi := by omega
  have hs45 : s45.hi=1 := by
    by_cases hz : s45.hi=0
    · have ez48 : z48=0 := by omega
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f48
      have hr48 : r48.hi=0 := by omega
      have ed48 : r48.delay=0 := by omega
      omega
    · omega
  exact ⟨lowThirtyPortEq _ 0 1 9 ls44 hs44 ds44,
    lowThirtyPortEq _ 1 1 0 (by omega) hs45 (by omega)⟩

theorem b_one_one38_ten_high_fifty_no_terminal_cap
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
    (hz41 : z (at80 j ⟨41,by omega⟩)=10)
    (hhigh : (p (at80 j 50)).hi=1)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) : False := by
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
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
  have hten : z (at80 j 41)=10 := by
    simpa only [index41] using hz41
  have entry :
      a (at80 j 40)=18 ∧ s (at80 j 40)=(⟨0,1,8⟩ : Port) ∧
      r (at80 j 42)=(⟨1,0,1⟩ : Port) := by
    have other := b_one_one38_other_modes_right B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode
    have middle := b_one_one38_middle_modes B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
    simp only [index38,index39,index40,index41,index42] at other middle
    rcases other with ⟨_,_,nine | ten⟩
    · have h9:=nine.1
      omega
    · have a38six:=ten.1
      have t39one:=ten.2.1
      have r42one:=ten.2.2.2.1
      rcases middle.2.2.2 with one | two | six
      · have a38one:=one.2.1
        omega
      · have a38two:=two.2.1
        omega
      · rcases six with ⟨_,_,_,a40eq,s40eq,_,_,_⟩
        have a40eighteen : a (at80 j 40)=18 := by omega
        have s40fixed : s (at80 j 40)=(⟨0,1,8⟩ : Port) := by
          simpa only [t39one] using s40eq
        exact ⟨a40eighteen,s40fixed,r42one⟩
  obtain ⟨a40eq,s40eq,r42eq⟩ := entry
  obtain ⟨s41eq,s43eq,r44eq,z42eq,z43eq,z44eq,_,q48zero,
      _,_,_,r45eq,r47eq,lr46,dr46⟩ :=
    ten_high_fifty_readout B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hz41 hhigh
  have read:=b_one_four_links_high_fifty B p q r s x y z
    hfirst hsecond hthird hfourth j hB hhigh
  have carries:=b_one_seven_links_high_fifty_terminal_carries B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh j hB hhigh E cs htail
  have lr48 : (r (at80 j 48)).lo=0 := by
    simpa only [q48zero] using read.thirdLow48
  have dr48 : (r (at80 j 48)).delay+(r (at80 j 48)).hi+
      3+2*(p (at80 j 52)).hi=y (at80 j 49) := by
    simpa only [q48zero,Nat.add_zero] using read.thirdDelay48
  have lowBoundary : (p (at80 j 52)).hi=0 →
      y (at80 j 49)=5+(p (at80 j 54)).hi := by
    intro hzero
    exact (read.low_high hzero carries.1).2.1
  have highBoundary : (p (at80 j 52)).hi=1 → 6≤y (at80 j 49) := by
    intro hone
    have hy49:=(read.high52 hone).2.1
    omega
  have bp52:=(hsecond (at80 j 52)).1.2.1
  have bp54:=(hsecond (at80 j 54)).1.2.1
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
  have phase47 : ((47 : Fin 80).val%4)=3 := by
    change (47 : Nat)%4=3
    decide +kernel
  have phase48 : ((48 : Fin 80).val%4)=0 := by
    change (48 : Nat)%4=0
    decide +kernel
  have f42:=lowThirtyLinkAt _ _ _ hfourth j 42 43 (by rfl)
  simp only [phase42] at f42
  have f44:=lowThirtyLinkAt _ _ _ hfourth j 44 45 (by rfl)
  simp only [phase44] at f44
  have f45:=lowThirtyLinkAt _ _ _ hfourth j 45 46 (by rfl)
  simp only [phase45] at f45
  have f46:=lowThirtyLinkAt _ _ _ hfourth j 46 47 (by rfl)
  simp only [phase46] at f46
  have f47:=lowThirtyLinkAt _ _ _ hfourth j 47 48 (by rfl)
  simp only [phase47] at f47
  have f48:=lowThirtyLinkAt _ _ _ hfourth j 48 49 (by rfl)
  simp only [phase48] at f48
  have g40:=lowThirtyLinkAt _ _ _ hfifth j 40 41 (by rfl)
  simp only [phase40] at g40
  have g41:=lowThirtyLinkAt _ _ _ hfifth j 41 42 (by rfl)
  simp only [phase41] at g41
  have g42:=lowThirtyLinkAt _ _ _ hfifth j 42 43 (by rfl)
  simp only [phase42] at g42
  have g43:=lowThirtyLinkAt _ _ _ hfifth j 43 44 (by rfl)
  simp only [phase43] at g43
  have g44:=lowThirtyLinkAt _ _ _ hfifth j 44 45 (by rfl)
  simp only [phase44] at g44
  have g45:=lowThirtyLinkAt _ _ _ hfifth j 45 46 (by rfl)
  simp only [phase45] at g45
  have g46:=lowThirtyLinkAt _ _ _ hfifth j 46 47 (by rfl)
  simp only [phase46] at g46
  have g47:=lowThirtyLinkAt _ _ _ hfifth j 47 48 (by rfl)
  simp only [phase47] at g47
  have k42:=lowThirtyLinkAt _ _ _ hsixth j 42 43 (by rfl)
  simp only [phase42] at k42
  have k43:=lowThirtyLinkAt _ _ _ hsixth j 43 44 (by rfl)
  simp only [phase43] at k43
  have k44:=lowThirtyLinkAt _ _ _ hsixth j 44 45 (by rfl)
  simp only [phase44] at k44
  rw [r42eq,z42eq,z43eq] at f42
  rw [r44eq,z44eq] at f44
  rw [r45eq] at f45
  rw [r47eq] at f47
  rw [s40eq,a40eq] at g40
  rw [s41eq] at g41
  rw [s43eq] at g43
  have shape42 : (s (at80 j 42)).lo=0 ∧
      (s (at80 j 42)).delay=(s (at80 j 42)).hi := by
    have raw:=f42
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at raw
    exact ⟨by omega,by omega⟩
  have modes:=local_left_modes
    (ls42 := shape42.1) (ds42 := shape42.2)
    (g40 := g40) (g41 := g41) (g42 := g42) (g43 := g43)
    (bt40 := (ht (at80 j 40)).2.1) (bt41 := (ht (at80 j 41)).2.1)
    (bt42 := (ht (at80 j 42)).2.1) (bt43 := (ht (at80 j 43)).2.1)
  by_cases hsmall : a (at80 j 44)≤1
  · obtain ⟨oneA,s44eq,ls45,ds45,ls46,ds46,contact47⟩ :=
      local_small_right
        (h := (p (at80 j 52)).hi) (k := (p (at80 j 54)).hi)
        (bh := bp52) (bk := bp54) (small := hsmall)
        (lr46 := lr46) (dr46 := dr46) (lr48 := lr48) (dr48 := dr48)
        (boundary := lowBoundary)
        (f44 := f44) (f45 := f45) (f46 := f46) (f47 := f47) (f48 := f48)
        (g44 := g44)
        (bs45 := (hs (at80 j 45)).2.1) (bs46 := (hs (at80 j 46)).2.1)
        (bs47 := (hs (at80 j 47)).2.1) (bs48 := (hs (at80 j 48)).2.1)
        (bt44 := (ht (at80 j 44)).2.1)
    have middlePair : t (at80 j 42)=(⟨0,1,0⟩ : Port) ∧
        t (at80 j 43)=(⟨1,1,0⟩ : Port) := by
      rcases modes with hz | hone | hnine
      · omega
      · exact hone.2
      · omega
    rw [s44eq,oneA] at g44
    rw [middlePair.1] at k42
    rw [middlePair.2] at k43
    exact local_one_no_next
      (ls45 := ls45) (ds45 := ds45) (ls46 := ls46) (ds46 := ds46)
      (contact47 := contact47)
      (g44 := g44) (g45 := g45) (g46 := g46) (g47 := g47)
      (k42 := k42) (k43 := k43) (k44 := k44)
      (bt45 := (ht (at80 j 45)).2.1) (bt46 := (ht (at80 j 46)).2.1)
      (bt47 := (ht (at80 j 47)).2.1)
      (bu43 := (hu (at80 j 43)).2.1) (bu44 := (hu (at80 j 44)).2.1)
  · have nineA : a (at80 j 44)=9 := by
      rcases modes with hz | hone | hnine
      · omega
      · have h1:=hone.1
        omega
      · exact hnine
    rw [nineA] at g44
    obtain ⟨s44eq,s45eq⟩ := local_nine_pair
      (h := (p (at80 j 52)).hi) (bh := bp52)
      (lr46 := lr46) (dr46 := dr46) (lr48 := lr48) (dr48 := dr48)
      (boundary := highBoundary)
      (f44 := f44) (f45 := f45) (f46 := f46) (f47 := f47) (f48 := f48)
      (g44 := g44)
      (bs45 := (hs (at80 j 45)).2.1) (bs46 := (hs (at80 j 46)).2.1)
      (bs47 := (hs (at80 j 47)).2.1) (bs48 := (hs (at80 j 48)).2.1)
      (bt44 := (ht (at80 j 44)).2.1)
    have hj:=j.isLt
    have val44 : (44 : Fin 80).val=44 := rfl
    have val45 : (45 : Fin 80).val=45 := rfl
    have moving : (at80 j 44).val%4=0 := by
      dsimp only [at80]
      simp only [val44]
      omega
    have next : tick (at80 j 44)=at80 j 45 := by
      apply Fin.ext
      dsimp only [tick,at80]
      simp only [val44,val45]
      omega
    have pair : MovingNinePair s (at80 j 44) :=
      ⟨s44eq,by simpa only [next] using s45eq⟩
    have tail : Joined (a::b::c::cs) s (fun i => portFamily i.val (E i)) :=
      ⟨t,hfifth,⟨u,hsixth,⟨v,hseventh,htail⟩⟩⟩
    exact (moving_nine_pair_no_terminal_cap E (a::b::c::cs) s _ moving pair) tail

#print axioms b_one_one38_ten_high_fifty_no_terminal_cap
end Rec0Rotation.CompactDonorTenHighFiftyObstruction
