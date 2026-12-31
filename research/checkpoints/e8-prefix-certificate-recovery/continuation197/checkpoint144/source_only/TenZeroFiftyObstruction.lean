import CompactDonorLow30One38TenZeroFifty
import CompactDonorZero50Low48Fifth
import CompactDonorPersistentNinePair

/-! The SAME coefficient-ten/zero-H50 branch cannot reach the full
terminal family. The proof retains both actual T36 carries. Its finite
right contact either contradicts an original Step or produces the
existing growing109/odd000 pair in the SAME sixth target. -/
namespace Rec0Rotation.CompactDonorTenZeroFiftyObstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38OtherModes
open Rec0Rotation.CompactDonorLow30One38TenZeroFifty
open Rec0Rotation.CompactDonorZero50Low48Fifth
open Rec0Rotation.CompactDonorPersistentNinePair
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
    (g43 : Step 3 (⟨0,0,0⟩ : Port) a43 a44 t43)
    (bt40 : t40.hi≤1) (bt41 : t41.hi≤1)
    (bt42 : t42.hi≤1) (bt43 : t43.hi≤1) :
    (t41=(⟨1,0,0⟩ : Port) ∧ t42=(⟨0,0,9⟩ : Port) ∧
      t43=(⟨0,0,0⟩ : Port)) ∨
    (t42.lo=1 ∧ t42.delay=7+t42.hi ∧
      t43=(⟨0,t43.hi,0⟩ : Port) ∧ a44=16+t43.hi) ∨
    (t42.lo=1 ∧ t42.delay=8+t42.hi ∧
      t43=(⟨0,0,0⟩ : Port) ∧ a44=18) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g40 g41
  have range41 : 8≤a41 ∧ a41≤9 := by omega
  have modes42 : a42=9 ∨ a42=17 ∨ a42=18 := by omega
  have bs42:=g42.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g42 g43
  rcases modes42 with h9 | h17 | h18
  · have zero42 : s42.hi=0 := by omega
    have eq43 : a43=9 := by omega
    have p41 : t41=(⟨1,0,0⟩ : Port) :=
      lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega)
    have p42 : t42=(⟨0,0,9⟩ : Port) :=
      lowThirtyPortEq _ 0 0 9 (by omega) (by omega) (by omega)
    have p43 : t43=(⟨0,0,0⟩ : Port) :=
      lowThirtyPortEq _ 0 0 0 (by omega) (by omega) (by omega)
    exact Or.inl ⟨p41,p42,p43⟩
  · have one42 : s42.hi=1 := by omega
    have eq43 : a43=8 := by omega
    have p43 : t43=(⟨0,t43.hi,0⟩ : Port) :=
      lowThirtyPortEq _ 0 t43.hi 0 (by omega) rfl (by omega)
    exact Or.inr (Or.inl ⟨by omega,by omega,p43,by omega⟩)
  · have one42 : s42.hi=1 := by omega
    have eq43 : a43=9 := by omega
    have p43 : t43=(⟨0,0,0⟩ : Port) :=
      lowThirtyPortEq _ 0 0 0 (by omega) (by omega) (by omega)
    exact Or.inr (Or.inr ⟨by omega,by omega,p43,by omega⟩)

private theorem local_nine_no_next
    (u41 u42 u43 : Port) (b41 b42 b43 b44 : Nat)
    (k41 : Step 1 (⟨1,0,0⟩ : Port) b41 b42 u41)
    (k42 : Step 2 (⟨0,0,9⟩ : Port) b42 b43 u42)
    (k43 : Step 3 (⟨0,0,0⟩ : Port) b43 b44 u43) : False := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at k41 k42 k43
  have upper41 : b41≤9 := by omega
  have upper42 : b42≤9 := by omega
  have upper43 : b43≤9 := by omega
  have eq43 : b43=b42+9 := by omega
  have zero42 : b42=0 := by omega
  omega

private theorem local_right_modes
    (r46 s44 s45 s46 t44 : Port)
    (z45 z46 z47 a44 a45 : Nat)
    (lr46 : r46.lo=1) (dr46 : r46.delay=3+r46.hi)
    (range44 : 16≤a44 ∧ a44≤18) (choices47 : z47=4 ∨ z47=8)
    (f44 : Step 0 (⟨0,0,5⟩ : Port) 5 z45 s44)
    (f45 : Step 1 (⟨0,1,0⟩ : Port) z45 z46 s45)
    (f46 : Step 2 r46 z46 z47 s46)
    (g44 : Step 0 s44 a44 a45 t44)
    (bs45 : s45.hi≤1) (bs46 : s46.hi≤1) (bt44 : t44.hi≤1) :
    (a44=16 ∧ s45=(⟨1,0,0⟩ : Port) ∧ z47=8 ∧
      t44.lo=1 ∧ a45=6+t44.hi+t44.delay) ∨
    (a44=18 ∧ s45=(⟨1,1,0⟩ : Port) ∧
      s46=(⟨1,1,0⟩ : Port) ∧ z47=4 ∧
      t44.lo=1 ∧ a45=8+t44.hi+t44.delay) := by
  have br46:=f46.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44 g44
  have hs44 : s44.hi=1 := by omega
  have ds44 : s44.delay+10=a44 := by omega
  have balance45 : z45+4=a44 := by omega
  have lt44 : t44.lo=1 := by omega
  have modes44 : a44=16 ∨ a44=17 ∨ a44=18 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f45 f46
  rcases modes44 with h16 | h17 | h18
  · have eq45 : z45=12 := by omega
    have range46 : 4≤z46 ∧ z46≤5 := by omega
    have zeroF : r46.hi=0 := by omega
    have eq47 : z47=z46+4 := by omega
    have eq46 : z46=4 := by omega
    have p45 : s45=(⟨1,0,0⟩ : Port) :=
      lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega)
    exact Or.inl ⟨h16,p45,by omega,lt44,by omega⟩
  · have eq45 : z45=13 := by omega
    have range46 : 6≤z46 ∧ z46≤7 := by omega
    have zeroF : r46.hi=0 := by omega
    have eq47 : z47=z46+4 := by omega
    omega
  · have eq45 : z45=14 := by omega
    have range46 : 8≤z46 ∧ z46≤9 := by omega
    have eq46 : z46=9 := by omega
    have oneF : r46.hi=1 := by omega
    have p45 : s45=(⟨1,1,0⟩ : Port) :=
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)
    have p46 : s46=(⟨1,1,0⟩ : Port) :=
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)
    exact Or.inr ⟨h18,p45,p46,by omega,lt44,by omega⟩

private theorem local_sixteen_no_next
    (t42 t44 t45 u42 u43 u44 : Port)
    (b42 b43 b44 b45 a45 a46 : Nat)
    (lt42 : t42.lo=1) (dt42 : t42.delay=7+t42.hi)
    (lt44 : t44.lo=1) (ea45 : a45=6+t44.hi+t44.delay)
    (k42 : Step 2 t42 b42 b43 u42)
    (k43 : Step 3 (⟨0,0,0⟩ : Port) b43 b44 u43)
    (k44 : Step 0 t44 b44 b45 u44)
    (g45 : Step 1 (⟨1,0,0⟩ : Port) a45 a46 t45) : False := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at k42 k43 k44 g45
  have lower43 : 7≤b43 := by omega
  have upper43 : b43≤9 := by omega
  have balance44 : b44=2*b43+u43.hi := by omega
  have lower44 : 14≤b44 := by omega
  have high44 : t44.hi=1 := by omega
  have delay44 : 5≤t44.delay := by omega
  have upper45 : a45≤9 := by omega
  omega

private theorem local_eighteen_right_bound
    (s48 t45 t46 t47 t48 : Port) (a45 a46 a47 a48 a49 : Nat)
    (lower45 : 16≤a45) (hs48 : s48.hi=0)
    (g45 : Step 1 (⟨1,1,0⟩ : Port) a45 a46 t45)
    (g46 : Step 2 (⟨1,1,0⟩ : Port) a46 a47 t46)
    (g47 : Step 3 (⟨0,0,0⟩ : Port) a47 a48 t47)
    (g48 : Step 0 s48 a48 a49 t48) :
    a45=16 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g45 g46 g47 g48
  have balance46 : a46+19=2*a45+t45.hi := by omega
  have lower46 : 13≤a46 := by omega
  have balance47 : a47+9=a46 := by omega
  have lower47 : 4≤a47 := by omega
  have upper47 : a47≤9 := by omega
  have balance48 : a48=2*a47+t47.hi := by omega
  have upper48 : a48≤9 := by omega
  have eq47 : a47=4 := by omega
  have eq46 : a46=13 := by omega
  omega

private theorem local_eighteen_pair
    (t42 t44 s48 t45 t46 t47 t48 u42 u43 u44 : Port)
    (b42 b43 b44 b45 a45 a46 a47 a48 a49 : Nat)
    (lt42 : t42.lo=1) (dt42 : t42.delay=8+t42.hi)
    (lt44 : t44.lo=1) (ea45 : a45=8+t44.hi+t44.delay)
    (hs48 : s48.hi=0)
    (k42 : Step 2 t42 b42 b43 u42)
    (k43 : Step 3 (⟨0,0,0⟩ : Port) b43 b44 u43)
    (k44 : Step 0 t44 b44 b45 u44)
    (g45 : Step 1 (⟨1,1,0⟩ : Port) a45 a46 t45)
    (g46 : Step 2 (⟨1,1,0⟩ : Port) a46 a47 t46)
    (g47 : Step 3 (⟨0,0,0⟩ : Port) a47 a48 t47)
    (g48 : Step 0 s48 a48 a49 t48) :
    u42=(⟨1,0,9⟩ : Port) ∧ u43=(⟨0,0,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at k42 k43 k44
  have lower43 : 8≤b43 := by omega
  have upper43 : b43≤9 := by omega
  have balance44 : b44=2*b43+u43.hi := by omega
  have lower44 : 16≤b44 := by omega
  have high44 : t44.hi=1 := by omega
  have delay44 : 7≤t44.delay := by omega
  have lower45 : 16≤a45 := by omega
  have eq45 := local_eighteen_right_bound _ _ _ _ _ _ _ _ _ _
    lower45 hs48 g45 g46 g47 g48
  clear g45 g46 g47 g48
  have exactD44 : t44.delay=7 := by omega
  have eq44 : b44=16 := by omega
  have eq43 : b43=8 := by omega
  have zero42 : t42.hi=0 := by omega
  have upper42 : b42≤9 := by omega
  have eq42 : b42=9 := by omega
  have p42 : u42=(⟨1,0,9⟩ : Port) :=
    lowThirtyPortEq _ 1 0 9 (by omega) (by omega) (by omega)
  have p43 : u43=(⟨0,0,0⟩ : Port) :=
    lowThirtyPortEq _ 0 0 0 (by omega) (by omega) (by omega)
  exact ⟨p42,p43⟩

theorem b_one_one38_ten_zero_fifty_no_terminal_cap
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
    (hzero : (p (at80 j 50)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) : False := by
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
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
      _,_,_,r45eq,_,lr46,dr46⟩ :=
    ten_zero_fifty_readout B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hz41 hzero
  have contact := b_one_zero50_low48_five_links B p q r s t x y z a
    hfirst hsecond hthird hfourth hfifth j hB hzero q48zero
  have choices47 : z (at80 j 47)=4 ∨ z (at80 j 47)=8 := by
    rcases contact with low | high
    · exact Or.inl low.2.1
    · exact Or.inr high.2.1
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
  have g48:=lowThirtyLinkAt _ _ _ hfifth j 48 49 (by rfl)
  simp only [phase48] at g48
  have k41:=lowThirtyLinkAt _ _ _ hsixth j 41 42 (by rfl)
  simp only [phase41] at k41
  have k42:=lowThirtyLinkAt _ _ _ hsixth j 42 43 (by rfl)
  simp only [phase42] at k42
  have k43:=lowThirtyLinkAt _ _ _ hsixth j 43 44 (by rfl)
  simp only [phase43] at k43
  have k44:=lowThirtyLinkAt _ _ _ hsixth j 44 45 (by rfl)
  simp only [phase44] at k44
  rw [r42eq,z42eq,z43eq] at f42
  rw [r44eq,z44eq] at f44
  rw [r45eq] at f45
  rw [s40eq,a40eq] at g40
  rw [s41eq] at g41
  rw [s43eq] at g43
  have shape42 : (s (at80 j 42)).lo=0 ∧
      (s (at80 j 42)).delay=(s (at80 j 42)).hi := by
    have raw:=f42
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at raw
    exact ⟨by omega,by omega⟩
  have modes := local_left_modes _ _ _ _ _ _ _ _ _
    shape42.1 shape42.2 g40 g41 g42 g43
    (ht (at80 j 40)).2.1 (ht (at80 j 41)).2.1
    (ht (at80 j 42)).2.1 (ht (at80 j 43)).2.1
  rcases modes with nine | sixteen | eighteen
  · rcases nine with ⟨t41eq,t42eq,t43eq⟩
    rw [t41eq] at k41
    rw [t42eq] at k42
    rw [t43eq] at k43
    exact local_nine_no_next _ _ _ _ _ _ _ k41 k42 k43
  · rcases sixteen with ⟨lt42,dt42,t43eq,a44eq⟩
    have bt43 := (ht (at80 j 43)).2.1
    have range44 : 16≤a (at80 j 44) ∧ a (at80 j 44)≤18 := by omega
    have right := local_right_modes _ _ _ _ _ _ _ _ _ _
      lr46 dr46 range44 choices47 f44 f45 f46 g44
      (hs (at80 j 45)).2.1 (hs (at80 j 46)).2.1 (ht (at80 j 44)).2.1
    rcases right with low | high
    · rcases low with ⟨a44sixteen,s45eq,_,lt44,ea45⟩
      have zero43 : (t (at80 j 43)).hi=0 := by omega
      have t43zero : t (at80 j 43)=(⟨0,0,0⟩ : Port) := by
        simpa only [zero43] using t43eq
      rw [t43zero] at k43
      rw [s45eq] at g45
      exact local_sixteen_no_next _ _ _ _ _ _ _ _ _ _ _ _
        lt42 dt42 lt44 ea45 k42 k43 k44 g45
    · have a44eighteen:=high.1
      omega
  · rcases eighteen with ⟨lt42,dt42,t43eq,a44eq⟩
    have range44 : 16≤a (at80 j 44) ∧ a (at80 j 44)≤18 := by omega
    have right := local_right_modes _ _ _ _ _ _ _ _ _ _
      lr46 dr46 range44 choices47 f44 f45 f46 g44
      (hs (at80 j 45)).2.1 (hs (at80 j 46)).2.1 (ht (at80 j 44)).2.1
    rcases right with low | high
    · have a44sixteen:=low.1
      omega
    · rcases high with ⟨_,s45eq,s46eq,z47eq,lt44,ea45⟩
      have lowContact : s (at80 j 47)=(⟨0,0,0⟩ : Port) ∧
          (s (at80 j 48)).hi=0 := by
        rcases contact with low | high
        · exact ⟨low.2.2.2.1,low.2.2.2.2⟩
        · have h8:=high.2.1
          omega
      rw [t43eq] at k43
      rw [s45eq] at g45
      rw [s46eq] at g46
      rw [lowContact.1] at g47
      obtain ⟨u42eq,u43eq⟩ := local_eighteen_pair
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        lt42 dt42 lt44 ea45 lowContact.2
        k42 k43 k44 g45 g46 g47 g48
      have hj:=j.isLt
      have val42 : (42 : Fin 80).val=42 := rfl
      have val43 : (43 : Fin 80).val=43 := rfl
      have growing : (at80 j 42).val%4=2 := by
        dsimp only [at80]
        simp only [val42]
        omega
      have next : tick (at80 j 42)=at80 j 43 := by
        apply Fin.ext
        dsimp only [tick,at80]
        simp only [val42,val43]
        omega
      have pair : NinePair u (at80 j 42) :=
        ⟨u42eq,by simpa only [next] using u43eq⟩
      have tail : Joined (c::cs) u (fun i => portFamily i.val (E i)) :=
        ⟨v,hseventh,htail⟩
      exact (nine_pair_no_terminal_cap E (c::cs) u _ growing pair) tail

#print axioms b_one_one38_ten_zero_fifty_no_terminal_cap
end Rec0Rotation.CompactDonorTenZeroFiftyObstruction
