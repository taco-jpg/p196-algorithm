import CompactDonorNineLow38High43
import CompactDonorZeroFiftyNextLink

/-! A necessary right contact for the SAME low38/high43 finite-cap arm.
All target bounds are supplied by the next actual Link or the actual Joined tail. -/
namespace Rec0Rotation.CompactDonorNineLow38High43Right
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorNineLow39Left
open Rec0Rotation.CompactDonorNineLow38High43
open Rec0Rotation.CompactDonorZero50Low48Fifth
open Rec0Rotation.CompactDonorZeroFiftyNextLink
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_boundary44
    (s44 t44 : Port) (z45 a45 : Nat)
    (f44 : Step 0 (⟨0,0,5⟩ : Port) 5 z45 s44)
    (g44 : Step 0 s44 5 a45 t44)
    (bt44 : t44.hi≤1) :
    s44=(⟨0,0,5⟩ : Port) ∧ z45=10 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44 g44
  exact ⟨lowThirtyPortEq _ 0 0 5 (by omega) (by omega) (by omega),by omega⟩

private theorem local_fourth_right
    (r46 s45 s46 : Port) (z46 z47 : Nat)
    (lr46 : r46.lo=1) (dr46 : r46.delay=3+r46.hi)
    (choices : z47=4 ∨ z47=8)
    (f45 : Step 1 (⟨0,1,0⟩ : Port) 10 z46 s45)
    (f46 : Step 2 r46 z46 z47 s46)
    (bs45 : s45.hi≤1) (bs46 : s46.hi≤1) :
    s45=(⟨1,0,0⟩ : Port) ∧ z46=0 ∧ z47=4 ∧
    s46.lo=0 ∧ s46.delay=s46.hi := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f45 f46
  have bound46 : z46≤1 := by omega
  have hr46 : r46.hi=0 := by omega
  have join47 : z47=z46+4 := by omega
  have ez46 : z46=0 := by
    rcases choices with four | eight <;> omega
  exact ⟨lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega),
    ez46,by omega,by omega,by omega⟩

private theorem local_small_a47
    (t47 s48 t48 : Port) (a47 a48 a49 z49 : Nat)
    (upper49 : z49≤14)
    (f47 : Step 3 (⟨0,0,0⟩ : Port) a47 a48 t47)
    (f48 : Step 0 (⟨0,0,9⟩ : Port) 9 z49 s48)
    (g48 : Step 0 s48 a48 a49 t48)
    (bt47 : t47.hi≤1) (bt48 : t48.hi≤1) :
    a47≤2 ∧ a48=2*a47+t47.hi ∧ z49=9+a48 ∧
    t47=(⟨0,t47.hi,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f47 f48 g48
  have hs48 : s48.hi=0 := by omega
  have ls48 : s48.lo=0 := by omega
  have upper47 : a47≤9 := by omega
  have upper48 : a48≤9 := by omega
  have eq48 : a48=2*a47+t47.hi := by omega
  have eq49 : z49=9+a48 := by omega
  exact ⟨by omega,eq48,eq49,
    lowThirtyPortEq _ 0 t47.hi 0 (by omega) rfl (by omega)⟩

private theorem local_fifth_right
    (s46 t44 t45 t46 : Port) (a45 a46 a47 : Nat)
    (ls46 : s46.lo=0) (ds46 : s46.delay=s46.hi)
    (small47 : a47≤2)
    (f44 : Step 0 (⟨0,0,5⟩ : Port) 5 a45 t44)
    (f45 : Step 1 (⟨1,0,0⟩ : Port) a45 a46 t45)
    (f46 : Step 2 s46 a46 a47 t46)
    (bt44 : t44.hi≤1) (bt45 : t45.hi≤1) (bt46 : t46.hi≤1) :
    a45=5 ∧ t44=(⟨0,0,0⟩ : Port) ∧ t45=(⟨0,0,0⟩ : Port) ∧
    a46=11 ∧ s46=(⟨0,1,1⟩ : Port) ∧ a47=2 ∧
    t46.lo=1 ∧ t46.delay=1+t46.hi := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44 f45 f46
  have lower45 : 5≤a45 := by omega
  have upper45 : a45≤9 := by omega
  have notnine : a45≠9 := by
    intro hnine
    have ea46 : a46=9 := by omega
    omega
  have upper45eight : a45≤8 := by omega
  have eq46 : a46=2*a45+1+t45.hi := by omega
  have lower46 : 11≤a46 := by omega
  have hs46 : s46.hi=1 := by omega
  have eq47 : a47+9=a46 := by omega
  have ea46 : a46=11 := by omega
  have ea45 : a45=5 := by omega
  exact ⟨ea45,lowThirtyPortEq _ 0 0 0 (by omega) (by omega) (by omega),
    lowThirtyPortEq _ 0 0 0 (by omega) (by omega) (by omega),
    ea46,lowThirtyPortEq _ 0 1 1 ls46 hs46 (by omega),
    by omega,by omega,by omega⟩

private theorem local_sixth_zero44
    (u44 : Port) (b44 b45 : Nat)
    (f44 : Step 0 (⟨0,0,0⟩ : Port) b44 b45 u44)
    (bu44 : u44.hi≤1) :
    b44=0 ∧ u44.lo=0 ∧ b45=u44.delay+u44.hi := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44
  have eb44 : b44=0 := by omega
  exact ⟨eb44,by omega,by omega⟩

private theorem local_sixth43
    (u43 : Port) (b43 : Nat)
    (f43 : Step 3 (⟨0,1,0⟩ : Port) b43 0 u43)
    (bu43 : u43.hi≤1) :
    b43=10 ∧ u43=(⟨1,0,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f43
  have eb43 : b43=10 := by omega
  exact ⟨eb43,lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega)⟩

private theorem local_sixth_prefix
    (t42 u40 u41 u42 : Port) (b41 b42 : Nat)
    (lt42 : t42.lo=1) (dt42 : t42.delay=1+t42.hi)
    (f40 : Step 0 (⟨1,1,7⟩ : Port) 16 b41 u40)
    (f41 : Step 1 (⟨1,1,0⟩ : Port) b41 b42 u41)
    (f42 : Step 2 t42 b42 10 u42)
    (bu40 : u40.hi≤1) (du40 : u40.delay≤9)
    (bu41 : u41.hi≤1) (bu42 : u42.hi≤1) :
    t42=(⟨1,0,1⟩ : Port) ∧ b41=13 ∧ b42=8 ∧
    u41=(⟨1,1,0⟩ : Port) ∧ u42.lo=0 ∧ u42.delay=8+u42.hi := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f40 f41 f42
  have upper41 : b41≤16 := by omega
  have choices42 : (t42.hi=0 ∧ b42=8) ∨ (t42.hi=1 ∧ b42=17) := by omega
  have eb42 : b42=8 := by
    rcases choices42 with low | high
    · exact low.2
    · omega
  have ht42 : t42.hi=0 := by omega
  have eb41 : b41=13 := by omega
  exact ⟨lowThirtyPortEq _ 1 0 1 lt42 ht42 (by omega),eb41,eb42,
    lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega),
    by omega,by omega⟩

private theorem local_seventh_choices44
    (u42 v42 v43 : Port) (c42 c43 c44 : Nat)
    (lu42 : u42.lo=0) (du42 : u42.delay=8+u42.hi)
    (f42 : Step 2 u42 c42 c43 v42)
    (f43 : Step 3 (⟨1,0,0⟩ : Port) c43 c44 v43)
    (bv42 : v42.hi≤1) (bv43 : v43.hi≤1) :
    c44=9 ∨ c44=17 ∨ c44=18 := by
  have bits42 : u42.hi=0 ∨ u42.hi=1 := by
    have bounded:=f42.1.2.1
    omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f42 f43
  rcases bits42 with zero | one <;> omega

private theorem local_right_modes
    (u44 u45 u46 t46 v44 : Port) (b45 b46 b47 c44 c45 : Nat)
    (lu44 : u44.lo=0) (join45 : b45=u44.delay+u44.hi)
    (lt46 : t46.lo=1) (dt46 : t46.delay=1+t46.hi)
    (choices44 : c44=9 ∨ c44=17 ∨ c44=18)
    (f45 : Step 1 (⟨0,0,0⟩ : Port) b45 b46 u45)
    (f46 : Step 2 t46 b46 b47 u46)
    (g44 : Step 0 u44 c44 c45 v44)
    (bu45 : u45.hi≤1) (bu46 : u46.hi≤1) (bv44 : v44.hi≤1) :
    t46=(⟨1,1,2⟩ : Port) ∧ u45=(⟨0,u45.hi,0⟩ : Port) ∧
    b46=2*b45+u45.hi ∧ b47+7=b46 ∧
    ((c44=9 ∧ u44=(⟨0,0,9⟩ : Port) ∧ b45=9) ∨
     (c44=17 ∧ u44=(⟨0,1,7⟩ : Port) ∧ b45=8) ∨
     (c44=18 ∧ u44=(⟨0,1,8⟩ : Port) ∧ b45=9)) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f45 f46 g44
  have modes :
      (c44=9 ∧ u44=(⟨0,0,9⟩ : Port) ∧ b45=9) ∨
      (c44=17 ∧ u44=(⟨0,1,7⟩ : Port) ∧ b45=8) ∨
      (c44=18 ∧ u44=(⟨0,1,8⟩ : Port) ∧ b45=9) := by
    rcases choices44 with nine | seventeen | eighteen
    · exact Or.inl ⟨nine,
        lowThirtyPortEq _ 0 0 9 lu44 (by omega) (by omega),by omega⟩
    · exact Or.inr (Or.inl ⟨seventeen,
        lowThirtyPortEq _ 0 1 7 lu44 (by omega) (by omega),by omega⟩)
    · exact Or.inr (Or.inr ⟨eighteen,
        lowThirtyPortEq _ 0 1 8 lu44 (by omega) (by omega),by omega⟩)
  have lower45 : 8≤b45 := by
    rcases modes with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
  have eq46 : b46=2*b45+u45.hi := by omega
  have ht46 : t46.hi=1 := by omega
  have eq47 : b47+7=b46 := by omega
  exact ⟨lowThirtyPortEq _ 1 1 2 lt46 ht46 (by omega),
    lowThirtyPortEq _ 0 u45.hi 0 (by omega) rfl (by omega),
    eq46,eq47,modes⟩

theorem b_one_one38_nine_low38_right_contact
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
    t (at80 j 42)=(⟨1,0,1⟩ : Port) ∧
    a (at80 j 45)=5 ∧ t (at80 j 44)=(⟨0,0,0⟩ : Port) ∧
    t (at80 j 45)=(⟨0,0,0⟩ : Port) ∧ a (at80 j 46)=11 ∧
    a (at80 j 47)=2 ∧ t (at80 j 46)=(⟨1,1,2⟩ : Port) ∧
    t (at80 j 47)=(⟨0,(t (at80 j 47)).hi,0⟩ : Port) ∧
    a (at80 j 48)=4+(t (at80 j 47)).hi ∧
    z (at80 j 49)=13+(t (at80 j 47)).hi ∧
    b (at80 j 41)=13 ∧ b (at80 j 42)=8 ∧
    b (at80 j 43)=10 ∧ b (at80 j 44)=0 ∧
    u (at80 j 41)=(⟨1,1,0⟩ : Port) ∧
    u (at80 j 43)=(⟨1,0,0⟩ : Port) ∧
    (u (at80 j 42)).lo=0 ∧
    (u (at80 j 42)).delay=8+(u (at80 j 42)).hi ∧
    u (at80 j 45)=(⟨0,(u (at80 j 45)).hi,0⟩ : Port) ∧
    b (at80 j 46)=2*b (at80 j 45)+(u (at80 j 45)).hi ∧
    b (at80 j 47)+7=b (at80 j 46) ∧
    ((c (at80 j 44)=9 ∧ u (at80 j 44)=(⟨0,0,9⟩ : Port) ∧
        b (at80 j 45)=9) ∨
     (c (at80 j 44)=17 ∧ u (at80 j 44)=(⟨0,1,7⟩ : Port) ∧
        b (at80 j 45)=8) ∨
     (c (at80 j 44)=18 ∧ u (at80 j 44)=(⟨0,1,8⟩ : Port) ∧
        b (at80 j 45)=9)) := by
  have high43:=b_one_one38_nine_low38_high43 B p q r s t u v x y z a b c
    hfirst hsecond hthird hfourth hfifth hsixth hseventh
    j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail
  obtain ⟨hp50,_,_,_,er44,_,_,ez44,_,hq48,_,_,_,er45,_,lr46,dr46,_,_,_,_,_,_,_,_,_,_⟩ :=
    b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  obtain ⟨_,_,et40,et41,eb40,_,_,_,join44,shape42,shape43,_,_,_⟩ :=
    b_one_one38_nine_low39_low38 B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK0 E cs htail
  have ea44 : a (at80 j 44)=5 := by simpa only [high43] using join44
  have et43 : t (at80 j 43)=(⟨0,1,0⟩ : Port) := by
    simpa only [high43] using shape43
  have lt42 : (t (at80 j 42)).lo=1 := by
    have h:=congrArg Port.lo shape42
    change (t (at80 j 42)).lo=1 at h
    exact h
  have dt42 : (t (at80 j 42)).delay=1+(t (at80 j 42)).hi := by
    have h:=congrArg Port.delay shape42
    change (t (at80 j 42)).delay=1+(t (at80 j 42)).hi at h
    exact h
  have tail48:=b_one_zero50_low48_five_links B p q r s t x y z a
    hfirst hsecond hthird hfourth hfifth j hB hp50 hq48
  have choices47 : z (at80 j 47)=4 ∨ z (at80 j 47)=8 := by
    rcases tail48 with low | high
    · exact Or.inl low.2.1
    · exact Or.inr high.2.1
  have upper49:=(b_one_five_links_zero_fifty B p q r s t x y z a
    hfirst hsecond hthird hfourth hfifth j hB hp50).coefficient49Upper
  have hv : ∀ i : Time, Valid i.val (v i) :=
    fun i => (joined_rows_physical E cs v htail i).1
  have phase40 : (40 : Fin 80).val%4=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have phase41 : (41 : Fin 80).val%4=1 := by
    change (41 : Nat)%4=1
    decide +kernel
  have phase42 : (42 : Fin 80).val%4=2 := by
    change (42 : Nat)%4=2
    decide +kernel
  have phase43 : (43 : Fin 80).val%4=3 := by
    change (43 : Nat)%4=3
    decide +kernel
  have phase44 : (44 : Fin 80).val%4=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have phase45 : (45 : Fin 80).val%4=1 := by
    change (45 : Nat)%4=1
    decide +kernel
  have phase46 : (46 : Fin 80).val%4=2 := by
    change (46 : Nat)%4=2
    decide +kernel
  have phase47 : (47 : Fin 80).val%4=3 := by
    change (47 : Nat)%4=3
    decide +kernel
  have phase48 : (48 : Fin 80).val%4=0 := by
    change (48 : Nat)%4=0
    decide +kernel
  have f4_44 : Step 0 (⟨0,0,5⟩ : Port) 5
      (z (at80 j 45)) (s (at80 j 44)) := by
    simpa only [phase44,er44,ez44] using
      (lowThirtyLinkAt _ _ _ hfourth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have f5_44raw : Step 0 (s (at80 j 44)) 5
      (a (at80 j 45)) (t (at80 j 44)) := by
    simpa only [phase44,ea44] using
      (lowThirtyLinkAt _ _ _ hfifth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  obtain ⟨es44,ez45⟩:=local_boundary44 (f44 := f4_44) (g44 := f5_44raw)
    (bt44 := (hsixth (at80 j 44)).1.2.1)
  have f4_45 : Step 1 (⟨0,1,0⟩ : Port) 10
      (z (at80 j 46)) (s (at80 j 45)) := by
    simpa only [phase45,er45,ez45] using
      (lowThirtyLinkAt _ _ _ hfourth j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have f4_46 : Step 2 (r (at80 j 46))
      (z (at80 j 46)) (z (at80 j 47)) (s (at80 j 46)) := by
    simpa only [phase46] using
      (lowThirtyLinkAt _ _ _ hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  obtain ⟨es45,ez46,ez47,ls46,ds46⟩:=local_fourth_right
    (lr46 := lr46) (dr46 := dr46) (choices := choices47)
    (f45 := f4_45) (f46 := f4_46)
    (bs45 := (hfifth (at80 j 45)).1.2.1)
    (bs46 := (hfifth (at80 j 46)).1.2.1)
  have low48 :
      r (at80 j 48)=(⟨0,0,9⟩ : Port) ∧ z (at80 j 47)=4 ∧ z (at80 j 48)=9 ∧
      s (at80 j 47)=(⟨0,0,0⟩ : Port) ∧ (s (at80 j 48)).hi=0 := by
    rcases tail48 with good | bad
    · exact good
    · have impossible:=bad.2.1
      omega
  obtain ⟨er48,_,ez48,es47,_⟩:=low48
  have f5_47 : Step 3 (⟨0,0,0⟩ : Port)
      (a (at80 j 47)) (a (at80 j 48)) (t (at80 j 47)) := by
    simpa only [phase47,es47] using
      (lowThirtyLinkAt _ _ _ hfifth j (47 : Fin 80) (48 : Fin 80) (by rfl))
  have f4_48 : Step 0 (⟨0,0,9⟩ : Port) 9
      (z (at80 j 49)) (s (at80 j 48)) := by
    simpa only [phase48,er48,ez48] using
      (lowThirtyLinkAt _ _ _ hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  have f5_48 : Step 0 (s (at80 j 48))
      (a (at80 j 48)) (a (at80 j 49)) (t (at80 j 48)) := by
    simpa only [phase48] using
      (lowThirtyLinkAt _ _ _ hfifth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  obtain ⟨small47,join48,join49,et47⟩:=local_small_a47
    (upper49 := upper49) (f47 := f5_47) (f48 := f4_48) (g48 := f5_48)
    (bt47 := (hsixth (at80 j 47)).1.2.1)
    (bt48 := (hsixth (at80 j 48)).1.2.1)
  have f5_44 : Step 0 (⟨0,0,5⟩ : Port) 5
      (a (at80 j 45)) (t (at80 j 44)) := by
    simpa only [es44] using f5_44raw
  have f5_45 : Step 1 (⟨1,0,0⟩ : Port)
      (a (at80 j 45)) (a (at80 j 46)) (t (at80 j 45)) := by
    simpa only [phase45,es45] using
      (lowThirtyLinkAt _ _ _ hfifth j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have f5_46 : Step 2 (s (at80 j 46))
      (a (at80 j 46)) (a (at80 j 47)) (t (at80 j 46)) := by
    simpa only [phase46] using
      (lowThirtyLinkAt _ _ _ hfifth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  obtain ⟨ea45,et44,et45,ea46,es46,ea47,lt46,dt46⟩:=local_fifth_right
    (ls46 := ls46) (ds46 := ds46) (small47 := small47)
    (f44 := f5_44) (f45 := f5_45) (f46 := f5_46)
    (bt44 := (hsixth (at80 j 44)).1.2.1)
    (bt45 := (hsixth (at80 j 45)).1.2.1)
    (bt46 := (hsixth (at80 j 46)).1.2.1)
  have ea48 : a (at80 j 48)=4+(t (at80 j 47)).hi := by
    simpa only [ea47] using join48
  have ez49 : z (at80 j 49)=13+(t (at80 j 47)).hi := by omega
  have f6_44 : Step 0 (⟨0,0,0⟩ : Port)
      (b (at80 j 44)) (b (at80 j 45)) (u (at80 j 44)) := by
    simpa only [phase44,et44] using
      (lowThirtyLinkAt _ _ _ hsixth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  obtain ⟨eb44,lu44,join45⟩:=local_sixth_zero44 (f44 := f6_44)
    (bu44 := (hseventh (at80 j 44)).1.2.1)
  have f6_43 : Step 3 (⟨0,1,0⟩ : Port)
      (b (at80 j 43)) 0 (u (at80 j 43)) := by
    simpa only [phase43,et43,eb44] using
      (lowThirtyLinkAt _ _ _ hsixth j (43 : Fin 80) (44 : Fin 80) (by rfl))
  obtain ⟨eb43,eu43⟩:=local_sixth43 (f43 := f6_43)
    (bu43 := (hseventh (at80 j 43)).1.2.1)
  have f6_40 : Step 0 (⟨1,1,7⟩ : Port) 16
      (b (at80 j 41)) (u (at80 j 40)) := by
    simpa only [phase40,et40,eb40] using
      (lowThirtyLinkAt _ _ _ hsixth j (40 : Fin 80) (41 : Fin 80) (by rfl))
  have f6_41 : Step 1 (⟨1,1,0⟩ : Port)
      (b (at80 j 41)) (b (at80 j 42)) (u (at80 j 41)) := by
    simpa only [phase41,et41] using
      (lowThirtyLinkAt _ _ _ hsixth j (41 : Fin 80) (42 : Fin 80) (by rfl))
  have f6_42 : Step 2 (t (at80 j 42))
      (b (at80 j 42)) 10 (u (at80 j 42)) := by
    simpa only [phase42,eb43] using
      (lowThirtyLinkAt _ _ _ hsixth j (42 : Fin 80) (43 : Fin 80) (by rfl))
  obtain ⟨et42,eb41,eb42,eu41,lu42,du42⟩:=local_sixth_prefix
    (lt42 := lt42) (dt42 := dt42) (f40 := f6_40) (f41 := f6_41) (f42 := f6_42)
    (bu40 := (hseventh (at80 j 40)).1.2.1)
    (du40 := (hseventh (at80 j 40)).1.2.2.1)
    (bu41 := (hseventh (at80 j 41)).1.2.1)
    (bu42 := (hseventh (at80 j 42)).1.2.1)
  have f7_42 : Step 2 (u (at80 j 42))
      (c (at80 j 42)) (c (at80 j 43)) (v (at80 j 42)) := by
    simpa only [phase42] using
      (lowThirtyLinkAt _ _ _ hseventh j (42 : Fin 80) (43 : Fin 80) (by rfl))
  have f7_43 : Step 3 (⟨1,0,0⟩ : Port)
      (c (at80 j 43)) (c (at80 j 44)) (v (at80 j 43)) := by
    simpa only [phase43,eu43] using
      (lowThirtyLinkAt _ _ _ hseventh j (43 : Fin 80) (44 : Fin 80) (by rfl))
  have choices44:=local_seventh_choices44 (lu42 := lu42) (du42 := du42)
    (f42 := f7_42) (f43 := f7_43)
    (bv42 := (hv (at80 j 42)).2.1) (bv43 := (hv (at80 j 43)).2.1)
  have f6_45 : Step 1 (⟨0,0,0⟩ : Port)
      (b (at80 j 45)) (b (at80 j 46)) (u (at80 j 45)) := by
    simpa only [phase45,et45] using
      (lowThirtyLinkAt _ _ _ hsixth j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have f6_46 : Step 2 (t (at80 j 46))
      (b (at80 j 46)) (b (at80 j 47)) (u (at80 j 46)) := by
    simpa only [phase46] using
      (lowThirtyLinkAt _ _ _ hsixth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  have f7_44 : Step 0 (u (at80 j 44))
      (c (at80 j 44)) (c (at80 j 45)) (v (at80 j 44)) := by
    simpa only [phase44] using
      (lowThirtyLinkAt _ _ _ hseventh j (44 : Fin 80) (45 : Fin 80) (by rfl))
  obtain ⟨et46,eu45,eb46,eb47,modes44⟩:=local_right_modes
    (lu44 := lu44) (join45 := join45) (lt46 := lt46) (dt46 := dt46)
    (choices44 := choices44) (f45 := f6_45) (f46 := f6_46) (g44 := f7_44)
    (bu45 := (hseventh (at80 j 45)).1.2.1)
    (bu46 := (hseventh (at80 j 46)).1.2.1) (bv44 := (hv (at80 j 44)).2.1)
  exact ⟨et42,ea45,et44,et45,ea46,ea47,et46,et47,ea48,ez49,
    eb41,eb42,eb43,eb44,eu41,eu43,lu42,du42,eu45,eb46,eb47,modes44⟩

#check @b_one_one38_nine_low38_right_contact
#print axioms b_one_one38_nine_low38_right_contact
end Rec0Rotation.CompactDonorNineLow38High43Right
