import CompactDonorLow30One38NineSixthMiddle
import CompactDonorZero50Low48Fifth

/-! The actual b39=9 arm retains the same seven Links and terminal tail.
The conclusion records the fourth, fifth, and sixth column contact. -/
namespace Rec0Rotation.CompactDonorNineHigh39Tail
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactDonorZero50Low48Fifth
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_fourth_tail
    (r46 s45 s46 : Port) (z45 z46 z47 : Nat)
    (lr46 : r46.lo=1) (dr46 : r46.delay=3+r46.hi)
    (choices : z47=4 ∨ z47=8)
    (g44 : Step 0 (⟨0,0,5⟩ : Port) 5 z45 (⟨0,1,3⟩ : Port))
    (g45 : Step 1 (⟨0,1,0⟩ : Port) z45 z46 s45)
    (g46 : Step 2 r46 z46 z47 s46)
    (bs45 : s45.hi≤1) (bs46 : s46.hi≤1) :
    z45=9 ∧ s45=(⟨0,1,0⟩ : Port) ∧ z46=9 ∧ z47=4 ∧
    r46=(⟨1,1,4⟩ : Port) ∧ s46=(⟨1,1,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g44 g45 g46
  have ez45 : z45=9 := by omega
  have hs45 : s45.hi=1 := by omega
  have ez46 : z46=9 := by omega
  have ez47 : z47=3+r46.hi := by omega
  have hr46 : r46.hi=1 := by
    rcases choices with four | eight <;> omega
  exact ⟨ez45,
    lowThirtyPortEq _ 0 1 0 (by omega) hs45 (by omega),
    ez46,by omega,
    lowThirtyPortEq _ 1 1 4 lr46 hr46 (by omega),
    lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)⟩

private theorem local_fifth_tail
    (t44 t45 t46 : Port) (a45 a46 a47 : Nat)
    (g44 : Step 0 (⟨0,1,3⟩ : Port) 13 a45 t44)
    (g45 : Step 1 (⟨0,1,0⟩ : Port) a45 a46 t45)
    (g46 : Step 2 (⟨1,1,0⟩ : Port) a46 a47 t46)
    (bt44 : t44.hi≤1) (dt44 : t44.delay≤9)
    (bt45 : t45.hi≤1) (bt46 : t46.hi≤1) :
    t44.lo=1 ∧ t44.delay+t44.hi=6 ∧
    a45=9 ∧ a46=9 ∧ a47=0 ∧
    t45=(⟨0,1,0⟩ : Port) ∧ t46=(⟨1,1,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g44 g45 g46
  have upper45 : a45≤13 := by omega
  have lower46 : 9≤a46 := by omega
  have ea45 : a45=9 := by omega
  have ht45 : t45.hi=1 := by omega
  have ea46 : a46=9 := by omega
  have ht46 : t46.hi=1 := by omega
  exact ⟨by omega,by omega,ea45,ea46,by omega,
    lowThirtyPortEq _ 0 1 0 (by omega) ht45 (by omega),
    lowThirtyPortEq _ 1 1 0 (by omega) ht46 (by omega)⟩

private theorem local_sixth_tail
    (t42 t44 u42 u43 u44 : Port) (b42 b43 b44 b45 : Nat)
    (lt42 : t42.lo=1) (dt42 : t42.delay=5+t42.hi)
    (lt44 : t44.lo=1) (dt44 : t44.delay+t44.hi=6)
    (g42 : Step 2 t42 b42 b43 u42)
    (g43 : Step 3 (⟨0,1,0⟩ : Port) b43 b44 u43)
    (g44 : Step 0 t44 b44 b45 u44)
    (bu43 : u43.hi≤1) (bu44 : u44.hi≤1) :
    t44=(⟨1,0,6⟩ : Port) ∧ b43=12 ∧ b44=5 ∧
    u43=(⟨1,1,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g42 g43 g44
  have upper43 : b43≤15 := by omega
  have bits44 : t44.hi=0 ∨ t44.hi=1 := by omega
  rcases bits44 with zero | one
  · have eb44 : b44=5 := by omega
    have eb43 : b43=12 := by omega
    exact ⟨lowThirtyPortEq _ 1 0 6 lt44 zero (by omega),
      eb43,eb44,lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)⟩
  · have eb44 : b44=14 := by omega
    have lower43 : 17≤b43 := by omega
    omega

theorem b_one_one38_nine_high39_tail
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
    (hhigh39 : b (at80 j ⟨39,by omega⟩)=9)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    r (at80 j 46)=(⟨1,1,4⟩ : Port) ∧
    s (at80 j 44)=(⟨0,1,3⟩ : Port) ∧
    z (at80 j 45)=9 ∧
    s (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
    z (at80 j 46)=9 ∧
    z (at80 j 47)=4 ∧
    z (at80 j 48)=9 ∧
    r (at80 j 48)=(⟨0,0,9⟩ : Port) ∧
    s (at80 j 46)=(⟨1,1,0⟩ : Port) ∧
    s (at80 j 47)=(⟨0,0,0⟩ : Port) ∧
    (s (at80 j 48)).hi=0 ∧
    a (at80 j 44)=13 ∧
    a (at80 j 45)=9 ∧
    a (at80 j 46)=9 ∧
    a (at80 j 47)=0 ∧
    t (at80 j 44)=(⟨1,0,6⟩ : Port) ∧
    t (at80 j 45)=(⟨0,1,0⟩ : Port) ∧
    t (at80 j 46)=(⟨1,1,0⟩ : Port) ∧
    b (at80 j 43)=12 ∧
    b (at80 j 44)=5 ∧
    u (at80 j 43)=(⟨1,1,0⟩ : Port) := by
  obtain ⟨hzero,_,_,_,hr44,_,_,hz44,_,hqlow,_,_,_,hr45,_,lr46,dr46,
      _,_,_,_,_,_,_,_,_,_⟩ :=
    b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  obtain ⟨_,_,_,middle⟩ :=
    b_one_one38_nine_sixth_middle B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  have high :
      a (at80 j ⟨44,by omega⟩)=13 ∧
      t (at80 j ⟨42,by omega⟩)=
        (⟨1,(t (at80 j ⟨42,by omega⟩)).hi,
          5+(t (at80 j ⟨42,by omega⟩)).hi⟩ : Port) ∧
      t (at80 j ⟨43,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
      s (at80 j ⟨44,by omega⟩)=(⟨0,1,3⟩ : Port) := by
    rcases middle with eight | nine
    · have hbad:=eight.1
      omega
    · rcases nine with ⟨_,_,_,_,_,_,_,ha44,_,ht42,ht43,hs44⟩
      exact ⟨ha44,ht42,ht43,hs44⟩
  rcases high with ⟨ha44,ht42,ht43,hs44⟩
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
  have hr44' : r (at80 j 44)=(⟨0,0,5⟩ : Port) := by
    simpa only [index44] using hr44
  have hz44' : z (at80 j 44)=5 := by
    simpa only [index44] using hz44
  have ha44' : a (at80 j 44)=13 := by
    simpa only [index44] using ha44
  have hs44' : s (at80 j 44)=(⟨0,1,3⟩ : Port) := by
    simpa only [index44] using hs44
  have ht42' : t (at80 j 42)=
      (⟨1,(t (at80 j 42)).hi,5+(t (at80 j 42)).hi⟩ : Port) := by
    simpa only [index42] using ht42
  have ht43' : t (at80 j 43)=(⟨0,1,0⟩ : Port) := by
    simpa only [index43] using ht43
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
  have lowmodes:=b_one_zero50_low48_five_links B p q r s t x y z a
    hfirst hsecond hthird hfourth hfifth j hB hzero hqlow
  have choices : z (at80 j 47)=4 ∨ z (at80 j 47)=8 := by
    rcases lowmodes with low | high
    · exact Or.inl low.2.1
    · exact Or.inr high.2.1
  have g4_44 : Step 0 (⟨0,0,5⟩ : Port) 5 (z (at80 j 45))
      (⟨0,1,3⟩ : Port) := by
    simpa only [phase44,hr44',hz44',hs44'] using
      (lowThirtyLinkAt _ _ _ hfourth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have g4_45 : Step 1 (⟨0,1,0⟩ : Port) (z (at80 j 45))
      (z (at80 j 46)) (s (at80 j 45)) := by
    simpa only [phase45,hr45] using
      (lowThirtyLinkAt _ _ _ hfourth j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have g4_46 : Step 2 (r (at80 j 46)) (z (at80 j 46))
      (z (at80 j 47)) (s (at80 j 46)) := by
    simpa only [phase46] using
      (lowThirtyLinkAt _ _ _ hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  obtain ⟨ez45,es45,ez46,ez47,er46,es46⟩:=local_fourth_tail
    (lr46 := lr46) (dr46 := dr46) (choices := choices)
    (g44 := g4_44) (g45 := g4_45) (g46 := g4_46)
    (bs45 := (hfifth (at80 j 45)).1.2.1)
    (bs46 := (hfifth (at80 j 46)).1.2.1)
  have contact :
      r (at80 j 48)=(⟨0,0,9⟩ : Port) ∧ z (at80 j 48)=9 ∧
      s (at80 j 47)=(⟨0,0,0⟩ : Port) ∧ (s (at80 j 48)).hi=0 := by
    rcases lowmodes with low | high
    · rcases low with ⟨er48,_,ez48,es47,hs48⟩
      exact ⟨er48,ez48,es47,hs48⟩
    · have hz47:=high.2.1
      omega
  rcases contact with ⟨er48,ez48,es47,hs48⟩
  have g5_44 : Step 0 (⟨0,1,3⟩ : Port) 13 (a (at80 j 45))
      (t (at80 j 44)) := by
    simpa only [phase44,hs44',ha44'] using
      (lowThirtyLinkAt _ _ _ hfifth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have g5_45 : Step 1 (⟨0,1,0⟩ : Port) (a (at80 j 45))
      (a (at80 j 46)) (t (at80 j 45)) := by
    simpa only [phase45,es45] using
      (lowThirtyLinkAt _ _ _ hfifth j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have g5_46 : Step 2 (⟨1,1,0⟩ : Port) (a (at80 j 46))
      (a (at80 j 47)) (t (at80 j 46)) := by
    simpa only [phase46,es46] using
      (lowThirtyLinkAt _ _ _ hfifth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  obtain ⟨lt44,dt44,ea45,ea46,ea47,et45,et46⟩:=local_fifth_tail
    (g44 := g5_44) (g45 := g5_45) (g46 := g5_46)
    (bt44 := (hsixth (at80 j 44)).1.2.1)
    (dt44 := (hsixth (at80 j 44)).1.2.2.1)
    (bt45 := (hsixth (at80 j 45)).1.2.1)
    (bt46 := (hsixth (at80 j 46)).1.2.1)
  have g6_42 : Step 2 (t (at80 j 42)) (b (at80 j 42))
      (b (at80 j 43)) (u (at80 j 42)) := by
    simpa only [phase42] using
      (lowThirtyLinkAt _ _ _ hsixth j (42 : Fin 80) (43 : Fin 80) (by rfl))
  have g6_43 : Step 3 (⟨0,1,0⟩ : Port) (b (at80 j 43))
      (b (at80 j 44)) (u (at80 j 43)) := by
    simpa only [phase43,ht43'] using
      (lowThirtyLinkAt _ _ _ hsixth j (43 : Fin 80) (44 : Fin 80) (by rfl))
  have g6_44 : Step 0 (t (at80 j 44)) (b (at80 j 44))
      (b (at80 j 45)) (u (at80 j 44)) := by
    simpa only [phase44] using
      (lowThirtyLinkAt _ _ _ hsixth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  obtain ⟨et44,eb43,eb44,eu43⟩:=local_sixth_tail
    (lt42 := congrArg Port.lo ht42') (dt42 := congrArg Port.delay ht42')
    (lt44 := lt44) (dt44 := dt44)
    (g42 := g6_42) (g43 := g6_43) (g44 := g6_44)
    (bu43 := (hseventh (at80 j 43)).1.2.1)
    (bu44 := (hseventh (at80 j 44)).1.2.1)
  exact ⟨er46,hs44',ez45,es45,ez46,ez47,ez48,er48,es46,es47,hs48,
    ha44',ea45,ea46,ea47,et44,et45,et46,eb43,eb44,eu43⟩

end Rec0Rotation.CompactDonorNineHigh39Tail
