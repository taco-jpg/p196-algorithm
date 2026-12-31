import CompactDonorLow30One38NineSixthMiddle
import CompactDonorZero50Low48Fifth
import CompactDonorZeroFiftyNextLink

/-! The actual J1/L0 right interface 和 its b41=8 obstruction. -/
namespace Rec0Rotation.CompactDonorNineJointLowEightObstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactDonorZero50Low48Fifth
open Rec0Rotation.CompactDonorZeroFiftyNextLink
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_joint_low_right
    (r46 s44 s45 s46 t44 : Port) (n z45 z46 z47 a45 : Nat)
    (bn : n≤1) (lr46 : r46.lo=1) (dr46 : r46.delay=3+r46.hi)
    (choices47 : z47=4 ∨ z47=8)
    (f44 : Step 0 (⟨0,0,5⟩ : Port) 5 z45 s44)
    (g44 : Step 0 s44 (6+n) a45 t44)
    (f45 : Step 1 (⟨0,1,0⟩ : Port) z45 z46 s45)
    (f46 : Step 2 r46 z46 z47 s46)
    (bt44 : t44.hi≤1) (bs45 : s45.hi≤1) (bs46 : s46.hi≤1) :
    n=1 ∧ s44=(⟨0,0,7⟩ : Port) ∧ z45=12 ∧
    s45=(⟨1,0,0⟩ : Port) ∧ z46=4 ∧
    r46=(⟨1,0,3⟩ : Port) ∧
    s46=(⟨0,s46.hi,4+s46.hi⟩ : Port) ∧ z47=8 := by
  have low44:=f44.2.2.2.1
  change (5 : Nat)/10=s44.lo at low44
  have ls44 : s44.lo=0 := by omega
  have high44:=g44.2.2.2.2.1
  have hs44 : s44.hi=0 := by omega
  have emit44:=g44.2.2.2.2.2.1
  change (6+n+s44.lo)%10=s44.delay at emit44
  rw [ls44,Nat.add_zero,
    Nat.mod_eq_of_lt (show 6+n<10 by omega)] at emit44
  have bind44:=f44.2.2.2.2.2.2
  change (5+s44.hi)%10+s44.delay=z45 at bind44
  rw [hs44] at bind44
  have ez45 : z45=11+n := by omega
  have high45:=f45.2.2.2.2.1
  change (z45+s45.hi)/10=1 at high45
  have lowQuotient45 : z45/10=1 := by omega
  have emit45:=f45.2.2.2.2.2.1
  change z45%10+(z45+s45.hi)%10=z46 at emit45
  have ez46 : z46=2+2*n+s45.hi := by omega
  have high46:=f46.2.2.2.2.1
  have hr46 : r46.hi=0 := by omega
  have emit46:=f46.2.2.2.2.2.1
  change (z46+r46.lo)%10+r46.delay=z47 at emit46
  rw [lr46,dr46,hr46,Nat.add_zero,
    Nat.mod_eq_of_lt (show z46+1<10 by omega)] at emit46
  have en : n=1 := by
    rcases choices47 with four | eight <;> omega
  have hs45 : s45.hi=0 := by
    rcases choices47 with four | eight <;> omega
  have ez46' : z46=4 := by omega
  have ez47 : z47=8 := by omega
  have ls45:=f45.2.2.2.1
  change (z45+0)/10=s45.lo at ls45
  have ds45:=f45.2.2.2.2.2.2
  change s45.delay=0 at ds45
  have ls46:=f46.2.2.2.1
  have ds46:=f46.2.2.2.2.2.2
  change s46.delay=(z46+s46.hi)%10 at ds46
  rw [ez46',Nat.mod_eq_of_lt (show 4+s46.hi<10 by omega)] at ds46
  exact ⟨en,
    lowThirtyPortEq s44 0 0 7 ls44 hs44 (by omega),
    by omega,
    lowThirtyPortEq s45 1 0 0 (by omega) hs45 ds45,
    ez46',
    lowThirtyPortEq r46 1 0 3 lr46 hr46 (by omega),
    lowThirtyPortEq s46 0 s46.hi (4+s46.hi) (by omega) rfl ds46,
    ez47⟩

private theorem local_eight_prefix
    (t42 t44 t45 s46 t46 u41 u42 u43 u44 : Port)
    (b42 b43 b44 b45 a45 a46 a47 : Nat)
    (lt42 : t42.lo=1) (dt42 : t42.delay=2+t42.hi)
    (ls46 : s46.lo=0) (ds46 : s46.delay=4+s46.hi)
    (f41 : Step 1 (⟨1,0,0⟩ : Port) 8 b42 u41)
    (f42 : Step 2 t42 b42 b43 u42)
    (f43 : Step 3 (⟨0,1,0⟩ : Port) b43 b44 u43)
    (g44 : Step 0 (⟨0,0,7⟩ : Port) 7 a45 t44)
    (f44 : Step 0 t44 b44 b45 u44)
    (g45 : Step 1 (⟨1,0,0⟩ : Port) a45 a46 t45)
    (g46 : Step 2 s46 a46 a47 t46)
    (bu41 : u41.hi≤1) (bu42 : u42.hi≤1)
    (bu43 : u43.hi≤1) (bu44 : u44.hi≤1)
    (bt46 : t46.hi≤1) :
    a45=9 ∧ a46=9 ∧ a47=13+s46.hi ∧
    t44=(⟨0,0,2⟩ : Port) ∧ t45=(⟨1,0,0⟩ : Port) ∧
    t46.lo=0 ∧ t46.hi=s46.hi ∧
    (s46.hi=1 → t46.delay=0) := by
  have emit41:=f41.2.2.2.2.2.1
  change 9+(8+u41.hi)%10=b42 at emit41
  rw [Nat.mod_eq_of_lt (show 8+u41.hi<10 by omega)] at emit41
  have eb42 : b42=17+u41.hi := by omega
  have high42:=f42.2.2.2.2.1
  have ht42 : t42.hi=1 := by omega
  have emit42:=f42.2.2.2.2.2.1
  change (b42+t42.lo)%10+t42.delay=b43 at emit42
  rw [lt42,dt42,ht42] at emit42
  have lowQuotient42 : (b42+1)/10=1 := by omega
  have eb43 : b43=11+u41.hi := by omega
  have high43:=f43.2.2.2.2.1
  change (b43+u43.hi)/10=1 at high43
  have lowQuotient43 : b43/10=1 := by omega
  have emit43:=f43.2.2.2.2.2.1
  change b43%10+(b43+u43.hi)%10=b44 at emit43
  have eb44 : b44=2+2*u41.hi+u43.hi := by omega
  have lower44 : 2≤b44 := by omega
  have upper44 : b44≤5 := by omega
  have low44:=g44.2.2.2.1
  change (7 : Nat)/10=t44.lo at low44
  have lt44 : t44.lo=0 := by omega
  have high44:=f44.2.2.2.2.1
  have ht44 : t44.hi=0 := by omega
  have emit44:=f44.2.2.2.2.2.1
  change (b44+t44.lo)%10=t44.delay at emit44
  rw [lt44,Nat.add_zero,
    Nat.mod_eq_of_lt (show b44<10 by omega)] at emit44
  have bind44:=g44.2.2.2.2.2.2
  change (7+t44.hi)%10+t44.delay=a45 at bind44
  rw [ht44] at bind44
  have high45:=g45.2.2.2.2.1
  change (a45+t45.hi)/10=0 at high45
  have ea45 : a45=9 := by omega
  have eb44' : b44=2 := by omega
  have ht45 : t45.hi=0 := by omega
  have low45:=g45.2.2.2.1
  change (a45+1)/10=t45.lo at low45
  have lt45 : t45.lo=1 := by omega
  have dt45:=g45.2.2.2.2.2.2
  change t45.delay=0 at dt45
  have emit45:=g45.2.2.2.2.2.1
  change (a45+1)%10+(a45+t45.hi)%10=a46 at emit45
  rw [ea45,ht45] at emit45
  have ea46 : a46=9 := by omega
  have high46:=g46.2.2.2.2.1
  rw [ea46] at high46
  have ht46 : t46.hi=s46.hi := by
    rcases (show t46.hi=0 ∨ t46.hi=1 by omega) with hbit | hbit <;>
      rw [hbit] at high46 <;> omega
  have low46:=g46.2.2.2.1
  rw [ea46,ls46] at low46
  have lt46 : t46.lo=0 := by omega
  have emit46:=g46.2.2.2.2.2.1
  change (a46+s46.lo)%10+s46.delay=a47 at emit46
  rw [ea46,ls46,ds46] at emit46
  have ea47 : a47=13+s46.hi := by omega
  have bind46:=g46.2.2.2.2.2.2
  change t46.delay=(a46+t46.hi)%10 at bind46
  rw [ea46] at bind46
  have highDelay46 : s46.hi=1 → t46.delay=0 := by
    intro hs46
    have ht46' : t46.hi=1 := by omega
    rw [ht46'] at bind46
    omega
  exact ⟨ea45,ea46,ea47,
    lowThirtyPortEq t44 0 0 2 lt44 ht44 (by omega),
    lowThirtyPortEq t45 1 0 0 lt45 ht45 dt45,
    lt46,ht46,highDelay46⟩

private theorem local_eight_tail
    (s46 t46 t47 s48 t48 u46 u47 u48 : Port)
    (a47 a48 a49 b46 b47 b48 b49 z49 : Nat)
    (bs46 : s46.hi≤1) (ea47 : a47=13+s46.hi)
    (lt46 : t46.lo=0) (ht46 : t46.hi=s46.hi)
    (dt46 : s46.hi=1 → t46.delay=0)
    (lower49 : 9≤z49) (upper49 : z49≤14)
    (g47 : Step 3 (⟨0,1,0⟩ : Port) a47 a48 t47)
    (f48 : Step 0 (⟨0,1,8⟩ : Port) 18 z49 s48)
    (g48 : Step 0 s48 a48 a49 t48)
    (k46 : Step 2 t46 b46 b47 u46)
    (k47 : Step 3 t47 b47 b48 u47)
    (k48 : Step 0 t48 b48 b49 u48)
    (bt47 : t47.hi≤1) (bt48 : t48.hi≤1)
    (bu47 : u47.hi≤1) (bu48 : u48.hi≤1) :
    False := by
  have lowQuotient47 : a47/10=1 := by omega
  have high47:=g47.2.2.2.2.1
  change (a47+t47.hi)/10=1 at high47
  have emit47:=g47.2.2.2.2.2.1
  change a47%10+(a47+t47.hi)%10=a48 at emit47
  have ea48 : a48=6+2*s46.hi+t47.hi := by omega
  have lower48 : 6≤a48 := by omega
  have upper48 : a48≤9 := by omega
  have low48:=f48.2.2.2.1
  change (18 : Nat)/10=s48.lo at low48
  have ls48 : s48.lo=1 := by omega
  have bs48:=g48.1.2.1
  have high48:=f48.2.2.2.2.1
  change (18+s48.hi)/10=1 at high48
  have bind48:=f48.2.2.2.2.2.2
  change (18+s48.hi)%10+s48.delay=z49 at bind48
  have balance49 : z49=8+s48.hi+s48.delay := by omega
  have emit48:=g48.2.2.2.2.2.1
  change (a48+s48.lo)%10=s48.delay at emit48
  rw [ls48] at emit48
  have ea48' : a48=9 := by
    by_cases h : a48=9
    · exact h
    · have small : a48+1<10 := by omega
      rw [Nat.mod_eq_of_lt small] at emit48
      omega
  have hs46 : s46.hi=1 := by omega
  have ht47 : t47.hi=1 := by omega
  rw [ea48'] at emit48
  have ds48 : s48.delay=0 := by omega
  have hs48 : s48.hi=1 := by omega
  have high48':=g48.2.2.2.2.1
  rw [ea48',hs48] at high48'
  have ht48 : t48.hi=1 := by omega
  have low47:=g47.2.2.2.1
  change (a47+0)/10=t47.lo at low47
  have lt47 : t47.lo=1 := by omega
  have delay46:=dt46 hs46
  have emit46:=k46.2.2.2.2.2.1
  change (b46+t46.lo)%10+t46.delay=b47 at emit46
  rw [lt46,delay46,Nat.add_zero] at emit46
  have upper47 : b47≤9 := by omega
  have high47':=k47.2.2.2.2.1
  rw [ht47] at high47'
  have eb47 : b47=9 := by omega
  have hu47 : u47.hi=1 := by omega
  have emit47':=k47.2.2.2.2.2.1
  change (b47+t47.lo)%10+(b47+u47.hi)%10=b48 at emit47'
  rw [eb47,lt47,hu47] at emit47'
  have eb48 : b48=0 := by omega
  have high48'':=k48.2.2.2.2.1
  rw [eb48,ht48] at high48''
  omega

theorem b_one_one38_nine_joint_low_right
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
    (hJ1 : (u (at80 j ⟨39,by omega⟩)).hi=1)
    (hL0 : (t (at80 j ⟨41,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    t (at80 j 41)=(⟨1,0,0⟩ : Port) ∧
    t (at80 j 42)=(⟨1,(t (at80 j 42)).hi,2+(t (at80 j 42)).hi⟩ : Port) ∧
    t (at80 j 43)=(⟨0,1,0⟩ : Port) ∧
    a (at80 j 44)=7 ∧ s (at80 j 44)=(⟨0,0,7⟩ : Port) ∧
    z (at80 j 45)=12 ∧ s (at80 j 45)=(⟨1,0,0⟩ : Port) ∧
    z (at80 j 46)=4 ∧ r (at80 j 46)=(⟨1,0,3⟩ : Port) ∧
    s (at80 j 46)=(⟨0,(s (at80 j 46)).hi,4+(s (at80 j 46)).hi⟩ : Port) ∧
    z (at80 j 47)=8 ∧ r (at80 j 48)=(⟨0,1,8⟩ : Port) ∧
    z (at80 j 48)=18 ∧ s (at80 j 47)=(⟨0,1,0⟩ : Port) ∧
    9≤z (at80 j 49) ∧ z (at80 j 49)≤14 ∧ z (at80 j 49)≠10 := by
  obtain ⟨_,_,_,modes⟩ :=
    b_one_one38_nine_sixth_middle B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  rcases modes with eight | nine
  · rcases eight with ⟨_,_,_,_,_,_,ea44,et41,et42,et43⟩
    have et41' : t (at80 j ⟨41,by omega⟩)=(⟨1,0,0⟩ : Port) := by
      simpa only [hL0] using et41
    have et42' : t (at80 j ⟨42,by omega⟩)=
        (⟨1,(t (at80 j ⟨42,by omega⟩)).hi,2+(t (at80 j ⟨42,by omega⟩)).hi⟩ : Port) := by
      simpa only [hJ1,hL0,Nat.mul_one,Nat.add_zero] using et42
    have ea44' : a (at80 j ⟨44,by omega⟩)=
        6+(t (at80 j ⟨43,by omega⟩)).hi := by
      simpa only [hJ1,hL0,Nat.mul_one,Nat.mul_zero,Nat.add_zero] using ea44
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
    rw [index41] at et41'
    rw [index42] at et42'
    rw [index43] at et43
    rw [index43,index44] at ea44'
    obtain ⟨hp50,_,_,_,er44,_,_,ez44,_,hq48,_,_,_,er45,_,lr46,dr46,_⟩ :=
      b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine E cs htail
    rw [index44] at er44 ez44
    have tail48:=b_one_zero50_low48_five_links B p q r s t x y z a
      hfirst hsecond hthird hfourth hfifth j hB hp50 hq48
    have choices47 : z (at80 j 47)=4 ∨ z (at80 j 47)=8 := by
      rcases tail48 with low | high
      · exact Or.inl low.2.1
      · exact Or.inr high.2.1
    have phase44 : (44 : Fin 80).val%4=0 := by
      change (44 : Nat)%4=0
      decide +kernel
    have phase45 : (45 : Fin 80).val%4=1 := by
      change (45 : Nat)%4=1
      decide +kernel
    have phase46 : (46 : Fin 80).val%4=2 := by
      change (46 : Nat)%4=2
      decide +kernel
    have f44 : Step 0 (⟨0,0,5⟩ : Port) 5 (z (at80 j 45)) (s (at80 j 44)) := by
      simpa only [phase44,er44,ez44] using
        (lowThirtyLinkAt _ _ _ hfourth j (44 : Fin 80) (45 : Fin 80) (by rfl))
    have g44 : Step 0 (s (at80 j 44)) (6+(t (at80 j 43)).hi)
        (a (at80 j 45)) (t (at80 j 44)) := by
      simpa only [phase44,ea44'] using
        (lowThirtyLinkAt _ _ _ hfifth j (44 : Fin 80) (45 : Fin 80) (by rfl))
    have f45 : Step 1 (⟨0,1,0⟩ : Port) (z (at80 j 45))
        (z (at80 j 46)) (s (at80 j 45)) := by
      simpa only [phase45,er45] using
        (lowThirtyLinkAt _ _ _ hfourth j (45 : Fin 80) (46 : Fin 80) (by rfl))
    have f46 : Step 2 (r (at80 j 46)) (z (at80 j 46))
        (z (at80 j 47)) (s (at80 j 46)) := by
      simpa only [phase46] using
        (lowThirtyLinkAt _ _ _ hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl))
    obtain ⟨hn,es44,ez45,es45,ez46,er46,es46,ez47⟩ :=
      local_joint_low_right
        (bn := (hsixth (at80 j 43)).1.2.1)
        (lr46 := lr46) (dr46 := dr46) (choices47 := choices47)
        (f44 := f44) (g44 := g44) (f45 := f45) (f46 := f46)
        (bt44 := (hsixth (at80 j 44)).1.2.1)
        (bs45 := (hfifth (at80 j 45)).1.2.1)
        (bs46 := (hfifth (at80 j 46)).1.2.1)
    have et43' : t (at80 j 43)=(⟨0,1,0⟩ : Port) := by
      simpa only [hn] using et43
    have ea44'' : a (at80 j 44)=7 := by omega
    have high48 :
        r (at80 j 48)=(⟨0,1,8⟩ : Port) ∧
        z (at80 j 48)=18 ∧ s (at80 j 47)=(⟨0,1,0⟩ : Port) := by
      rcases tail48 with low | high
      · have other:=low.2.1
        omega
      · exact ⟨high.1,high.2.2.1,high.2.2.2⟩
    have nextReadout:=b_one_five_links_zero_fifty B p q r s t x y z a
      hfirst hsecond hthird hfourth hfifth j hB hp50
    exact ⟨et41',et42',et43',ea44'',es44,ez45,es45,ez46,er46,es46,
      ez47,high48.1,high48.2.1,high48.2.2,
      nextReadout.coefficient49Lower,nextReadout.coefficient49Upper,nextReadout.coefficient49NotTen⟩
  · have impossible:=nine.1
    omega

theorem b_one_one38_nine_joint_low_eight_no_terminal_cap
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
    (hJ1 : (u (at80 j ⟨39,by omega⟩)).hi=1)
    (hL0 : (t (at80 j ⟨41,by omega⟩)).hi=0)
    (hb41 : b (at80 j 41)=8)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    False := by
  obtain ⟨et41,et42,et43,ea44,es44,_,es45,_,_,es46,_,er48,ez48,es47,
      lower49,upper49,_⟩ :=
    b_one_one38_nine_joint_low_right B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hJ1 hL0 E cs htail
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
  have f41 : Step 1 (⟨1,0,0⟩ : Port) 8 (b (at80 j 42)) (u (at80 j 41)) := by
    simpa only [phase41,et41,hb41] using
      (lowThirtyLinkAt _ _ _ hsixth j (41 : Fin 80) (42 : Fin 80) (by rfl))
  have f42 : Step 2 (t (at80 j 42)) (b (at80 j 42))
      (b (at80 j 43)) (u (at80 j 42)) := by
    simpa only [phase42] using
      (lowThirtyLinkAt _ _ _ hsixth j (42 : Fin 80) (43 : Fin 80) (by rfl))
  have f43 : Step 3 (⟨0,1,0⟩ : Port) (b (at80 j 43))
      (b (at80 j 44)) (u (at80 j 43)) := by
    simpa only [phase43,et43] using
      (lowThirtyLinkAt _ _ _ hsixth j (43 : Fin 80) (44 : Fin 80) (by rfl))
  have g44 : Step 0 (⟨0,0,7⟩ : Port) 7 (a (at80 j 45)) (t (at80 j 44)) := by
    simpa only [phase44,es44,ea44] using
      (lowThirtyLinkAt _ _ _ hfifth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have f44 : Step 0 (t (at80 j 44)) (b (at80 j 44))
      (b (at80 j 45)) (u (at80 j 44)) := by
    simpa only [phase44] using
      (lowThirtyLinkAt _ _ _ hsixth j (44 : Fin 80) (45 : Fin 80) (by rfl))
  have g45 : Step 1 (⟨1,0,0⟩ : Port) (a (at80 j 45))
      (a (at80 j 46)) (t (at80 j 45)) := by
    simpa only [phase45,es45] using
      (lowThirtyLinkAt _ _ _ hfifth j (45 : Fin 80) (46 : Fin 80) (by rfl))
  have g46 : Step 2 (s (at80 j 46)) (a (at80 j 46))
      (a (at80 j 47)) (t (at80 j 46)) := by
    simpa only [phase46] using
      (lowThirtyLinkAt _ _ _ hfifth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  obtain ⟨_,_,ea47,_,_,lt46,ht46,dt46⟩ :=
    local_eight_prefix
      (lt42 := congrArg Port.lo et42) (dt42 := congrArg Port.delay et42)
      (ls46 := congrArg Port.lo es46) (ds46 := congrArg Port.delay es46)
      (f41 := f41) (f42 := f42) (f43 := f43)
      (g44 := g44) (f44 := f44) (g45 := g45) (g46 := g46)
      (bu41 := (hseventh (at80 j 41)).1.2.1)
      (bu42 := (hseventh (at80 j 42)).1.2.1)
      (bu43 := (hseventh (at80 j 43)).1.2.1)
      (bu44 := (hseventh (at80 j 44)).1.2.1)
      (bt46 := (hsixth (at80 j 46)).1.2.1)
  have g47 : Step 3 (⟨0,1,0⟩ : Port) (a (at80 j 47))
      (a (at80 j 48)) (t (at80 j 47)) := by
    simpa only [phase47,es47] using
      (lowThirtyLinkAt _ _ _ hfifth j (47 : Fin 80) (48 : Fin 80) (by rfl))
  have f48 : Step 0 (⟨0,1,8⟩ : Port) 18 (z (at80 j 49)) (s (at80 j 48)) := by
    simpa only [phase48,er48,ez48] using
      (lowThirtyLinkAt _ _ _ hfourth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  have g48 : Step 0 (s (at80 j 48)) (a (at80 j 48))
      (a (at80 j 49)) (t (at80 j 48)) := by
    simpa only [phase48] using
      (lowThirtyLinkAt _ _ _ hfifth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  have k46 : Step 2 (t (at80 j 46)) (b (at80 j 46))
      (b (at80 j 47)) (u (at80 j 46)) := by
    simpa only [phase46] using
      (lowThirtyLinkAt _ _ _ hsixth j (46 : Fin 80) (47 : Fin 80) (by rfl))
  have k47 : Step 3 (t (at80 j 47)) (b (at80 j 47))
      (b (at80 j 48)) (u (at80 j 47)) := by
    simpa only [phase47] using
      (lowThirtyLinkAt _ _ _ hsixth j (47 : Fin 80) (48 : Fin 80) (by rfl))
  have k48 : Step 0 (t (at80 j 48)) (b (at80 j 48))
      (b (at80 j 49)) (u (at80 j 48)) := by
    simpa only [phase48] using
      (lowThirtyLinkAt _ _ _ hsixth j (48 : Fin 80) (49 : Fin 80) (by rfl))
  exact local_eight_tail
    (bs46 := (hfifth (at80 j 46)).1.2.1) (ea47 := ea47)
    (lt46 := lt46) (ht46 := ht46) (dt46 := dt46)
    (lower49 := lower49) (upper49 := upper49)
    (g47 := g47) (f48 := f48) (g48 := g48)
    (k46 := k46) (k47 := k47) (k48 := k48)
    (bt47 := (hsixth (at80 j 47)).1.2.1)
    (bt48 := (hsixth (at80 j 48)).1.2.1)
    (bu47 := (hseventh (at80 j 47)).1.2.1)
    (bu48 := (hseventh (at80 j 48)).1.2.1)

#check @b_one_one38_nine_joint_low_right
#check @b_one_one38_nine_joint_low_eight_no_terminal_cap
#print axioms b_one_one38_nine_joint_low_right
#print axioms b_one_one38_nine_joint_low_eight_no_terminal_cap
end Rec0Rotation.CompactDonorNineJointLowEightObstruction
