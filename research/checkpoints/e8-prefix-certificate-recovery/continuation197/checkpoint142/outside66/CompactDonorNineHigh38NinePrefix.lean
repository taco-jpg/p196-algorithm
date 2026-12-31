import CompactDonorNineHigh38Left

/-! Exact coefficient9 continuation in the actual high-T38 nine contact. -/
namespace Rec0Rotation.CompactDonorNineHigh38NinePrefix
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactDonorNineHigh38Left
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_nine_shift
    (u40 v40 : Port) (b41 c40 c41 : Nat)
    (f40 : Step 0 (⟨1,1,7⟩ : Port) 16 b41 u40)
    (g40 : Step 0 u40 c40 c41 v40)
    (upper40 : c40≤5) (bv40 : v40.hi≤1) :
    u40=(⟨1,0,c40+1⟩ : Port) ∧ b41=c40+7 := by
  have low40:=f40.2.2.2.1
  change (17 : Nat)/10=u40.lo at low40
  have lu40 : u40.lo=1 := by omega
  have high40:=g40.2.2.2.2.1
  have hu40 : u40.hi=0 := by omega
  have emit40:=g40.2.2.2.2.2.1
  change (c40+u40.lo)%10=u40.delay at emit40
  rw [lu40,Nat.mod_eq_of_lt (show c40+1<10 by omega)] at emit40
  have bind40:=f40.2.2.2.2.2.2
  change (16+u40.hi)%10+u40.delay=b41 at bind40
  rw [hu40] at bind40
  change 6+u40.delay=b41 at bind40
  exact ⟨lowThirtyPortEq _ 1 0 (c40+1) lu40 hu40 emit40.symm,by omega⟩

private theorem local_nine_odd_chain
    (t42 t43 u41 u42 u43 : Port) (b41 b42 b43 b44 : Nat)
    (lt42 : t42.lo=1) (dt42 : t42.delay=1+t42.hi)
    (lt43 : t43.lo=0) (upper41 : b41≤12)
    (f41 : Step 1 (⟨1,1,0⟩ : Port) b41 b42 u41)
    (f42 : Step 2 t42 b42 b43 u42)
    (f43 : Step 3 t43 b43 b44 u43)
    (bu41 : u41.hi≤1) (bu42 : u42.hi≤1) (bu43 : u43.hi≤1) :
    t42=(⟨1,0,1⟩ : Port) ∧ t43=(⟨0,0,0⟩ : Port) ∧
    b42≤6 ∧ b43=b42+2 := by
  have high41:=f41.2.2.2.2.1
  change (b41+u41.hi)/10=1 at high41
  have emit41:=f41.2.2.2.2.2.1
  change (b41+1)%10+(b41+u41.hi)%10=b42 at emit41
  have lower41 : 9≤b41 := by omega
  have upper42 : b42≤6 := by
    by_cases hnine : b41=9
    · have hu41 : u41.hi=1 := by omega
      rw [hnine,hu41] at emit41
      omega
    · have lowerTen : 10≤b41 := by omega
      have lowQuotient : (b41+1)/10=1 := by omega
      have sum42 : b42+20=2*b41+1+u41.hi := by omega
      omega
  have high42:=f42.2.2.2.2.1
  have ht42 : t42.hi=0 := by omega
  have emit42:=f42.2.2.2.2.2.1
  change (b42+t42.lo)%10+t42.delay=b43 at emit42
  rw [lt42,dt42,ht42,Nat.mod_eq_of_lt (show b42+1<10 by omega)] at emit42
  have eb43 : b43=b42+2 := by omega
  have high43:=f43.2.2.2.2.1
  have ht43 : t43.hi=0 := by omega
  have dt43 : t43.delay=0 := f43.1.2.2.2 (by rfl)
  exact ⟨lowThirtyPortEq _ 1 0 1 lt42 ht42 (by omega),
    lowThirtyPortEq _ 0 0 0 lt43 ht43 dt43,upper42,eb43⟩

private theorem local_moving_four
    (s44 t44 : Port) (a45 : Nat) (ls44 : s44.lo=0)
    (f44 : Step 0 s44 4 a45 t44) (bt44 : t44.hi≤1) :
    s44=(⟨0,0,4⟩ : Port) := by
  have high44:=f44.2.2.2.2.1
  have hs44 : s44.hi=0 := by omega
  have emit44:=f44.2.2.2.2.2.1
  change (4+s44.lo)%10=s44.delay at emit44
  rw [ls44] at emit44
  change (4 : Nat)=s44.delay at emit44
  exact lowThirtyPortEq _ 0 0 4 ls44 hs44 emit44.symm

theorem b_one_one38_nine_high38_nine_prefix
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
    (hK1 : (t (at80 j ⟨38,by omega⟩)).hi=1)
    (h9 : c (at80 j ⟨37,by omega⟩)=9)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    t (at80 j ⟨40,by omega⟩)=(⟨1,1,7⟩ : Port) ∧
    t (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    t (at80 j ⟨42,by omega⟩)=(⟨1,0,1⟩ : Port) ∧
    t (at80 j ⟨43,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    s (at80 j ⟨44,by omega⟩)=(⟨0,0,4⟩ : Port) ∧
    b (at80 j ⟨40,by omega⟩)=16 ∧
    b (at80 j ⟨41,by omega⟩)=c (at80 j ⟨40,by omega⟩)+7 ∧
    b (at80 j ⟨42,by omega⟩)≤6 ∧
    b (at80 j ⟨43,by omega⟩)=b (at80 j ⟨42,by omega⟩)+2 ∧
    a (at80 j ⟨44,by omega⟩)=4 := by
  obtain ⟨_,_,_,_,_,_,_,_,hprefix⟩ :=
    b_one_one38_nine_low39_high38 B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK1 E cs htail
  obtain ⟨_,_,eu39,_,_,ec40,_⟩:=hprefix h9
  have hu39 : (u (at80 j ⟨39,by omega⟩)).hi=0 := congrArg Port.hi eu39
  have hv (i : Time) : Valid i.val (v i) :=
    (joined_rows_physical E cs v htail i).1
  have bv38:=(hv (at80 j ⟨38,by omega⟩)).2.1
  have bv39:=(hv (at80 j ⟨39,by omega⟩)).2.1
  have upper40 : c (at80 j ⟨40,by omega⟩)≤5 := by omega
  obtain ⟨_,eb40,_,modes⟩ :=
    Rec0Rotation.CompactDonorLow30One38NineSixthMiddle.b_one_one38_nine_sixth_middle
      B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  rcases modes with eight | nine
  · rcases eight with ⟨_,et40,lower,ea41,_,_,ea44,et41,et42,et43⟩
    have bt41:=(hsixth (at80 j ⟨41,by omega⟩)).1.2.1
    have ht41 : (t (at80 j ⟨41,by omega⟩)).hi=1 := by omega
    have et40' : t (at80 j ⟨40,by omega⟩)=(⟨1,1,7⟩ : Port) := by
      simpa only [hu39,Nat.add_zero] using et40
    have et41' : t (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port) := by
      simpa only [ht41] using et41
    have ea41' : a (at80 j ⟨41,by omega⟩)=15 := by
      simpa only [hu39,Nat.add_zero] using ea41
    have ea44' : a (at80 j ⟨44,by omega⟩)=4+(t (at80 j ⟨43,by omega⟩)).hi := by
      simpa only [hu39,ht41,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using ea44
    have et42' : t (at80 j ⟨42,by omega⟩)=
        (⟨1,(t (at80 j ⟨42,by omega⟩)).hi,1+(t (at80 j ⟨42,by omega⟩)).hi⟩ : Port) := by
      simpa only [hu39,ht41,Nat.mul_zero,Nat.zero_add] using et42
    have eb40' : b (at80 j ⟨40,by omega⟩)=16 := by omega
    have phase40 : (⟨40,by omega⟩ : Fin 80).val%4=0 := by
      change (40 : Nat)%4=0
      decide +kernel
    have phase41 : (⟨41,by omega⟩ : Fin 80).val%4=1 := by
      change (41 : Nat)%4=1
      decide +kernel
    have phase42 : (⟨42,by omega⟩ : Fin 80).val%4=2 := by
      change (42 : Nat)%4=2
      decide +kernel
    have phase43 : (⟨43,by omega⟩ : Fin 80).val%4=3 := by
      change (43 : Nat)%4=3
      decide +kernel
    have phase44 : (⟨44,by omega⟩ : Fin 80).val%4=0 := by
      change (44 : Nat)%4=0
      decide +kernel
    have f40:=lowThirtyLinkAt _ _ _ hsixth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
    simp only [phase40] at f40
    rw [et40',eb40'] at f40
    have g40:=lowThirtyLinkAt _ _ _ hseventh j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
    simp only [phase40] at g40
    obtain ⟨_,eb41⟩:=local_nine_shift
      (f40 := f40) (g40 := g40) (upper40 := upper40)
      (bv40 := (hv (at80 j ⟨40,by omega⟩)).2.1)
    have f41:=lowThirtyLinkAt _ _ _ hsixth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
    simp only [phase41] at f41
    rw [et41'] at f41
    have f42:=lowThirtyLinkAt _ _ _ hsixth j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl)
    simp only [phase42] at f42
    have f43:=lowThirtyLinkAt _ _ _ hsixth j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl)
    simp only [phase43] at f43
    obtain ⟨et42'',et43',ub42,eb43⟩:=local_nine_odd_chain
      (lt42 := congrArg Port.lo et42') (dt42 := congrArg Port.delay et42')
      (lt43 := congrArg Port.lo et43) (upper41 := by omega)
      (f41 := f41) (f42 := f42) (f43 := f43)
      (bu41 := (hseventh (at80 j ⟨41,by omega⟩)).1.2.1)
      (bu42 := (hseventh (at80 j ⟨42,by omega⟩)).1.2.1)
      (bu43 := (hseventh (at80 j ⟨43,by omega⟩)).1.2.1)
    have ht43 : (t (at80 j ⟨43,by omega⟩)).hi=0 := congrArg Port.hi et43'
    have ea44'' : a (at80 j ⟨44,by omega⟩)=4 := by
      simpa only [ht43,Nat.add_zero] using ea44'
    obtain ⟨_,_,_,_,er44,_,_,ez44,_⟩ :=
      b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine E cs htail
    have f4_44:=lowThirtyLinkAt _ _ _ hfourth j ⟨44,by omega⟩ ⟨45,by omega⟩ (by rfl)
    simp only [phase44] at f4_44
    rw [er44,ez44] at f4_44
    have ls44 : (s (at80 j ⟨44,by omega⟩)).lo=0 := by
      have h:=f4_44.2.2.2.1
      change (5 : Nat)/10=(s (at80 j ⟨44,by omega⟩)).lo at h
      omega
    have f5_44:=lowThirtyLinkAt _ _ _ hfifth j ⟨44,by omega⟩ ⟨45,by omega⟩ (by rfl)
    simp only [phase44] at f5_44
    rw [ea44''] at f5_44
    have es44:=local_moving_four (ls44 := ls44) (f44 := f5_44)
      (bt44 := (hsixth (at80 j ⟨44,by omega⟩)).1.2.1)
    exact ⟨et40',et41',et42'',et43',es44,eb40',eb41,ub42,eb43,ea44''⟩
  · have hbad:=nine.1
    omega

#check @b_one_one38_nine_high38_nine_prefix
#print axioms b_one_one38_nine_high38_nine_prefix
end Rec0Rotation.CompactDonorNineHigh38NinePrefix
