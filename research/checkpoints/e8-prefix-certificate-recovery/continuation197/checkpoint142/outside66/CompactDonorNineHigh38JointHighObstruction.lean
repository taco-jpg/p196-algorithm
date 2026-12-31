import CompactDonorNineHigh38Left
import CompactDonorZero50Low48Fifth

/-! The actual high-T38 contact cannot keep both U39 and T41 high. -/
namespace Rec0Rotation.CompactDonorNineHigh38JointHighObstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactDonorNineHigh38Left
open Rec0Rotation.CompactDonorZero50Low48Fifth
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_high39_odd
    (v39 : Port) (c39 c40 : Nat)
    (f39 : Step 3 (⟨0,1,0⟩ : Port) c39 c40 v39)
    (upper39 : c39≤11) (bv39 : v39.hi≤1) :
    c40=9 ∨ c40≤3 := by
  have high39:=f39.2.2.2.2.1
  change (c39+v39.hi)/10=1 at high39
  have emit39:=f39.2.2.2.2.2.1
  change c39%10+(c39+v39.hi)%10=c40 at emit39
  have lower39 : 9≤c39 := by omega
  by_cases hnine : c39=9
  · have hv39 : v39.hi=1 := by omega
    rw [hnine,hv39] at emit39
    exact Or.inl (by omega)
  · have lowerTen : 10≤c39 := by omega
    have lowQuotient : c39/10=1 := by omega
    have balance : c40+20=2*c39+v39.hi := by omega
    exact Or.inr (by omega)

private theorem local_high40_shift
    (u40 u41 v40 : Port) (b41 b42 c40 c41 : Nat)
    (f40 : Step 0 (⟨1,1,8⟩ : Port) 17 b41 u40)
    (f41 : Step 1 (⟨1,1,0⟩ : Port) b41 b42 u41)
    (g40 : Step 0 u40 c40 c41 v40)
    (choices40 : c40=9 ∨ c40≤3)
    (bu41 : u41.hi≤1) (bv40 : v40.hi≤1) :
    c40≤3 ∧ u40.hi=0 ∧ b41=c40+8 ∧ b41≤11 := by
  have low40:=f40.2.2.2.1
  change (18 : Nat)/10=u40.lo at low40
  have lu40 : u40.lo=1 := by omega
  have bu40:=g40.1.2.1
  have high40:=f40.2.2.2.2.1
  change (17+u40.hi)/10=1 at high40
  have high41:=f41.2.2.2.2.1
  change (b41+u41.hi)/10=1 at high41
  have lower41 : 9≤b41 := by omega
  have emit40:=g40.2.2.2.2.2.1
  change (c40+u40.lo)%10=u40.delay at emit40
  have bind40:=f40.2.2.2.2.2.2
  change (17+u40.hi)%10+u40.delay=b41 at bind40
  have upper40 : c40≤3 := by
    rcases choices40 with nine | small
    · rw [nine,lu40] at emit40
      have du40 : u40.delay=0 := by omega
      have upper41 : b41≤8 := by omega
      omega
    · exact small
  have targetHigh40:=g40.2.2.2.2.1
  have hu40 : u40.hi=0 := by omega
  rw [lu40,Nat.mod_eq_of_lt (show c40+1<10 by omega)] at emit40
  rw [hu40] at bind40
  change 7+u40.delay=b41 at bind40
  exact ⟨upper40,hu40,by omega,by omega⟩

private theorem local_high41_middle
    (t42 t43 u41 u42 u43 : Port) (b41 b42 b43 b44 : Nat)
    (lt42 : t42.lo=1) (dt42 : t42.delay=3+t42.hi)
    (lt43 : t43.lo=0) (upper41 : b41≤11)
    (f41 : Step 1 (⟨1,1,0⟩ : Port) b41 b42 u41)
    (f42 : Step 2 t42 b42 b43 u42)
    (f43 : Step 3 t43 b43 b44 u43)
    (bu41 : u41.hi≤1) (bu42 : u42.hi≤1) (bu43 : u43.hi≤1) :
    t43.hi=0 := by
  have high41:=f41.2.2.2.2.1
  change (b41+u41.hi)/10=1 at high41
  have emit41:=f41.2.2.2.2.2.1
  change (b41+1)%10+(b41+u41.hi)%10=b42 at emit41
  have lower41 : 9≤b41 := by omega
  have upper42 : b42≤4 := by
    by_cases hnine : b41=9
    · have hu41 : u41.hi=1 := by omega
      rw [hnine,hu41] at emit41
      omega
    · have lowerTen : 10≤b41 := by omega
      have lowQuotient : (b41+1)/10=1 := by omega
      have balance : b42+20=2*b41+1+u41.hi := by omega
      omega
  have high42:=f42.2.2.2.2.1
  have ht42 : t42.hi=0 := by omega
  have emit42:=f42.2.2.2.2.2.1
  change (b42+t42.lo)%10+t42.delay=b43 at emit42
  rw [lt42,dt42,ht42,Nat.mod_eq_of_lt (show b42+1<10 by omega)] at emit42
  have upper43 : b43≤8 := by omega
  have high43:=f43.2.2.2.2.1
  omega

private theorem local_four44_eight
    (r46 s44 s45 s46 t44 : Port) (z45 z46 z47 a45 : Nat)
    (lr46 : r46.lo=1) (dr46 : r46.delay=3+r46.hi)
    (choices47 : z47=4 ∨ z47=8)
    (f44 : Step 0 (⟨0,0,5⟩ : Port) 5 z45 s44)
    (g44 : Step 0 s44 8 a45 t44)
    (f45 : Step 1 (⟨0,1,0⟩ : Port) z45 z46 s45)
    (f46 : Step 2 r46 z46 z47 s46)
    (bt44 : t44.hi≤1) (bs45 : s45.hi≤1) (bs46 : s46.hi≤1) :
    False := by
  have low44:=f44.2.2.2.1
  change (5 : Nat)/10=s44.lo at low44
  have ls44 : s44.lo=0 := by omega
  have high44:=g44.2.2.2.2.1
  have hs44 : s44.hi=0 := by omega
  have emit44:=g44.2.2.2.2.2.1
  change (8+s44.lo)%10=s44.delay at emit44
  rw [ls44] at emit44
  have ds44 : s44.delay=8 := by omega
  have bind44:=f44.2.2.2.2.2.2
  change (5+s44.hi)%10+s44.delay=z45 at bind44
  rw [hs44,ds44] at bind44
  have ez45 : z45=13 := by omega
  have emit45:=f45.2.2.2.2.2.1
  change z45%10+(z45+s45.hi)%10=z46 at emit45
  rw [ez45] at emit45
  have highQuotient45 : (13+s45.hi)/10=1 := by omega
  have ez46 : z46=6+s45.hi := by omega
  have high46:=f46.2.2.2.2.1
  have hr46 : r46.hi=0 := by omega
  have emit46:=f46.2.2.2.2.2.1
  change (z46+r46.lo)%10+r46.delay=z47 at emit46
  rw [lr46,dr46,hr46,Nat.add_zero,
    Nat.mod_eq_of_lt (show z46+1<10 by omega)] at emit46
  rcases choices47 with four | eight <;> omega

theorem b_one_one38_nine_high38_no_joint_high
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
    (hJ1 : (u (at80 j ⟨39,by omega⟩)).hi=1)
    (hL1 : (t (at80 j ⟨41,by omega⟩)).hi=1)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    False := by
  have hv (i : Time) : Valid i.val (v i) :=
    (joined_rows_physical E cs v htail i).1
  obtain ⟨m37,_,_,_,_,_,_,below,nine⟩ :=
    b_one_one38_nine_low39_high38 B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK1 E cs htail
  have notNine37 : c (at80 j ⟨37,by omega⟩)≠9 := by
    intro hc9
    have eu39:=(nine hc9).2.2.1
    have zero39 : (u (at80 j ⟨39,by omega⟩)).hi=0 := congrArg Port.hi eu39
    omega
  have upper37 : c (at80 j ⟨37,by omega⟩)≤8 := by
    rcases m37 with hc7 | hc8 | hc9 <;> omega
  obtain ⟨_,_,_,_,_,relation39⟩:=below upper37
  have bv37:=(hv (at80 j ⟨37,by omega⟩)).2.1
  have upper39 : c (at80 j ⟨39,by omega⟩)≤11 := by omega
  obtain ⟨_,eb40,eu39,modes⟩ :=
    Rec0Rotation.CompactDonorLow30One38NineSixthMiddle.b_one_one38_nine_sixth_middle
      B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  have eu39' : u (at80 j ⟨39,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa only [hJ1] using eu39
  rcases modes with eight | other
  · rcases eight with ⟨_,et40,_,ea41,_,_,ea44,et41,et42,et43⟩
    have et40' : t (at80 j ⟨40,by omega⟩)=(⟨1,1,8⟩ : Port) := by
      simpa only [hJ1] using et40
    have et41' : t (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port) := by
      simpa only [hL1] using et41
    have et42' : t (at80 j ⟨42,by omega⟩)=
        (⟨1,(t (at80 j ⟨42,by omega⟩)).hi,3+(t (at80 j ⟨42,by omega⟩)).hi⟩ : Port) := by
      simpa only [hJ1,hL1,Nat.mul_one] using et42
    have ea41' : a (at80 j ⟨41,by omega⟩)=16 := by
      simpa only [hJ1] using ea41
    have eb40' : b (at80 j ⟨40,by omega⟩)=17 := by
      simpa only [ea41'] using eb40
    have phase39 : (⟨39,by omega⟩ : Fin 80).val%4=3 := by
      change (39 : Nat)%4=3
      decide +kernel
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
    have g39:=lowThirtyLinkAt _ _ _ hseventh j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
    simp only [phase39] at g39
    rw [eu39'] at g39
    have choices40:=local_high39_odd (f39 := g39) (upper39 := upper39)
      (bv39 := (hv (at80 j ⟨39,by omega⟩)).2.1)
    have f40:=lowThirtyLinkAt _ _ _ hsixth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
    simp only [phase40] at f40
    rw [et40',eb40'] at f40
    have f41:=lowThirtyLinkAt _ _ _ hsixth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
    simp only [phase41] at f41
    rw [et41'] at f41
    have g40:=lowThirtyLinkAt _ _ _ hseventh j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
    simp only [phase40] at g40
    obtain ⟨_,_,_,upper41⟩:=local_high40_shift
      (f40 := f40) (f41 := f41) (g40 := g40) (choices40 := choices40)
      (bu41 := (hseventh (at80 j ⟨41,by omega⟩)).1.2.1)
      (bv40 := (hv (at80 j ⟨40,by omega⟩)).2.1)
    have f42:=lowThirtyLinkAt _ _ _ hsixth j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl)
    simp only [phase42] at f42
    have f43:=lowThirtyLinkAt _ _ _ hsixth j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl)
    simp only [phase43] at f43
    have ht43:=local_high41_middle
      (lt42 := congrArg Port.lo et42') (dt42 := congrArg Port.delay et42')
      (lt43 := congrArg Port.lo et43) (upper41 := upper41)
      (f41 := f41) (f42 := f42) (f43 := f43)
      (bu41 := (hseventh (at80 j ⟨41,by omega⟩)).1.2.1)
      (bu42 := (hseventh (at80 j ⟨42,by omega⟩)).1.2.1)
      (bu43 := (hseventh (at80 j ⟨43,by omega⟩)).1.2.1)
    have ea44' : a (at80 j ⟨44,by omega⟩)=8 := by
      simpa only [hJ1,hL1,ht43,Nat.mul_one,Nat.add_zero] using ea44
    obtain ⟨hp50,_,_,_,er44,_,_,ez44,_,hq48,_,_,_,er45,_,lr46,dr46,_⟩ :=
      b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine E cs htail
    have index44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
      apply Fin.ext
      change (44 : Nat)=(44 : Fin 80).val
      decide +kernel
    rw [index44] at er44 ez44 ea44'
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
    have f4_44 : Step 0 (⟨0,0,5⟩ : Port) 5 (z (at80 j 45)) (s (at80 j 44)) := by
      simpa only [phase44,er44,ez44] using
        (lowThirtyLinkAt _ _ _ hfourth j (44 : Fin 80) (45 : Fin 80) (by rfl))
    have f5_44 : Step 0 (s (at80 j 44)) 8 (a (at80 j 45)) (t (at80 j 44)) := by
      simpa only [phase44,ea44'] using
        (lowThirtyLinkAt _ _ _ hfifth j (44 : Fin 80) (45 : Fin 80) (by rfl))
    have f4_45 : Step 1 (⟨0,1,0⟩ : Port) (z (at80 j 45))
        (z (at80 j 46)) (s (at80 j 45)) := by
      simpa only [phase45,er45] using
        (lowThirtyLinkAt _ _ _ hfourth j (45 : Fin 80) (46 : Fin 80) (by rfl))
    have f4_46 : Step 2 (r (at80 j 46)) (z (at80 j 46))
        (z (at80 j 47)) (s (at80 j 46)) := by
      simpa only [phase46] using
        (lowThirtyLinkAt _ _ _ hfourth j (46 : Fin 80) (47 : Fin 80) (by rfl))
    exact local_four44_eight (lr46 := lr46) (dr46 := dr46) (choices47 := choices47)
      (f44 := f4_44) (g44 := f5_44) (f45 := f4_45) (f46 := f4_46)
      (bt44 := (hsixth (at80 j 44)).1.2.1)
      (bs45 := (hfifth (at80 j 45)).1.2.1)
      (bs46 := (hfifth (at80 j 46)).1.2.1)
  · have impossible:=other.1
    omega

#check @b_one_one38_nine_high38_no_joint_high
#print axioms b_one_one38_nine_high38_no_joint_high
end Rec0Rotation.CompactDonorNineHigh38JointHighObstruction
