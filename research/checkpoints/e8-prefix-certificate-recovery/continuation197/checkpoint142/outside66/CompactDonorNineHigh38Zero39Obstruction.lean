import CompactDonorNineHigh38NineObstruction

/-! The high-T38 contact cannot keep U39 low on the same finite terminal cap. -/
namespace Rec0Rotation.CompactDonorNineHigh38Zero39Obstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactDonorNineHigh38Left
open Rec0Rotation.CompactDonorNineHigh38NineObstruction
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_zero39_range
    (v39 : Port) (c39 c40 : Nat)
    (f39 : Step 3 (⟨0,0,0⟩ : Port) c39 c40 v39)
    (lower39 : 8≤c39) :
    16≤c40 ∧ c40≤18 := by
  have high39:=f39.2.2.2.2.1
  change (c39+v39.hi)/10=0 at high39
  have sum39 : c39+v39.hi<10 := by omega
  have small39 : c39<10 := by omega
  have emit39:=f39.2.2.2.2.2.1
  change c39%10+(c39+v39.hi)%10=c40 at emit39
  rw [Nat.mod_eq_of_lt small39,Nat.mod_eq_of_lt sum39] at emit39
  exact ⟨by omega,f39.2.2.1⟩

private theorem local_zero40_shift
    (u40 v40 : Port) (b41 c40 c41 : Nat)
    (f40 : Step 0 (⟨1,1,7⟩ : Port) 16 b41 u40)
    (g40 : Step 0 u40 c40 c41 v40)
    (lower40 : 16≤c40) (upper40 : c40≤18)
    (bv40 : v40.hi≤1) :
    u40.hi=1 ∧ b41+2=c40 ∧ 14≤b41 ∧ b41≤16 := by
  have low40:=f40.2.2.2.1
  change (17 : Nat)/10=u40.lo at low40
  have lu40 : u40.lo=1 := by omega
  have high40:=g40.2.2.2.2.1
  have hu40 : u40.hi=1 := by omega
  have emit40:=g40.2.2.2.2.2.1
  change (c40+u40.lo)%10=u40.delay at emit40
  rw [lu40] at emit40
  have quotient40 : (c40+1)/10=1 := by omega
  have balance40 : u40.delay+9=c40 := by omega
  have bind40:=f40.2.2.2.2.2.2
  change (16+u40.hi)%10+u40.delay=b41 at bind40
  rw [hu40] at bind40
  change 7+u40.delay=b41 at bind40
  exact ⟨hu40,by omega,by omega,by omega⟩

private theorem local_zero41_middle
    (t42 t43 u41 u42 u43 : Port) (b41 b42 b43 b44 : Nat)
    (lt42 : t42.lo=1) (dt42 : t42.delay=1+t42.hi)
    (lower41 : 14≤b41) (upper41 : b41≤16)
    (f41 : Step 1 (⟨1,1,0⟩ : Port) b41 b42 u41)
    (f42 : Step 2 t42 b42 b43 u42)
    (f43 : Step 3 t43 b43 b44 u43)
    (bu41 : u41.hi≤1) (bu42 : u42.hi≤1) (bu43 : u43.hi≤1) :
    t43.hi=0 := by
  have high41:=f41.2.2.2.2.1
  change (b41+u41.hi)/10=1 at high41
  have lowQuotient41 : (b41+1)/10=1 := by omega
  have emit41:=f41.2.2.2.2.2.1
  change (b41+1)%10+(b41+u41.hi)%10=b42 at emit41
  have balance41 : b42+20=2*b41+1+u41.hi := by omega
  have lower42 : 9≤b42 := by omega
  have upper42 : b42≤14 := by omega
  have high42:=f42.2.2.2.2.1
  have bt42 : t42.hi≤1 := by omega
  have emit42:=f42.2.2.2.2.2.1
  change (b42+t42.lo)%10+t42.delay=b43 at emit42
  rw [lt42,dt42] at emit42
  have upper43 : b43≤7 := by
    by_cases hnine : b42=9
    · rw [hnine] at emit42
      omega
    · have lowerTen : 10≤b42 := by omega
      have lowQuotient42 : (b42+1)/10=1 := by omega
      have balance42 : b43+8=b42+t42.hi := by omega
      omega
  have high43:=f43.2.2.2.2.1
  omega

theorem b_one_one38_nine_high38_no_zero39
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
    (hJ0 : (u (at80 j ⟨39,by omega⟩)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    False := by
  have hv (i : Time) : Valid i.val (v i) :=
    (joined_rows_physical E cs v htail i).1
  by_cases hc9 : c (at80 j ⟨37,by omega⟩)=9
  · exact b_one_one38_nine_high38_nine_no_terminal_cap
      B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 hK1 hc9 E cs htail
  · obtain ⟨m37,_,_,_,_,_,_,below,_⟩ :=
      b_one_one38_nine_low39_high38 B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine h8 hK1 E cs htail
    have lower37 : 7≤c (at80 j ⟨37,by omega⟩) := by
      rcases m37 with h7 | h8' | h9 <;> omega
    have upper37 : c (at80 j ⟨37,by omega⟩)≤8 := by
      rcases m37 with h7 | h8' | h9 <;> omega
    obtain ⟨_,_,_,_,_,relation39⟩:=below upper37
    have lower39 : 8≤c (at80 j ⟨39,by omega⟩) := by omega
    obtain ⟨_,eb40,eu39,modes⟩ :=
      Rec0Rotation.CompactDonorLow30One38NineSixthMiddle.b_one_one38_nine_sixth_middle
        B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine E cs htail
    have eu39' : u (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) := by
      simpa only [hJ0] using eu39
    rcases modes with eight | other
    · rcases eight with ⟨_,et40,lowerJL,ea41,_,_,ea44,et41,et42,et43⟩
      have bt41:=(hsixth (at80 j ⟨41,by omega⟩)).1.2.1
      have hL1 : (t (at80 j ⟨41,by omega⟩)).hi=1 := by omega
      have et40' : t (at80 j ⟨40,by omega⟩)=(⟨1,1,7⟩ : Port) := by
        simpa only [hJ0,Nat.add_zero] using et40
      have et41' : t (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port) := by
        simpa only [hL1] using et41
      have et42' : t (at80 j ⟨42,by omega⟩)=
          (⟨1,(t (at80 j ⟨42,by omega⟩)).hi,1+(t (at80 j ⟨42,by omega⟩)).hi⟩ : Port) := by
        simpa only [hJ0,hL1,Nat.mul_zero,Nat.zero_add] using et42
      have ea41' : a (at80 j ⟨41,by omega⟩)=15 := by
        simpa only [hJ0,Nat.add_zero] using ea41
      have eb40' : b (at80 j ⟨40,by omega⟩)=16 := by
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
      obtain ⟨lower40,upper40⟩:=local_zero39_range (f39 := g39) (lower39 := lower39)
      have f40:=lowThirtyLinkAt _ _ _ hsixth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
      simp only [phase40] at f40
      rw [et40',eb40'] at f40
      have g40:=lowThirtyLinkAt _ _ _ hseventh j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
      simp only [phase40] at g40
      obtain ⟨_,_,lower41,upper41⟩:=local_zero40_shift
        (f40 := f40) (g40 := g40) (lower40 := lower40) (upper40 := upper40)
        (bv40 := (hv (at80 j ⟨40,by omega⟩)).2.1)
      have f41:=lowThirtyLinkAt _ _ _ hsixth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
      simp only [phase41] at f41
      rw [et41'] at f41
      have f42:=lowThirtyLinkAt _ _ _ hsixth j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl)
      simp only [phase42] at f42
      have f43:=lowThirtyLinkAt _ _ _ hsixth j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl)
      simp only [phase43] at f43
      have ht43:=local_zero41_middle
        (lt42 := congrArg Port.lo et42') (dt42 := congrArg Port.delay et42')
        (lower41 := lower41) (upper41 := upper41)
        (f41 := f41) (f42 := f42) (f43 := f43)
        (bu41 := (hseventh (at80 j ⟨41,by omega⟩)).1.2.1)
        (bu42 := (hseventh (at80 j ⟨42,by omega⟩)).1.2.1)
        (bu43 := (hseventh (at80 j ⟨43,by omega⟩)).1.2.1)
      have ea44' : a (at80 j ⟨44,by omega⟩)=4 := by
        simpa only [hJ0,hL1,ht43,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using ea44
      have index44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
        apply Fin.ext
        change (44 : Nat)=(44 : Fin 80).val
        decide +kernel
      rw [index44] at ea44'
      exact b_one_one38_nine_no_four44
        B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine ea44' E cs htail
    · have impossible:=other.1
      omega

#check @b_one_one38_nine_high38_no_zero39
#print axioms b_one_one38_nine_high38_no_zero39
end Rec0Rotation.CompactDonorNineHigh38Zero39Obstruction
