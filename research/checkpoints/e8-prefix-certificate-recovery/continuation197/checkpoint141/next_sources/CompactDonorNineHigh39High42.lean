import CompactDonorNineHigh39Tail
import CompactDonorHighFiftyHigh52

/-! A finite terminal tail removes the actual low42 choice in the b39=9 arm.
Every scalar premise comes from the SAME sixth, seventh, or next tail Link. -/
namespace Rec0Rotation.CompactDonorNineHigh39High42
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open Rec0Rotation.CompactDonorNineHigh39Tail
open Rec0Rotation.CompactDonorHighFiftyHigh52
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_lower_delay38
    (t38 u38 : Port) (b38 : Nat)
    (lt38 : t38.lo=0) (dt38 : t38.delay=6+t38.hi)
    (f38 : Step 2 t38 b38 9 u38)
    (bu38 : u38.hi≤1) :
    2≤u38.delay := by
  have bt38:=f38.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f38
  have bits : t38.hi=0 ∨ t38.hi=1 := by omega
  rcases bits with zero | one
  · have eb38 : b38=3 := by omega
    omega
  · have eb38 : b38=12 := by omega
    omega

private theorem local_sixth_low42
    (u40 u41 u42 : Port) (b41 b42 : Nat)
    (f40 : Step 0 (⟨1,1,9⟩ : Port) 18 b41 u40)
    (f41 : Step 1 (⟨1,1,0⟩ : Port) b41 b42 u41)
    (f42 : Step 2 (⟨1,0,5⟩ : Port) b42 12 u42)
    (bu41 : u41.hi≤1) (bu42 : u42.hi≤1) :
    u40.lo=1 ∧ u40.delay+u40.hi=4 ∧
    u41=(⟨1,1,0⟩ : Port) ∧
    u42.lo=0 ∧ u42.delay=6+u42.hi := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f40 f41 f42
  have eb42 : b42=6 := by omega
  have eb41 : b41=12 := by omega
  exact ⟨by omega,by omega,
    lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega),
    by omega,by omega⟩

private theorem local_seventh40
    (u38 u40 v38 v39 v40 : Port) (c38 c39 c40 c41 : Nat)
    (lower38 : 2≤u38.delay)
    (lu40 : u40.lo=1) (du40 : u40.delay+u40.hi=4)
    (g38 : Step 2 u38 c38 c39 v38)
    (g39 : Step 3 (⟨0,0,0⟩ : Port) c39 c40 v39)
    (g40 : Step 0 u40 c40 c41 v40)
    (bv39 : v39.hi≤1) (bv40 : v40.hi≤1) (dv40 : v40.delay≤9) :
    u40=(⟨1,1,3⟩ : Port) ∧ c40=12 ∧ c41≤12 := by
  have bu40:=g40.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g38 g39 g40
  have lower39 : 2≤c39 := by omega
  have lower40 : 4≤c40 := by omega
  have hu40 : u40.hi=1 := by
    by_cases hz : u40.hi=0
    · have ec40 : c40=3 := by omega
      omega
    · omega
  have ec40 : c40=12 := by omega
  exact ⟨lowThirtyPortEq _ 1 1 3 lu40 hu40 (by omega),ec40,by omega⟩

private theorem local_sixth_tail_choices
    (u44 u45 u46 : Port) (b45 b46 b47 : Nat)
    (f44 : Step 0 (⟨1,0,6⟩ : Port) 5 b45 u44)
    (f45 : Step 1 (⟨0,1,0⟩ : Port) b45 b46 u45)
    (f46 : Step 2 (⟨1,1,0⟩ : Port) b46 b47 u46)
    (bu44 : u44.hi≤1) (du44 : u44.delay≤9)
    (bu45 : u45.hi≤1) (bu46 : u46.hi≤1) :
    u44.lo=0 ∧
    (u44.delay+u44.hi=4 ∨ u44.delay+u44.hi=9 ∨ u44.delay+u44.hi=10) ∧
    (u44.delay+u44.hi=4 →
      u45=(⟨0,1,0⟩ : Port) ∧ u46=(⟨1,1,0⟩ : Port)) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44 f45 f46
  have upper45 : b45≤15 := by omega
  have lower46 : 9≤b46 := by omega
  have choices45 : b45=9 ∨ b45=14 ∨ b45=15 := by omega
  have choices44 :
      u44.delay+u44.hi=4 ∨ u44.delay+u44.hi=9 ∨ u44.delay+u44.hi=10 := by
    rcases choices45 with nine | fourteen | fifteen
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  refine ⟨by omega,choices44,?_⟩
  intro low
  have eb45 : b45=9 := by omega
  have eb46 : b46=9 := by omega
  exact ⟨lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega),
    lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)⟩

private theorem local_seventh_middle
    (u42 u44 v41 v42 v43 v44 : Port) (c41 c42 c43 c44 c45 : Nat)
    (lu42 : u42.lo=0) (du42 : u42.delay=6+u42.hi)
    (lu44 : u44.lo=0)
    (choices44 :
      u44.delay+u44.hi=4 ∨ u44.delay+u44.hi=9 ∨ u44.delay+u44.hi=10)
    (upper41 : c41≤12)
    (g41 : Step 1 (⟨1,1,0⟩ : Port) c41 c42 v41)
    (g42 : Step 2 u42 c42 c43 v42)
    (g43 : Step 3 (⟨1,1,0⟩ : Port) c43 c44 v43)
    (g44 : Step 0 u44 c44 c45 v44)
    (bv41 : v41.hi≤1) (bv42 : v42.hi≤1)
    (bv43 : v43.hi≤1) (bv44 : v44.hi≤1) :
    c41=12 ∧ c42=5 ∧ c43=11 ∧ c44=4 ∧
    u44=(⟨0,0,4⟩ : Port) ∧
    v41=(⟨1,0,0⟩ : Port) ∧
    v42.lo=0 ∧ v42.delay=5+v42.hi ∧
    v43=(⟨1,1,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g41 g42 g43 g44
  have upper42 : c42≤6 := by omega
  have hu42 : u42.hi=0 := by omega
  have upper43 : c43≤12 := by omega
  have upper44 : c44≤6 := by omega
  have hu44 : u44.hi=0 := by omega
  have ec44 : c44=4 := by
    rcases choices44 with four | nine | ten <;> omega
  have ec43 : c43=11 := by omega
  have ec42 : c42=5 := by omega
  have ec41 : c41=12 := by omega
  exact ⟨ec41,ec42,ec43,ec44,
    lowThirtyPortEq _ 0 0 4 lu44 hu44 (by omega),
    lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega),
    by omega,by omega,
    lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)⟩

private theorem local_seventh_tail
    (v44 v45 v46 : Port) (c45 c46 c47 : Nat)
    (g44 : Step 0 (⟨0,0,4⟩ : Port) 4 c45 v44)
    (g45 : Step 1 (⟨0,1,0⟩ : Port) c45 c46 v45)
    (g46 : Step 2 (⟨1,1,0⟩ : Port) c46 c47 v46)
    (bv44 : v44.hi≤1) (dv44 : v44.delay≤9)
    (bv45 : v45.hi≤1) (bv46 : v46.hi≤1) :
    (v44.lo=0 ∧ v44.delay+v44.hi=5 ∧ v45=(⟨0,1,0⟩ : Port)) ∨
    (v44=(⟨0,1,9⟩ : Port) ∧ v45=(⟨1,1,0⟩ : Port)) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g44 g45 g46
  have upper45 : c45≤14 := by omega
  have lower46 : 9≤c46 := by omega
  have choices45 : c45=9 ∨ c45=14 := by omega
  rcases choices45 with nine | fourteen
  · exact Or.inl ⟨by omega,by omega,
      lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega)⟩
  · exact Or.inr ⟨lowThirtyPortEq _ 0 1 9 (by omega) (by omega) (by omega),
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)⟩

private theorem local_target40
    (v40 : Port)
    (g40 : Step 0 (⟨1,1,3⟩ : Port) 12 12 v40)
    (bv40 : v40.hi≤1) (dv40 : v40.delay≤9) :
    v40=(⟨1,1,9⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g40
  exact lowThirtyPortEq _ 1 1 9 (by omega) (by omega) (by omega)

private theorem local_eighth_conflict
    (v42 v44 w40 w41 w42 w43 w44 : Port) (d40 d41 d42 d43 d44 d45 : Nat)
    (lv42 : v42.lo=0) (dv42 : v42.delay=5+v42.hi)
    (lv44 : v44.lo=0) (dv44 : v44.delay+v44.hi=5)
    (k40 : Step 0 (⟨1,1,9⟩ : Port) d40 d41 w40)
    (k41 : Step 1 (⟨1,0,0⟩ : Port) d41 d42 w41)
    (k42 : Step 2 v42 d42 d43 w42)
    (k43 : Step 3 (⟨1,1,0⟩ : Port) d43 d44 w43)
    (k44 : Step 0 v44 d44 d45 w44)
    (bw40 : w40.hi≤1) (bw41 : w41.hi≤1)
    (bw42 : w42.hi≤1) (bw43 : w43.hi≤1) (bw44 : w44.hi≤1) : False := by
  have bv42:=k42.1.2.1
  have bv44:=k44.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at k40 k41 k42 k43 k44
  have ed40 : d40=18 := by omega
  have lower41 : 8≤d41 := by omega
  have upper41 : d41≤9 := by omega
  have choices42 : d42=9 ∨ d42=17 ∨ d42=18 := by omega
  have lower43 : 13≤d43 := by
    rcases choices42 with nine | seventeen | eighteen <;> omega
  have upper43 : d43≤15 := by
    rcases choices42 with nine | seventeen | eighteen <;> omega
  have lower44 : 7≤d44 := by omega
  have upper44 : d44≤12 := by omega
  have bits44 : v44.hi=0 ∨ v44.hi=1 := by omega
  rcases bits44 with zero | one <;> omega

theorem b_one_one38_nine_high39_high42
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
    (t (at80 j 42)).hi=1 := by
  have bt42:=(hsixth (at80 j 42)).1.2.1
  by_cases hone : (t (at80 j 42)).hi=1
  · exact hone
  · exfalso
    have ht42zero : (t (at80 j 42)).hi=0 := by omega
    have hv : ∀ i : Time, Valid i.val (v i) :=
      fun i => (joined_rows_physical E cs v htail i).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,lt38,dt38,_⟩ :=
      b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine E cs htail
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,et44,et45,et46,eb43,eb44,eu43⟩ :=
      b_one_one38_nine_high39_tail B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hnine hhigh39 E cs htail
    have modes:=(b_one_one38_nine_sixth_middle B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail).2.2.2
    rcases modes with eight | nine
    · have eb39:=eight.1
      omega
    · rcases nine with ⟨_,eb40,eu39,et40,_,_,_,_,et41,et42,_,_⟩
      have et42zero : t (at80 j 42)=(⟨1,0,5⟩ : Port) := by
        simpa only [ht42zero,Nat.add_zero] using et42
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
      have f6_38 : Step 2 (t (at80 j (38 : Fin 80))) (b (at80 j (38 : Fin 80))) 9 (u (at80 j (38 : Fin 80))) := by
        simpa only [phase38,hhigh39] using
          (lowThirtyLinkAt _ _ _ hsixth j (38 : Fin 80) (39 : Fin 80) (by rfl))
      have f6_40 : Step 0 (⟨1,1,9⟩ : Port) 18 (b (at80 j (41 : Fin 80))) (u (at80 j (40 : Fin 80))) := by
        simpa only [phase40,et40,eb40] using
          (lowThirtyLinkAt _ _ _ hsixth j (40 : Fin 80) (41 : Fin 80) (by rfl))
      have f6_41 : Step 1 (⟨1,1,0⟩ : Port) (b (at80 j (41 : Fin 80))) (b (at80 j (42 : Fin 80))) (u (at80 j (41 : Fin 80))) := by
        simpa only [phase41,et41] using
          (lowThirtyLinkAt _ _ _ hsixth j (41 : Fin 80) (42 : Fin 80) (by rfl))
      have f6_42 : Step 2 (⟨1,0,5⟩ : Port) (b (at80 j (42 : Fin 80))) 12 (u (at80 j (42 : Fin 80))) := by
        simpa only [phase42,et42zero,eb43] using
          (lowThirtyLinkAt _ _ _ hsixth j (42 : Fin 80) (43 : Fin 80) (by rfl))
      have f6_44 : Step 0 (⟨1,0,6⟩ : Port) 5 (b (at80 j (45 : Fin 80))) (u (at80 j (44 : Fin 80))) := by
        simpa only [phase44,et44,eb44] using
          (lowThirtyLinkAt _ _ _ hsixth j (44 : Fin 80) (45 : Fin 80) (by rfl))
      have f6_45 : Step 1 (⟨0,1,0⟩ : Port) (b (at80 j (45 : Fin 80))) (b (at80 j (46 : Fin 80))) (u (at80 j (45 : Fin 80))) := by
        simpa only [phase45,et45] using
          (lowThirtyLinkAt _ _ _ hsixth j (45 : Fin 80) (46 : Fin 80) (by rfl))
      have f6_46 : Step 2 (⟨1,1,0⟩ : Port) (b (at80 j (46 : Fin 80))) (b (at80 j (47 : Fin 80))) (u (at80 j (46 : Fin 80))) := by
        simpa only [phase46,et46] using
          (lowThirtyLinkAt _ _ _ hsixth j (46 : Fin 80) (47 : Fin 80) (by rfl))
      have lower38:=local_lower_delay38
        (lt38 := lt38) (dt38 := dt38) (f38 := f6_38)
        (bu38 := (hseventh (at80 j 38)).1.2.1)
      obtain ⟨lu40,du40,eu41,lu42,du42⟩:=local_sixth_low42
        (f40 := f6_40) (f41 := f6_41) (f42 := f6_42)
        (bu41 := (hseventh (at80 j 41)).1.2.1)
        (bu42 := (hseventh (at80 j 42)).1.2.1)
      obtain ⟨lu44,choices44,low44⟩:=local_sixth_tail_choices
        (f44 := f6_44) (f45 := f6_45) (f46 := f6_46)
        (bu44 := (hseventh (at80 j 44)).1.2.1)
        (du44 := (hseventh (at80 j 44)).1.2.2.1)
        (bu45 := (hseventh (at80 j 45)).1.2.1)
        (bu46 := (hseventh (at80 j 46)).1.2.1)
      have g38 : Step 2 (u (at80 j (38 : Fin 80))) (c (at80 j (38 : Fin 80))) (c (at80 j (39 : Fin 80))) (v (at80 j (38 : Fin 80))) := by
        simpa only [phase38] using
          (lowThirtyLinkAt _ _ _ hseventh j (38 : Fin 80) (39 : Fin 80) (by rfl))
      have g39 : Step 3 (⟨0,0,0⟩ : Port) (c (at80 j (39 : Fin 80))) (c (at80 j (40 : Fin 80))) (v (at80 j (39 : Fin 80))) := by
        simpa only [phase39,eu39] using
          (lowThirtyLinkAt _ _ _ hseventh j (39 : Fin 80) (40 : Fin 80) (by rfl))
      have g40 : Step 0 (u (at80 j (40 : Fin 80))) (c (at80 j (40 : Fin 80))) (c (at80 j (41 : Fin 80))) (v (at80 j (40 : Fin 80))) := by
        simpa only [phase40] using
          (lowThirtyLinkAt _ _ _ hseventh j (40 : Fin 80) (41 : Fin 80) (by rfl))
      have g41 : Step 1 (⟨1,1,0⟩ : Port) (c (at80 j (41 : Fin 80))) (c (at80 j (42 : Fin 80))) (v (at80 j (41 : Fin 80))) := by
        simpa only [phase41,eu41] using
          (lowThirtyLinkAt _ _ _ hseventh j (41 : Fin 80) (42 : Fin 80) (by rfl))
      have g42 : Step 2 (u (at80 j (42 : Fin 80))) (c (at80 j (42 : Fin 80))) (c (at80 j (43 : Fin 80))) (v (at80 j (42 : Fin 80))) := by
        simpa only [phase42] using
          (lowThirtyLinkAt _ _ _ hseventh j (42 : Fin 80) (43 : Fin 80) (by rfl))
      have g43 : Step 3 (⟨1,1,0⟩ : Port) (c (at80 j (43 : Fin 80))) (c (at80 j (44 : Fin 80))) (v (at80 j (43 : Fin 80))) := by
        simpa only [phase43,eu43] using
          (lowThirtyLinkAt _ _ _ hseventh j (43 : Fin 80) (44 : Fin 80) (by rfl))
      have g44 : Step 0 (u (at80 j (44 : Fin 80))) (c (at80 j (44 : Fin 80))) (c (at80 j (45 : Fin 80))) (v (at80 j (44 : Fin 80))) := by
        simpa only [phase44] using
          (lowThirtyLinkAt _ _ _ hseventh j (44 : Fin 80) (45 : Fin 80) (by rfl))
      obtain ⟨eu40,ec40,upper41⟩:=local_seventh40
        (lower38 := lower38) (lu40 := lu40) (du40 := du40)
        (g38 := g38) (g39 := g39) (g40 := g40)
        (bv39 := (hv (at80 j 39)).2.1)
        (bv40 := (hv (at80 j 40)).2.1)
        (dv40 := (hv (at80 j 40)).2.2.1)
      obtain ⟨ec41,_,_,ec44,eu44,ev41,lv42,dv42,ev43⟩:=local_seventh_middle
        (lu42 := lu42) (du42 := du42) (lu44 := lu44) (choices44 := choices44)
        (upper41 := upper41) (g41 := g41) (g42 := g42) (g43 := g43) (g44 := g44)
        (bv41 := (hv (at80 j 41)).2.1) (bv42 := (hv (at80 j 42)).2.1)
        (bv43 := (hv (at80 j 43)).2.1) (bv44 := (hv (at80 j 44)).2.1)
      have g40exact : Step 0 (⟨1,1,3⟩ : Port) 12 12 (v (at80 j 40)) := by
        simpa only [eu40,ec40,ec41] using g40
      have ev40:=local_target40 (g40 := g40exact)
        (bv40 := (hv (at80 j 40)).2.1) (dv40 := (hv (at80 j 40)).2.2.1)
      have sum44 : (u (at80 j 44)).delay+(u (at80 j 44)).hi=4 := by
        rw [eu44]
        rfl
      obtain ⟨eu45,eu46⟩:=low44 sum44
      have g44exact : Step 0 (⟨0,0,4⟩ : Port) 4 (c (at80 j 45)) (v (at80 j 44)) := by
        simpa only [eu44,ec44] using g44
      have g45 : Step 1 (⟨0,1,0⟩ : Port)
          (c (at80 j 45)) (c (at80 j 46)) (v (at80 j 45)) := by
        simpa only [phase45,eu45] using
          (lowThirtyLinkAt _ _ _ hseventh j (45 : Fin 80) (46 : Fin 80) (by rfl))
      have g46 : Step 2 (⟨1,1,0⟩ : Port)
          (c (at80 j 46)) (c (at80 j 47)) (v (at80 j 46)) := by
        simpa only [phase46,eu46] using
          (lowThirtyLinkAt _ _ _ hseventh j (46 : Fin 80) (47 : Fin 80) (by rfl))
      have last:=local_seventh_tail
        (g44 := g44exact) (g45 := g45) (g46 := g46)
        (bv44 := (hv (at80 j 44)).2.1) (dv44 := (hv (at80 j 44)).2.2.1)
        (bv45 := (hv (at80 j 45)).2.1) (bv46 := (hv (at80 j 46)).2.1)
      rcases last with good | pair
      · obtain ⟨lv44,dv44,_⟩:=good
        cases cs with
        | nil =>
          change v=(fun i => portFamily i.val (E i)) at htail
          have hd : (v (at80 j 40)).delay=
              (portFamily (at80 j 40).val (E (at80 j 40))).delay :=
            congrArg (fun p : Profile => (p (at80 j 40)).delay) htail
          rw [ev40] at hd
          change 9=(portFamily (at80 j 40).val (E (at80 j 40))).delay at hd
          have hb:=high52TerminalDelay (at80 j 40).val (E (at80 j 40))
          omega
        | cons d ds =>
          obtain ⟨w,hd,hw⟩:=htail
          have hwvalid : ∀ i : Time, Valid i.val (w i) :=
            fun i => (joined_rows_physical E ds w hw i).1
          have k40 : Step 0 (⟨1,1,9⟩ : Port)
              (d (at80 j 40)) (d (at80 j 41)) (w (at80 j 40)) := by
            simpa only [phase40,ev40] using
              (lowThirtyLinkAt _ _ _ hd j (40 : Fin 80) (41 : Fin 80) (by rfl))
          have k41 : Step 1 (⟨1,0,0⟩ : Port)
              (d (at80 j 41)) (d (at80 j 42)) (w (at80 j 41)) := by
            simpa only [phase41,ev41] using
              (lowThirtyLinkAt _ _ _ hd j (41 : Fin 80) (42 : Fin 80) (by rfl))
          have k42 : Step 2 (v (at80 j 42))
              (d (at80 j 42)) (d (at80 j 43)) (w (at80 j 42)) := by
            simpa only [phase42] using
              (lowThirtyLinkAt _ _ _ hd j (42 : Fin 80) (43 : Fin 80) (by rfl))
          have k43 : Step 3 (⟨1,1,0⟩ : Port)
              (d (at80 j 43)) (d (at80 j 44)) (w (at80 j 43)) := by
            simpa only [phase43,ev43] using
              (lowThirtyLinkAt _ _ _ hd j (43 : Fin 80) (44 : Fin 80) (by rfl))
          have k44 : Step 0 (v (at80 j 44))
              (d (at80 j 44)) (d (at80 j 45)) (w (at80 j 44)) := by
            simpa only [phase44] using
              (lowThirtyLinkAt _ _ _ hd j (44 : Fin 80) (45 : Fin 80) (by rfl))
          exact local_eighth_conflict
            (lv42 := lv42) (dv42 := dv42) (lv44 := lv44) (dv44 := dv44)
            (k40 := k40) (k41 := k41) (k42 := k42) (k43 := k43) (k44 := k44)
            (bw40 := (hwvalid (at80 j 40)).2.1)
            (bw41 := (hwvalid (at80 j 41)).2.1)
            (bw42 := (hwvalid (at80 j 42)).2.1)
            (bw43 := (hwvalid (at80 j 43)).2.1)
            (bw44 := (hwvalid (at80 j 44)).2.1)
      · have hj:=j.isLt
        have fullPhase44 : (at80 j (44 : Fin 80)).val%4=0 := by
          dsimp only [at80]
          change (80*j.val+44)%4=0
          omega
        have next44 : tick (at80 j (44 : Fin 80))=at80 j (45 : Fin 80) := by
          apply Fin.ext
          dsimp only [tick,at80]
          change (80*j.val+44+1)%240=80*j.val+45
          omega
        have hp : MovingNinePair v (at80 j 44) :=
          ⟨pair.1,by simpa only [next44] using pair.2⟩
        exact (moving_nine_pair_no_terminal_cap E cs v (at80 j 44) fullPhase44 hp) htail

#check @b_one_one38_nine_high39_high42
#print axioms b_one_one38_nine_high39_high42
end Rec0Rotation.CompactDonorNineHigh39High42
