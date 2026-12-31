import CompactDonorLow30One38NineLowU36

/-! Exact left propagation in the actual b39=8 nine-contact branch.
All high fields belong to the same supplied profiles and finite terminal tail. -/
namespace Rec0Rotation.CompactDonorNineLow39Left
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactDonorLow30One38NineLowU36
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_sixth_eight
    (t38 u37 u38 : Port) (b37 b38 : Nat)
    (lt38 : t38.lo=0) (dt38 : t38.delay=6+t38.hi)
    (f37 : Step 1 (⟨1,1,0⟩ : Port) b37 b38 u37)
    (f38 : Step 2 t38 b38 8 u38)
    (bu37 : u37.hi≤1) (bu38 : u38.hi≤1) :
    b37=10+5*t38.hi ∧ b38=2+9*t38.hi ∧
    u37=(⟨1,1-t38.hi,0⟩ : Port) ∧
    u38=(⟨t38.hi,u38.hi,2-t38.hi+u38.hi⟩ : Port) := by
  have bt38:=f38.1.2.1
  have high37:=f37.2.2.2.2.1
  have high38:=f38.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f37 f38
  have bits : t38.hi=0 ∨ t38.hi=1 := by omega
  have eb38 : b38=2+9*t38.hi := by
    rcases bits with hz | ho
    · have upper : b38≤9 := by omega
      omega
    · have lower : 9≤b38 := by omega
      have notNine : b38≠9 := by omega
      have ten : 10≤b38 := by omega
      omega
  have lower37 : 10≤b37 := by
    have lower : 9≤b37 := by omega
    have notNine : b37≠9 := by
      intro h
      rcases bits with hz | ho <;> omega
    omega
  have eb37 : b37=10+5*t38.hi := by
    rcases bits with hz | ho <;> omega
  have hu37 : u37.hi=1-t38.hi := by
    rcases bits with hz | ho <;> omega
  have lu38 : u38.lo=t38.hi := by
    rcases bits with hz | ho <;> omega
  have du38 : u38.delay=2-t38.hi+u38.hi := by
    rcases bits with hz | ho <;> omega
  exact ⟨eb37,eb38,
    lowThirtyPortEq _ 1 (1-t38.hi) 0 (by omega) hu37 (by omega),
    lowThirtyPortEq _ t38.hi u38.hi (2-t38.hi+u38.hi) lu38 rfl du38⟩

private theorem local_seventh_prefix
    (K : Nat) (hK : K≤1) (v34 v35 : Port)
    (c34 c35 c36 : Nat) (ec36 : c36=2+5*K)
    (g34 : Step 2 (⟨1,1,4⟩ : Port) c34 c35 v34)
    (g35 : Step 3 (⟨0,1,0⟩ : Port) c35 c36 v35)
    (bv34 : v34.hi≤1) (bv35 : v35.hi≤1) :
    c34=16+2*K ∧ c35=11+2*K ∧
    v34=(⟨1,v34.hi,6+2*K+v34.hi⟩ : Port) ∧
    v35=(⟨1,K,0⟩ : Port) := by
  have high34:=g34.2.2.2.2.1
  have high35:=g35.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g34 g35
  have bits : K=0 ∨ K=1 := by omega
  have lower35 : 10≤c35 := by
    have lower : 9≤c35 := by omega
    have notNine : c35≠9 := by
      intro h
      rcases bits with hz | ho <;> omega
    omega
  have ec35 : c35=11+2*K := by
    rcases bits with hz | ho <;> omega
  have hv35 : v35.hi=K := by
    rcases bits with hz | ho <;> omega
  have ec34 : c34=16+2*K := by
    rcases bits with hz | ho <;> omega
  have dv34 : v34.delay=6+2*K+v34.hi := by
    rcases bits with hz | ho <;> omega
  exact ⟨ec34,ec35,
    lowThirtyPortEq _ 1 v34.hi (6+2*K+v34.hi) (by omega) rfl dv34,
    lowThirtyPortEq _ 1 K 0 (by omega) hv35 (by omega)⟩

theorem b_one_one38_nine_low39_left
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
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    b (at80 j ⟨37,by omega⟩)=10+5*(t (at80 j ⟨38,by omega⟩)).hi ∧
    b (at80 j ⟨38,by omega⟩)=2+9*(t (at80 j ⟨38,by omega⟩)).hi ∧
    u (at80 j ⟨36,by omega⟩)=(⟨0,0,2+5*(t (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    u (at80 j ⟨37,by omega⟩)=(⟨1,1-(t (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) ∧
    u (at80 j ⟨38,by omega⟩)=
      (⟨(t (at80 j ⟨38,by omega⟩)).hi,(u (at80 j ⟨38,by omega⟩)).hi,
        2-(t (at80 j ⟨38,by omega⟩)).hi+(u (at80 j ⟨38,by omega⟩)).hi⟩ : Port) ∧
    c (at80 j ⟨34,by omega⟩)=16+2*(t (at80 j ⟨38,by omega⟩)).hi ∧
    c (at80 j ⟨35,by omega⟩)=11+2*(t (at80 j ⟨38,by omega⟩)).hi ∧
    c (at80 j ⟨36,by omega⟩)=2+5*(t (at80 j ⟨38,by omega⟩)).hi ∧
    v (at80 j ⟨34,by omega⟩)=
      (⟨1,(v (at80 j ⟨34,by omega⟩)).hi,
        6+2*(t (at80 j ⟨38,by omega⟩)).hi+(v (at80 j ⟨34,by omega⟩)).hi⟩ : Port) ∧
    v (at80 j ⟨35,by omega⟩)=(⟨1,(t (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,et37,lt38,dt38,_⟩ :=
    b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  obtain ⟨eu34,eu35,hu36,ports36,ec36,join37⟩ :=
    b_one_one38_nine_terminal_low_u36 B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  have phase34 : (⟨34,by omega⟩ : Fin 80).val%4=2 := by
    change (34 : Nat)%4=2
    decide +kernel
  have phase35 : (⟨35,by omega⟩ : Fin 80).val%4=3 := by
    change (35 : Nat)%4=3
    decide +kernel
  have phase37 : (⟨37,by omega⟩ : Fin 80).val%4=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have phase38 : (⟨38,by omega⟩ : Fin 80).val%4=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have f37:=lowThirtyLinkAt _ _ _ hsixth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at f37
  have f38:=lowThirtyLinkAt _ _ _ hsixth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at f38
  have g34:=lowThirtyLinkAt _ _ _ hseventh j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34] at g34
  have g35:=lowThirtyLinkAt _ _ _ hseventh j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35] at g35
  rw [et37] at f37
  rw [h8] at f38
  obtain ⟨eb37,eb38,eu37,eu38⟩:=local_sixth_eight
    (lt38 := lt38) (dt38 := dt38) (f37 := f37) (f38 := f38)
    (bu37 := (hseventh (at80 j ⟨37,by omega⟩)).1.2.1)
    (bu38 := (hseventh (at80 j ⟨38,by omega⟩)).1.2.1)
  have lu36 : (u (at80 j ⟨36,by omega⟩)).lo=0 := by
    rcases ports36 with h | h | h <;> simp only [h]
  have eu36 : u (at80 j ⟨36,by omega⟩)=
      (⟨0,0,2+5*(t (at80 j ⟨38,by omega⟩)).hi⟩ : Port) :=
    lowThirtyPortEq _ 0 0 (2+5*(t (at80 j ⟨38,by omega⟩)).hi) lu36 hu36 (by omega)
  have ec36' : c (at80 j ⟨36,by omega⟩)=2+5*(t (at80 j ⟨38,by omega⟩)).hi := by
    simpa only [eu36] using ec36
  rw [eu34] at g34
  rw [eu35] at g35
  obtain ⟨ec34,ec35,ev34,ev35⟩:=local_seventh_prefix
    (K := (t (at80 j ⟨38,by omega⟩)).hi) (hK := (hsixth (at80 j ⟨38,by omega⟩)).1.2.1)
    (ec36 := ec36') (g34 := g34) (g35 := g35)
    (bv34 := (joined_rows_physical E cs v htail (at80 j ⟨34,by omega⟩)).1.2.1)
    (bv35 := (joined_rows_physical E cs v htail (at80 j ⟨35,by omega⟩)).1.2.1)
  exact ⟨eb37,eb38,eu36,eu37,eu38,ec34,ec35,ec36',ev34,ev35⟩

private theorem local_seventh_low38
    (u38 u39 v36 v37 v38 v39 : Port) (c37 c38 c39 c40 : Nat)
    (lu38 : u38.lo=0) (du38 : u38.delay=2+u38.hi)
    (g36 : Step 0 (⟨0,0,2⟩ : Port) 2 c37 v36)
    (g37 : Step 1 (⟨1,1,0⟩ : Port) c37 c38 v37)
    (g38 : Step 2 u38 c38 c39 v38)
    (g39 : Step 3 u39 c39 c40 v39)
    (bv36 : v36.hi≤1) (dv36 : v36.delay≤9)
    (bv37 : v37.hi≤1) (bv38 : v38.hi≤1) (bv39 : v39.hi≤1) :
    u38=(⟨0,0,2⟩ : Port) ∧ u39.hi=0 ∧
    c37≤12 ∧ c38≤6 ∧ c39≤8 := by
  have high37:=g37.2.2.2.2.1
  have high38:=g38.2.2.2.2.1
  have high39:=g39.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g36 g37 g38 g39
  have upper37 : c37≤12 := by omega
  have lower37 : 9≤c37 := by omega
  have upper38 : c38≤6 := by
    by_cases hnine : c37=9
    · have ezero : c38=0 := by omega
      omega
    · have hten : 10≤c37 := by omega
      omega
  have hu38 : u38.hi=0 := by omega
  have upper39 : c39≤8 := by omega
  have hu39 : u39.hi=0 := by omega
  exact ⟨lowThirtyPortEq _ 0 0 2 lu38 hu38 (by omega),
    hu39,upper37,upper38,upper39⟩

theorem b_one_one38_nine_low39_low38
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
    u (at80 j ⟨38,by omega⟩)=(⟨0,0,2⟩ : Port) ∧
    u (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    t (at80 j ⟨40,by omega⟩)=(⟨1,1,7⟩ : Port) ∧
    t (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    b (at80 j ⟨40,by omega⟩)=16 ∧
    a (at80 j ⟨41,by omega⟩)=15 ∧
    a (at80 j ⟨42,by omega⟩)=11 ∧
    a (at80 j ⟨43,by omega⟩)=2 ∧
    a (at80 j ⟨44,by omega⟩)=4+(t (at80 j ⟨43,by omega⟩)).hi ∧
    t (at80 j ⟨42,by omega⟩)=
      (⟨1,(t (at80 j ⟨42,by omega⟩)).hi,1+(t (at80 j ⟨42,by omega⟩)).hi⟩ : Port) ∧
    t (at80 j ⟨43,by omega⟩)=
      (⟨0,(t (at80 j ⟨43,by omega⟩)).hi,0⟩ : Port) ∧
    c (at80 j ⟨37,by omega⟩)≤12 ∧
    c (at80 j ⟨38,by omega⟩)≤6 ∧
    c (at80 j ⟨39,by omega⟩)≤8 := by
  obtain ⟨_,_,u36,u37,u38,_,_,c36,_,_⟩ :=
    b_one_one38_nine_low39_left B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine h8 E cs htail
  have eu36 : u (at80 j ⟨36,by omega⟩)=(⟨0,0,2⟩ : Port) := by
    simpa only [hK0,Nat.mul_zero,Nat.add_zero] using u36
  have eu37 : u (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    simpa only [hK0,Nat.sub_zero] using u37
  have eu38 : u (at80 j ⟨38,by omega⟩)=
      (⟨0,(u (at80 j ⟨38,by omega⟩)).hi,2+(u (at80 j ⟨38,by omega⟩)).hi⟩ : Port) := by
    simpa only [hK0,Nat.sub_zero] using u38
  have ec36 : c (at80 j ⟨36,by omega⟩)=2 := by
    simpa only [hK0,Nat.mul_zero,Nat.add_zero] using c36
  have phase36 : (⟨36,by omega⟩ : Fin 80).val%4=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have phase37 : (⟨37,by omega⟩ : Fin 80).val%4=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have phase38 : (⟨38,by omega⟩ : Fin 80).val%4=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have phase39 : (⟨39,by omega⟩ : Fin 80).val%4=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have g36:=lowThirtyLinkAt _ _ _ hseventh j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at g36
  rw [eu36,ec36] at g36
  have g37:=lowThirtyLinkAt _ _ _ hseventh j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at g37
  rw [eu37] at g37
  have g38:=lowThirtyLinkAt _ _ _ hseventh j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at g38
  have g39:=lowThirtyLinkAt _ _ _ hseventh j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at g39
  have hv (i : Time) : Valid i.val (v i) :=
    (joined_rows_physical E cs v htail i).1
  obtain ⟨eu38',hu39,uc37,uc38,uc39⟩:=local_seventh_low38
    (lu38 := congrArg Port.lo eu38) (du38 := congrArg Port.delay eu38)
    (g36 := g36) (g37 := g37) (g38 := g38) (g39 := g39)
    (bv36 := (hv (at80 j ⟨36,by omega⟩)).2.1)
    (dv36 := (hv (at80 j ⟨36,by omega⟩)).2.2.1)
    (bv37 := (hv (at80 j ⟨37,by omega⟩)).2.1)
    (bv38 := (hv (at80 j ⟨38,by omega⟩)).2.1)
    (bv39 := (hv (at80 j ⟨39,by omega⟩)).2.1)
  obtain ⟨_,eb40,eu39,modes⟩ :=
    Rec0Rotation.CompactDonorLow30One38NineSixthMiddle.b_one_one38_nine_sixth_middle
      B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  rcases modes with eight | nine
  · rcases eight with ⟨_,et40,lower,ea41,ea42,ea43,ea44,et41,et42,et43⟩
    have bt41:=(hsixth (at80 j ⟨41,by omega⟩)).1.2.1
    have ht41 : (t (at80 j ⟨41,by omega⟩)).hi=1 := by omega
    have eu39' : u (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) := by
      simpa only [hu39] using eu39
    have et40' : t (at80 j ⟨40,by omega⟩)=(⟨1,1,7⟩ : Port) := by
      simpa only [hu39,Nat.add_zero] using et40
    have et41' : t (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port) := by
      simpa only [ht41] using et41
    have ea41' : a (at80 j ⟨41,by omega⟩)=15 := by
      simpa only [hu39,Nat.add_zero] using ea41
    have ea42' : a (at80 j ⟨42,by omega⟩)=11 := by
      simpa only [hu39,ht41,Nat.mul_zero,Nat.add_zero] using ea42
    have ea43' : a (at80 j ⟨43,by omega⟩)=2 := by
      simpa only [hu39,ht41,Nat.mul_zero,Nat.add_zero] using ea43
    have ea44' : a (at80 j ⟨44,by omega⟩)=4+(t (at80 j ⟨43,by omega⟩)).hi := by
      simpa only [hu39,ht41,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using ea44
    have et42' : t (at80 j ⟨42,by omega⟩)=
        (⟨1,(t (at80 j ⟨42,by omega⟩)).hi,1+(t (at80 j ⟨42,by omega⟩)).hi⟩ : Port) := by
      simpa only [hu39,ht41,Nat.mul_zero,Nat.zero_add] using et42
    have eb40' : b (at80 j ⟨40,by omega⟩)=16 := by omega
    exact ⟨eu38',eu39',et40',et41',eb40',ea41',ea42',ea43',ea44',et42',et43,
      uc37,uc38,uc39⟩
  · have hbad:=nine.1
    omega

#check @b_one_one38_nine_low39_left
#check @b_one_one38_nine_low39_low38
#print axioms b_one_one38_nine_low39_low38
#print axioms b_one_one38_nine_low39_left
end Rec0Rotation.CompactDonorNineLow39Left
