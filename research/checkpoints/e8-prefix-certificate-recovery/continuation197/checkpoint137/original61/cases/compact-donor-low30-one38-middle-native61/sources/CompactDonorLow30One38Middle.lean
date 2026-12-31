import CompactDonorLow30One38

/-! Further actual middle restrictions on the complementary C=1 branch.
The high at the fourth target's38 is excluded by the SAME sixth Link.
The local fifth-column classification has four alternatives. The SAME
sixth Link excludes its coefficient7 case, leaving three full-port modes.
No full cap exclusion or canonical choice is asserted. -/
namespace Rec0Rotation.CompactDonorLow30One38Middle
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorBOneRightWindow
open Rec0Rotation.CompactDonorLow30One38
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_high_middle
    (s40 t36 t37 t38 t39 t40 : Port)
    (a37 a38 a39 a40 a41 : Nat)
    (ls40 : s40.lo=0) (ds40 : 8≤s40.delay+s40.hi)
    (g36 : Step 0 (⟨1,0,5⟩ : Port) 4 a37 t36)
    (g37 : Step 1 (⟨1,1,0⟩ : Port) a37 a38 t37)
    (g38 : Step 2 (⟨0,1,3⟩ : Port) a38 a39 t38)
    (g39 : Step 3 (⟨1,0,0⟩ : Port) a39 a40 t39)
    (g40 : Step 0 s40 a40 a41 t40)
    (b36 : t36.hi≤1) (d36 : t36.delay≤9)
    (b37 : t37.hi≤1) (b38 : t38.hi≤1)
    (b39 : t39.hi≤1) (b40 : t40.hi≤1) :
    t36=(⟨0,1,9⟩ : Port) ∧ t37=(⟨1,1,0⟩ : Port) ∧
    t38.lo=1 ∧ t38.delay=t38.hi ∧ t39=(⟨0,1,0⟩ : Port) := by
  have bs40:=g40.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g36 g37 g38 g39 g40
  have upper37 : a37≤14 := by omega
  have lower38 : 9≤a38 := by omega
  have upper39 : a39≤9 := by omega
  have eq38 : a38=10 := by omega
  have eq37 : a37=14 := by omega
  have eq39 : a39=3 := by omega
  have eq40 : a40=8 := by omega
  have p36 : t36=(⟨0,1,9⟩ : Port) :=
    lowThirtyPortEq t36 0 1 9 (by omega) (by omega) (by omega)
  have p37 : t37=(⟨1,1,0⟩ : Port) :=
    lowThirtyPortEq t37 1 1 0 (by omega) (by omega) (by omega)
  have p39 : t39=(⟨0,1,0⟩ : Port) :=
    lowThirtyPortEq t39 0 1 0 (by omega) (by omega) (by omega)
  exact ⟨p36,p37,by omega,by omega,p39⟩

private theorem local_high_no_next
    (t38 u36 u37 u38 u39 : Port) (b36 b37 b38 b39 b40 : Nat)
    (lt38 : t38.lo=1) (dt38 : t38.delay=t38.hi)
    (k36 : Step 0 (⟨0,1,9⟩ : Port) b36 b37 u36)
    (k37 : Step 1 (⟨1,1,0⟩ : Port) b37 b38 u37)
    (k38 : Step 2 t38 b38 b39 u38)
    (k39 : Step 3 (⟨0,1,0⟩ : Port) b39 b40 u39)
    (v36 : u36.hi≤1) (d36 : u36.delay≤9)
    (v37 : u37.hi≤1) (v38 : u38.hi≤1) (v39 : u39.hi≤1) : False := by
  have bt38:=k38.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at k36 k37 k38 k39
  have eq36 : b36=9 := by omega
  have upper37 : b37≤9 := by omega
  have eq37 : b37=9 := by omega
  have eq38 : b38=0 := by omega
  have zero38 : t38.hi=0 := by omega
  have eq39 : b39=1 := by omega
  omega

private theorem local_low_middle
    (s40 t36 t37 t38 t39 t40 : Port)
    (a37 a38 a39 a40 a41 : Nat)
    (ls40 : s40.lo=0) (ds40 : 8≤s40.delay+s40.hi)
    (g36 : Step 0 (⟨1,0,5⟩ : Port) 4 a37 t36)
    (g37 : Step 1 (⟨1,1,0⟩ : Port) a37 a38 t37)
    (g38 : Step 2 (⟨0,0,2⟩ : Port) a38 a39 t38)
    (g39 : Step 3 (⟨1,0,0⟩ : Port) a39 a40 t39)
    (g40 : Step 0 s40 a40 a41 t40)
    (b36 : t36.hi≤1) (d36 : t36.delay≤9)
    (b37 : t37.hi≤1) (b38 : t38.hi≤1)
    (b39 : t39.hi≤1) (b40 : t40.hi≤1) :
    t38.lo=0 ∧ t38.delay=a38+t38.hi ∧
    ((a37=10 ∧ a38=1 ∧ a39=3 ∧ a40=8 ∧
      s40=(⟨0,0,8⟩ : Port) ∧ t37=(⟨1,0,0⟩ : Port) ∧
      t39=(⟨0,1,0⟩ : Port)) ∨
    (a37=10 ∧ a38=2 ∧ a39=4 ∧ a40=9 ∧
      (s40).delay=9 ∧ t37=(⟨1,1,0⟩ : Port) ∧
      t39=(⟨0,0,0⟩ : Port)) ∨
    (a37=12 ∧ a38=6 ∧ a39=8 ∧
      a40=17+(t39).hi ∧
      s40=(⟨0,1,7+(t39).hi⟩ : Port) ∧
      t37=(⟨1,1,0⟩ : Port) ∧
      (t39).lo=0 ∧ (t39).delay=0) ∨
    (a37=13 ∧ a38=7 ∧ a39=9 ∧ a40=9 ∧
      (s40).delay=9 ∧ t37=(⟨1,0,0⟩ : Port) ∧
      t39=(⟨1,0,0⟩ : Port))) := by
  have bs40:=g40.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g36 g37 g38 g39 g40
  have range37 : 9≤a37 ∧ a37≤14 := by omega
  have eq39 : a39=a38+2 := by omega
  have upper38 : a38≤7 := by omega
  have choices : a38=1 ∨ a38=2 ∨ a38=6 ∨ a38=7 := by omega
  refine ⟨by omega,by omega,?_⟩
  rcases choices with h | h | h | h
  · have p40 : s40=(⟨0,0,8⟩ : Port) :=
      lowThirtyPortEq s40 0 0 8 ls40 (by omega) (by omega)
    have p37 : t37=(⟨1,0,0⟩ : Port) :=
      lowThirtyPortEq t37 1 0 0 (by omega) (by omega) (by omega)
    have p39 : t39=(⟨0,1,0⟩ : Port) :=
      lowThirtyPortEq t39 0 1 0 (by omega) (by omega) (by omega)
    exact Or.inl ⟨by omega,by omega,by omega,by omega,p40,p37,p39⟩
  · have p37 : t37=(⟨1,1,0⟩ : Port) :=
      lowThirtyPortEq t37 1 1 0 (by omega) (by omega) (by omega)
    have p39 : t39=(⟨0,0,0⟩ : Port) :=
      lowThirtyPortEq t39 0 0 0 (by omega) (by omega) (by omega)
    exact Or.inr (Or.inl ⟨by omega,h,by omega,by omega,by omega,p37,p39⟩)
  · have p40 : s40=(⟨0,1,7+t39.hi⟩ : Port) :=
      lowThirtyPortEq s40 0 1 (7+t39.hi) ls40 (by omega) (by omega)
    have p37 : t37=(⟨1,1,0⟩ : Port) :=
      lowThirtyPortEq t37 1 1 0 (by omega) (by omega) (by omega)
    exact Or.inr (Or.inr (Or.inl
      ⟨by omega,h,by omega,by omega,p40,p37,by omega,by omega⟩))
  · have p37 : t37=(⟨1,0,0⟩ : Port) :=
      lowThirtyPortEq t37 1 0 0 (by omega) (by omega) (by omega)
    have p39 : t39=(⟨1,0,0⟩ : Port) :=
      lowThirtyPortEq t39 1 0 0 (by omega) (by omega) (by omega)
    exact Or.inr (Or.inr (Or.inr
      ⟨by omega,h,by omega,by omega,by omega,p37,p39⟩))

private theorem local_coefficient7_no_next
    (t36 t38 u36 u37 u38 u39 : Port) (b36 b37 b38 b39 b40 : Nat)
    (lt36 : t36.lo=0) (dt36 : t36.delay+t36.hi=9)
    (lt38 : t38.lo=0) (dt38 : t38.delay=7+t38.hi)
    (k36 : Step 0 t36 b36 b37 u36)
    (k37 : Step 1 (⟨1,0,0⟩ : Port) b37 b38 u37)
    (k38 : Step 2 t38 b38 b39 u38)
    (k39 : Step 3 (⟨1,0,0⟩ : Port) b39 b40 u39)
    (v36 : u36.hi≤1) (v37 : u37.hi≤1)
    (v38 : u38.hi≤1) (v39 : u39.hi≤1) : False := by
  have bt36:=k36.1.2.1
  have bt38:=k38.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at k36 k37 k38 k39
  have eq36 : b36=9+9*t36.hi := by omega
  have range37 : 8≤b37 ∧ b37≤9 := by omega
  have choices38 : b38=9 ∨ 17≤b38 := by omega
  have lower39 : 15≤b39 := by omega
  omega

theorem b_one_one38_middle_modes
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
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=1) :
    s (at80 j ⟨38,by omega⟩)=(⟨0,0,2⟩ : Port) ∧
    (t (at80 j ⟨38,by omega⟩)).lo=0 ∧
    (t (at80 j ⟨38,by omega⟩)).delay=a (at80 j ⟨38,by omega⟩)+(t (at80 j ⟨38,by omega⟩)).hi ∧
    ((a (at80 j ⟨37,by omega⟩)=10 ∧ a (at80 j ⟨38,by omega⟩)=1 ∧ a (at80 j ⟨39,by omega⟩)=3 ∧ a (at80 j ⟨40,by omega⟩)=8 ∧
      s (at80 j ⟨40,by omega⟩)=(⟨0,0,8⟩ : Port) ∧ t (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
      t (at80 j ⟨39,by omega⟩)=(⟨0,1,0⟩ : Port)) ∨
    (a (at80 j ⟨37,by omega⟩)=10 ∧ a (at80 j ⟨38,by omega⟩)=2 ∧ a (at80 j ⟨39,by omega⟩)=4 ∧ a (at80 j ⟨40,by omega⟩)=9 ∧
      (s (at80 j ⟨40,by omega⟩)).delay=9 ∧ t (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
      t (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port)) ∨
    (a (at80 j ⟨37,by omega⟩)=12 ∧ a (at80 j ⟨38,by omega⟩)=6 ∧ a (at80 j ⟨39,by omega⟩)=8 ∧
      a (at80 j ⟨40,by omega⟩)=17+(t (at80 j ⟨39,by omega⟩)).hi ∧
      s (at80 j ⟨40,by omega⟩)=(⟨0,1,7+(t (at80 j ⟨39,by omega⟩)).hi⟩ : Port) ∧
      t (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
      (t (at80 j ⟨39,by omega⟩)).lo=0 ∧ (t (at80 j ⟨39,by omega⟩)).delay=0)) := by
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
  obtain ⟨zeroE,er38,er40,es34,es36,es37,ls38,ds38,es39,ls40,ds40,
      z37eq,z38eq,z39eq,z40eq,a32eq,a33eq,a34eq,a35eq,a36eq,
      lt32,dt32,pt33,pt34,pt35,lt36,dt36⟩ :=
    b_one_one38_seven_links B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  obtain ⟨aa,bb,cc,ha,hb,hc,hp,hw⟩ :=
    donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have hp44ctor:=(patched_third_first_carries B p q r x y
    hfirst hsecond hthird j).2.2 hB
  have index41 : (⟨41,by omega⟩ : Fin 80)=(41 : Fin 80) := by
    apply Fin.ext
    change (41 : Nat)=(41 : Fin 80).val
    decide +kernel
  have index44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat)=(44 : Fin 80).val
    decide +kernel
  have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
    simpa only [index44] using hp44ctor
  have right:=b_one_five_links_right_window B p q r s t x y z a
    hfirst hsecond hthird hfourth hfifth j hB hp44 aa bb cc hp
  have er41 : r (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa only [index41] using right.port41
  have phase36 : ((⟨36,by omega⟩ : Fin 80).val%4)=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have phase37 : ((⟨37,by omega⟩ : Fin 80).val%4)=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have phase38 : ((⟨38,by omega⟩ : Fin 80).val%4)=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have phase39 : ((⟨39,by omega⟩ : Fin 80).val%4)=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have phase40 : ((⟨40,by omega⟩ : Fin 80).val%4)=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have phase41 : ((⟨41,by omega⟩ : Fin 80).val%4)=1 := by
    change (41 : Nat)%4=1
    decide +kernel
  have f41:=lowThirtyLinkAt _ _ _ hfourth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
  simp only [phase41] at f41
  rw [er41] at f41
  have lower41 : 9≤z (at80 j ⟨41,by omega⟩) := by
    have b41:=(hs (at80 j ⟨41,by omega⟩)).2.1
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f41
    omega
  have lower40 : 8≤(s (at80 j ⟨40,by omega⟩)).delay+(s (at80 j ⟨40,by omega⟩)).hi := by omega
  have g36:=lowThirtyLinkAt _ _ _ hfifth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at g36
  have g37:=lowThirtyLinkAt _ _ _ hfifth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at g37
  have g38:=lowThirtyLinkAt _ _ _ hfifth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at g38
  have g39:=lowThirtyLinkAt _ _ _ hfifth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at g39
  have g40:=lowThirtyLinkAt _ _ _ hfifth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
  simp only [phase40] at g40
  have k36:=lowThirtyLinkAt _ _ _ hsixth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at k36
  have k37:=lowThirtyLinkAt _ _ _ hsixth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at k37
  have k38:=lowThirtyLinkAt _ _ _ hsixth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at k38
  have k39:=lowThirtyLinkAt _ _ _ hsixth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at k39
  rw [es36,a36eq] at g36
  rw [es37] at g37
  rw [es39] at g39
  have zero38 : (s (at80 j ⟨38,by omega⟩)).hi=0 := by
    by_cases hzero : (s (at80 j ⟨38,by omega⟩)).hi=0
    · exact hzero
    · exfalso
      have bs38:=(hs (at80 j ⟨38,by omega⟩)).2.1
      have hone : (s (at80 j ⟨38,by omega⟩)).hi=1 := by omega
      have es38 : s (at80 j ⟨38,by omega⟩)=(⟨0,1,3⟩ : Port) :=
        lowThirtyPortEq _ 0 1 3 ls38 hone (by omega)
      have gg38:=g38
      rw [es38] at gg38
      obtain ⟨pt36',pt37',lt38',dt38',pt39'⟩ :=
        local_high_middle (ls40 := ls40) (ds40 := lower40)
          (g36 := g36) (g37 := g37) (g38 := gg38) (g39 := g39) (g40 := g40)
          (b36 := (ht (at80 j ⟨36,by omega⟩)).2.1)
          (d36 := (ht (at80 j ⟨36,by omega⟩)).2.2.1)
          (b37 := (ht (at80 j ⟨37,by omega⟩)).2.1)
          (b38 := (ht (at80 j ⟨38,by omega⟩)).2.1)
          (b39 := (ht (at80 j ⟨39,by omega⟩)).2.1)
          (b40 := (ht (at80 j ⟨40,by omega⟩)).2.1)
      have kk36:=k36
      have kk37:=k37
      have kk39:=k39
      rw [pt36'] at kk36
      rw [pt37'] at kk37
      rw [pt39'] at kk39
      exact local_high_no_next (lt38 := lt38') (dt38 := dt38')
        (k36 := kk36) (k37 := kk37) (k38 := k38) (k39 := kk39)
        (v36 := (hu (at80 j ⟨36,by omega⟩)).2.1)
        (d36 := (hu (at80 j ⟨36,by omega⟩)).2.2.1)
        (v37 := (hu (at80 j ⟨37,by omega⟩)).2.1)
        (v38 := (hu (at80 j ⟨38,by omega⟩)).2.1)
        (v39 := (hu (at80 j ⟨39,by omega⟩)).2.1)
  have es38 : s (at80 j ⟨38,by omega⟩)=(⟨0,0,2⟩ : Port) :=
    lowThirtyPortEq _ 0 0 2 ls38 zero38 (by omega)
  rw [es38] at g38
  obtain ⟨lt38',dt38',modes⟩ :=
    local_low_middle (ls40 := ls40) (ds40 := lower40)
      (g36 := g36) (g37 := g37) (g38 := g38) (g39 := g39) (g40 := g40)
      (b36 := (ht (at80 j ⟨36,by omega⟩)).2.1)
      (d36 := (ht (at80 j ⟨36,by omega⟩)).2.2.1)
      (b37 := (ht (at80 j ⟨37,by omega⟩)).2.1)
      (b38 := (ht (at80 j ⟨38,by omega⟩)).2.1)
      (b39 := (ht (at80 j ⟨39,by omega⟩)).2.1)
      (b40 := (ht (at80 j ⟨40,by omega⟩)).2.1)
  refine ⟨es38,lt38',dt38',?_⟩
  rcases modes with m1 | m2 | m3 | m4
  · exact Or.inl m1
  · exact Or.inr (Or.inl m2)
  · exact Or.inr (Or.inr m3)
  · rcases m4 with ⟨a37mode,a38mode,_,_,_,pt37',pt39'⟩
    exfalso
    have kk37:=k37
    have kk39:=k39
    rw [pt37'] at kk37
    rw [pt39'] at kk39
    exact local_coefficient7_no_next (lt36 := lt36) (dt36 := by omega)
      (lt38 := lt38') (dt38 := by omega)
      (k36 := k36) (k37 := kk37) (k38 := k38) (k39 := kk39)
      (v36 := (hu (at80 j ⟨36,by omega⟩)).2.1)
      (v37 := (hu (at80 j ⟨37,by omega⟩)).2.1)
      (v38 := (hu (at80 j ⟨38,by omega⟩)).2.1)
      (v39 := (hu (at80 j ⟨39,by omega⟩)).2.1)

#print axioms b_one_one38_middle_modes
end Rec0Rotation.CompactDonorLow30One38Middle
