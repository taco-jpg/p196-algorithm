import CompactDonorLow30Zero38

/-! Same-chain seventh-Link readout in the zero38 branch.
The original coefficient9 cases remain until the actual local
010/110/010 obstruction removes the second alternative. -/
namespace Rec0Rotation.CompactDonorLow30Zero38Seventh
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30Zero38
open Rec0Rotation.CompactDonorBOneRightWindow
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem sixth_prefix
    (t34 t36 u32 u33 u34 u35 u36 : Port)
    (w32 w33 w34 w35 w36 w37 v37 : Nat)
    (l34 : t34.lo=0) (d34 : t34.delay=1+t34.hi)
    (l36 : t36.lo=1) (d36 : t36.delay+t36.hi=v37)
    (h32 : Step 0 (⟨0,1,9⟩ : Port) w32 w33 u32)
    (h33 : Step 1 (⟨1,1,0⟩ : Port) w33 w34 u33)
    (h34 : Step 2 t34 w34 w35 u34)
    (h35 : Step 3 (⟨0,0,0⟩ : Port) w35 w36 u35)
    (h36 : Step 0 t36 w36 w37 u36)
    (b32 : u32.hi≤1) (bd32 : u32.delay≤9)
    (b33 : u33.hi≤1) (b34 : u34.hi≤1)
    (b35 : u35.hi≤1) (b36 : u36.hi≤1) :
    t34.hi=0 ∧ t36.hi=0 ∧ (v37=3 ∨ v37=4) ∧
    w32=9 ∧ w33=9 ∧ w34=0 ∧ w35=1 ∧ w36+1=v37 ∧
    u32=(⟨0,1,9⟩ : Port) ∧ u33=(⟨1,1,0⟩ : Port) ∧
    u34.lo=0 ∧ u34.delay=u34.hi ∧
    u35.lo=0 ∧ u35.delay=0 ∧ u35.hi+3=v37 ∧ u36.lo=0 := by
  have bt34:=h34.1.2.1
  have bt36:=h36.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at h32 h33 h34 h35 h36
  have a32 : w32=9 := by omega
  have a33 : w33=9 := by omega
  have a34 : w34=0 := by omega
  have zero34 : t34.hi=0 := by omega
  have a35 : w35=1 := by omega
  have range36 : 2≤w36 ∧ w36≤3 := by omega
  have zero36 : t36.hi=0 := by omega
  have a37 : v37=w36+1 := by omega
  have p32 : u32=(⟨0,1,9⟩ : Port) :=
    lowThirtyPortEq u32 0 1 9 (by omega) (by omega) (by omega)
  have p33 : u33=(⟨1,1,0⟩ : Port) :=
    lowThirtyPortEq u33 1 1 0 (by omega) (by omega) (by omega)
  exact ⟨zero34,zero36,by omega,a32,a33,a34,a35,by omega,p32,p33,
    by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem fifth_middle_alternatives
    (r42 s38 s40 s41 s42 s43 t37 t38 t39 t40 : Port)
    (z41 z42 z43 z44 v37 v38 v39 v40 v41 : Nat)
    (ls38 : s38.lo=1) (ds38 : s38.delay=2+s38.hi)
    (ls40 : s40.lo=0) (ds40 : s40.delay+s40.hi+3=z41)
    (lr42 : r42.lo=1) (dr42 : r42.delay=5+r42.hi)
    (f41 : Step 1 (⟨0,1,0⟩ : Port) z41 z42 s41)
    (f42 : Step 2 r42 z42 z43 s42)
    (f43 : Step 3 (⟨1,1,0⟩ : Port) z43 z44 s43)
    (g37 : Step 1 (⟨0,0,0⟩ : Port) v37 v38 t37)
    (g38 : Step 2 s38 v38 v39 t38)
    (g39 : Step 3 (⟨1,0,0⟩ : Port) v39 v40 t39)
    (g40 : Step 0 s40 v40 v41 t40)
    (choice37 : v37=3 ∨ v37=4)
    (bs41 : s41.hi≤1) (bs42 : s42.hi≤1) (bs43 : s43.hi≤1)
    (bt37 : t37.hi≤1) (bt38 : t38.hi≤1)
    (bt39 : t39.hi≤1) (bt40 : t40.hi≤1) :
    (v37=3 ∧ v38=6 ∧ v39=9 ∧ v40=9 ∧
      s38.hi=0 ∧ s40.delay=9 ∧ z41=12+s40.hi ∧ r42.hi=0 ∧
      t37=(⟨0,0,0⟩ : Port) ∧ t38.lo=0 ∧ t38.delay=6+t38.hi ∧
      t39=(⟨1,0,0⟩ : Port)) ∨
    (v37=4 ∧ v38=9 ∧ v39=3 ∧ v40=8 ∧ s38.hi=1 ∧
      t37=(⟨0,1,0⟩ : Port) ∧ t38=(⟨1,1,0⟩ : Port) ∧
      t39=(⟨0,1,0⟩ : Port)) := by
  have br42:=f42.1.2.1
  have bs38:=g38.1.2.1
  have bs40:=g40.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at f41 f42 f43 g37 g38 g39 g40
  have lower41 : 9≤z41 := by omega
  have lower43 : 9≤z43 := by omega
  have upper39 : v39≤9 := by omega
  rcases choice37 with h37 | h37
  · have a38 : v38=6 := by omega
    have zero38 : s38.hi=0 := by omega
    have a39 : v39=9 := by omega
    have a40 : v40=9 := by omega
    have d40 : s40.delay=9 := by omega
    have a41 : z41=12+s40.hi := by omega
    have upper42 : z42≤7 := by omega
    have zero42 : r42.hi=0 := by omega
    have p37 : t37=(⟨0,0,0⟩ : Port) :=
      lowThirtyPortEq t37 0 0 0 (by omega) (by omega) (by omega)
    have p39 : t39=(⟨1,0,0⟩ : Port) :=
      lowThirtyPortEq t39 1 0 0 (by omega) (by omega) (by omega)
    exact Or.inl ⟨h37,a38,a39,a40,zero38,d40,a41,zero42,p37,
      by omega,by omega,p39⟩
  · have a38 : v38=9 := by omega
    have a39 : v39=2+s38.hi := by omega
    have a40 : v40=5+2*s38.hi+t39.hi := by omega
    have zero40 : s40.hi=0 := by omega
    have one38 : s38.hi=1 := by
      by_cases hz : s38.hi=0
      · have a40' : v40=6 := by omega
        have a41 : z41=9 := by omega
        have a42 : z42=9 := by omega
        have upper43 : z43≤6 := by omega
        omega
      · omega
    have a39' : v39=3 := by omega
    have range41 : 10≤z41 ∧ z41≤11 := by omega
    have upper42 : z42≤3 := by omega
    have zero42 : r42.hi=0 := by omega
    have a42 : z42=3 := by omega
    have a41 : z41=11 := by omega
    have a40' : v40=8 := by omega
    have p37 : t37=(⟨0,1,0⟩ : Port) :=
      lowThirtyPortEq t37 0 1 0 (by omega) (by omega) (by omega)
    have p38 : t38=(⟨1,1,0⟩ : Port) :=
      lowThirtyPortEq t38 1 1 0 (by omega) (by omega) (by omega)
    have p39 : t39=(⟨0,1,0⟩ : Port) :=
      lowThirtyPortEq t39 0 1 0 (by omega) (by omega) (by omega)
    exact Or.inr ⟨h37,a38,a39',a40',one38,p37,p38,p39⟩

private theorem odd_growing_odd_impossible
    (u37 u38 u39 : Port) (w37 w38 w39 w40 : Nat)
    (h37 : Step 1 (⟨0,1,0⟩ : Port) w37 w38 u37)
    (h38 : Step 2 (⟨1,1,0⟩ : Port) w38 w39 u38)
    (h39 : Step 3 (⟨0,1,0⟩ : Port) w39 w40 u39)
    (b37 : u37.hi≤1) (b38 : u38.hi≤1) (b39 : u39.hi≤1) : False := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h37 h38 h39
  have upper38 : w38≤17 := by omega
  have upper39 : w39≤8 := by omega
  omega

theorem b_one_zero38_seven_links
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
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=0) :
    s (at80 j ⟨38,by omega⟩)=(⟨1,0,2⟩ : Port) ∧
    (s (at80 j ⟨40,by omega⟩)).delay=9 ∧
    z (at80 j ⟨41,by omega⟩)=12+(s (at80 j ⟨40,by omega⟩)).hi ∧
    r (at80 j ⟨42,by omega⟩)=(⟨1,0,5⟩ : Port) ∧
    a (at80 j ⟨37,by omega⟩)=3 ∧
    a (at80 j ⟨38,by omega⟩)=6 ∧
    a (at80 j ⟨39,by omega⟩)=9 ∧
    a (at80 j ⟨40,by omega⟩)=9 ∧
    t (at80 j ⟨34,by omega⟩)=(⟨0,0,1⟩ : Port) ∧
    t (at80 j ⟨36,by omega⟩)=(⟨1,0,3⟩ : Port) ∧
    t (at80 j ⟨37,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    (t (at80 j ⟨38,by omega⟩)).lo=0 ∧
    (t (at80 j ⟨38,by omega⟩)).delay=6+(t (at80 j ⟨38,by omega⟩)).hi ∧
    t (at80 j ⟨39,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    b (at80 j ⟨32,by omega⟩)=9 ∧
    b (at80 j ⟨33,by omega⟩)=9 ∧
    b (at80 j ⟨34,by omega⟩)=0 ∧
    b (at80 j ⟨35,by omega⟩)=1 ∧
    b (at80 j ⟨36,by omega⟩)=2 ∧
    u (at80 j ⟨32,by omega⟩)=(⟨0,1,9⟩ : Port) ∧
    u (at80 j ⟨33,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (u (at80 j ⟨34,by omega⟩)).lo=0 ∧
    (u (at80 j ⟨34,by omega⟩)).delay=(u (at80 j ⟨34,by omega⟩)).hi ∧
    u (at80 j ⟨35,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    (u (at80 j ⟨36,by omega⟩)).lo=0 := by
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
  obtain ⟨q44one,_,_,_,es36,es37,ls38,ds38,es39,ls40,ds40,
      _,_,_,_,a36ten,et32,et33,lt34,dt34,et35,lt36⟩ :=
    b_one_zero38_six_links B p q r s t u x y z a b
      hfirst hsecond hthird hfourth hfifth hsixth j hB h30 h34 h36 h38
  obtain ⟨aa,bb,cc,ha,hb,hc,hp,_⟩ :=
    donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have hp44ctor:=(patched_third_first_carries B p q r x y hfirst hsecond hthird j).2.2 hB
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
  have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
    simpa only [index44] using hp44ctor
  have q44one' : (q (at80 j 44)).hi=1 := by
    simpa only [index44] using q44one
  have right:=b_one_five_links_right_window B p q r s t x y z a
    hfirst hsecond hthird hfourth hfifth j hB hp44 aa bb cc hp
  have er41 : r (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa only [index41] using right.port41
  have lr42 : (r (at80 j ⟨42,by omega⟩)).lo=1 := by
    simpa only [index42] using right.low42
  have dr42 : (r (at80 j ⟨42,by omega⟩)).delay=5+(r (at80 j ⟨42,by omega⟩)).hi := by
    simpa [index42,q44one'] using right.delay42
  have er43 : r (at80 j ⟨43,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    simpa only [index43,q44one'] using right.port43
  have phase32 : ((⟨32,by omega⟩ : Fin 80).val%4)=0 := by
    change (32 : Nat)%4=0
    decide +kernel
  have phase33 : ((⟨33,by omega⟩ : Fin 80).val%4)=1 := by
    change (33 : Nat)%4=1
    decide +kernel
  have phase34 : ((⟨34,by omega⟩ : Fin 80).val%4)=2 := by
    change (34 : Nat)%4=2
    decide +kernel
  have phase35 : ((⟨35,by omega⟩ : Fin 80).val%4)=3 := by
    change (35 : Nat)%4=3
    decide +kernel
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
  have phase42 : ((⟨42,by omega⟩ : Fin 80).val%4)=2 := by
    change (42 : Nat)%4=2
    decide +kernel
  have phase43 : ((⟨43,by omega⟩ : Fin 80).val%4)=3 := by
    change (43 : Nat)%4=3
    decide +kernel
  have f41:=lowThirtyLinkAt _ _ _ hfourth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
  simp only [phase41] at f41
  have f42:=lowThirtyLinkAt _ _ _ hfourth j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl)
  simp only [phase42] at f42
  have f43:=lowThirtyLinkAt _ _ _ hfourth j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl)
  simp only [phase43] at f43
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
  have h32:=lowThirtyLinkAt _ _ _ hsixth j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [phase32] at h32
  have h33:=lowThirtyLinkAt _ _ _ hsixth j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
  simp only [phase33] at h33
  have h34:=lowThirtyLinkAt _ _ _ hsixth j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34] at h34
  have h35:=lowThirtyLinkAt _ _ _ hsixth j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35] at h35
  have h36:=lowThirtyLinkAt _ _ _ hsixth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at h36
  have h37:=lowThirtyLinkAt _ _ _ hsixth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at h37
  have h38:=lowThirtyLinkAt _ _ _ hsixth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at h38
  have h39:=lowThirtyLinkAt _ _ _ hsixth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at h39
  have dt36 : (t (at80 j ⟨36,by omega⟩)).delay+
      (t (at80 j ⟨36,by omega⟩)).hi=a (at80 j ⟨37,by omega⟩) := by
    have gg:=g36
    have bt:=(ht (at80 j ⟨36,by omega⟩)).2.1
    rw [es36,a36ten] at gg
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at gg
    omega
  rw [et32] at h32
  rw [et33] at h33
  rw [et35] at h35
  obtain ⟨zeroT34,zeroT36,choice37,b32nine,b33nine,b34zero,b35one,b36relation,
      eu32,eu33,lu34,du34,lu35,du35,u35relation,lu36⟩ :=
    sixth_prefix (l34 := lt34) (d34 := dt34) (l36 := lt36) (d36 := dt36)
      (h32 := h32) (h33 := h33) (h34 := h34) (h35 := h35) (h36 := h36)
      (b32 := (hu (at80 j ⟨32,by omega⟩)).2.1)
      (bd32 := (hu (at80 j ⟨32,by omega⟩)).2.2.1)
      (b33 := (hu (at80 j ⟨33,by omega⟩)).2.1)
      (b34 := (hu (at80 j ⟨34,by omega⟩)).2.1)
      (b35 := (hu (at80 j ⟨35,by omega⟩)).2.1)
      (b36 := (hu (at80 j ⟨36,by omega⟩)).2.1)
  rw [er41] at f41
  rw [er43] at f43
  rw [es37] at g37
  rw [es39] at g39
  have alternatives:=fifth_middle_alternatives
    (ls38 := ls38) (ds38 := ds38) (ls40 := ls40) (ds40 := ds40)
    (lr42 := lr42) (dr42 := dr42)
    (f41 := f41) (f42 := f42) (f43 := f43)
    (g37 := g37) (g38 := g38) (g39 := g39) (g40 := g40) (choice37 := choice37)
    (bs41 := (hs (at80 j ⟨41,by omega⟩)).2.1)
    (bs42 := (hs (at80 j ⟨42,by omega⟩)).2.1)
    (bs43 := (hs (at80 j ⟨43,by omega⟩)).2.1)
    (bt37 := (ht (at80 j ⟨37,by omega⟩)).2.1)
    (bt38 := (ht (at80 j ⟨38,by omega⟩)).2.1)
    (bt39 := (ht (at80 j ⟨39,by omega⟩)).2.1)
    (bt40 := (ht (at80 j ⟨40,by omega⟩)).2.1)
  have good :
      a (at80 j ⟨37,by omega⟩)=3 ∧
      a (at80 j ⟨38,by omega⟩)=6 ∧
      a (at80 j ⟨39,by omega⟩)=9 ∧
      a (at80 j ⟨40,by omega⟩)=9 ∧
      (s (at80 j ⟨38,by omega⟩)).hi=0 ∧
      (s (at80 j ⟨40,by omega⟩)).delay=9 ∧
      z (at80 j ⟨41,by omega⟩)=12+(s (at80 j ⟨40,by omega⟩)).hi ∧
      (r (at80 j ⟨42,by omega⟩)).hi=0 ∧
      t (at80 j ⟨37,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
      (t (at80 j ⟨38,by omega⟩)).lo=0 ∧
      (t (at80 j ⟨38,by omega⟩)).delay=6+(t (at80 j ⟨38,by omega⟩)).hi ∧
      t (at80 j ⟨39,by omega⟩)=(⟨1,0,0⟩ : Port) := by
    rcases alternatives with good | bad
    · exact good
    · exfalso
      rcases bad with ⟨_,_,_,_,_,ep37,ep38,ep39⟩
      rw [ep37] at h37
      rw [ep38] at h38
      rw [ep39] at h39
      exact odd_growing_odd_impossible (h37 := h37) (h38 := h38) (h39 := h39)
        (b37 := (hu (at80 j ⟨37,by omega⟩)).2.1)
        (b38 := (hu (at80 j ⟨38,by omega⟩)).2.1)
        (b39 := (hu (at80 j ⟨39,by omega⟩)).2.1)
  rcases good with ⟨a37three,a38six,a39nine,a40nine,zeroS38,ds40nine,
    z41relation,zeroR42,et37,lt38,dt38,et39⟩
  have es38final : s (at80 j ⟨38,by omega⟩)=(⟨1,0,2⟩ : Port) :=
    lowThirtyPortEq _ 1 0 2 ls38 zeroS38 (by omega)
  have er42final : r (at80 j ⟨42,by omega⟩)=(⟨1,0,5⟩ : Port) :=
    lowThirtyPortEq _ 1 0 5 lr42 zeroR42 (by omega)
  have et34final : t (at80 j ⟨34,by omega⟩)=(⟨0,0,1⟩ : Port) :=
    lowThirtyPortEq _ 0 0 1 lt34 zeroT34 (by omega)
  have et36final : t (at80 j ⟨36,by omega⟩)=(⟨1,0,3⟩ : Port) :=
    lowThirtyPortEq _ 1 0 3 lt36 zeroT36 (by omega)
  have b36two : b (at80 j ⟨36,by omega⟩)=2 := by omega
  have eu35 : u (at80 j ⟨35,by omega⟩)=(⟨0,0,0⟩ : Port) :=
    lowThirtyPortEq _ 0 0 0 lu35 (by omega) du35
  exact ⟨es38final,ds40nine,z41relation,er42final,
    a37three,a38six,a39nine,a40nine,et34final,et36final,et37,lt38,dt38,et39,
    b32nine,b33nine,b34zero,b35one,b36two,eu32,eu33,lu34,du34,eu35,lu36⟩

#print axioms b_one_zero38_seven_links
end Rec0Rotation.CompactDonorLow30Zero38Seventh
