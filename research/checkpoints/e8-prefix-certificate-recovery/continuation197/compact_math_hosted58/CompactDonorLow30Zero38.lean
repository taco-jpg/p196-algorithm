import CompactDonorLow30RightJoin
import Lean.PrivateName

/-! Actual fifth-Link restrictions in the low-H30, zero38 branch.
The sixth supplied Link supplies validity of the same fifth target.
No carry field is canonically replaced. -/
namespace Rec0Rotation.CompactDonorLow30Zero38
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30Middle
open Rec0Rotation.CompactDonorLow30RightJoin
open Rec0Rotation.CompactDonorBOneRightWindow
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "lowZeroThirdRightBits" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorLow30RightJoin
    `Rec0Rotation.CompactDonorLow30RightJoin.third_right_bits))

private theorem fifth_prefix_bounds
    (s34 t32 t33 t34 t35 : Port) (v32 v33 v34 v35 v36 : Nat)
    (l34 : s34.lo=1) (d34 : s34.delay=3+s34.hi)
    (g32 : Step 0 (⟨0,0,0⟩ : Port) v32 v33 t32)
    (g33 : Step 1 (⟨0,1,0⟩ : Port) v33 v34 t33)
    (g34 : Step 2 s34 v34 v35 t34)
    (g35 : Step 3 (⟨0,0,0⟩ : Port) v35 v36 t35)
    (b32 : t32.hi≤1) (d32 : t32.delay≤9)
    (b33 : t33.hi≤1) (b34 : t34.hi≤1) (b35 : t35.hi≤1) :
    6≤v36 ∧ v36≤11 ∧ (s34.hi=1 → v36≤9) := by
  have bs:=g34.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g32 g33 g34 g35
  have x32 : v32=0 := by omega
  have u33 : v33≤10 := by omega
  have alt34 : v34=9 ∨ v34≤1 := by omega
  have b35' : 3≤v35 ∧ v35≤5 := by omega
  have one35 : s34.hi=1 → v35=4 := by omega
  exact ⟨by omega,by omega,by intro h; have hx:=one35 h; omega⟩

private theorem zero38_right_candidates
    (E : Nat) (hE : E≤1)
    (r38 r40 s36 s37 s38 s39 s40 s41 t36 : Port)
    (z37 z38 z39 z40 z41 z42 v36 v37 : Nat)
    (lr38 : r38.lo=1) (dr38 : r38.delay=7+r38.hi)
    (lr40 : r40.lo=0) (dr40 : r40.delay+r40.hi=1+2*E)
    (f36 : Step 0 (⟨1,1,5⟩ : Port) 14 z37 s36)
    (f37 : Step 1 (⟨0,0,0⟩ : Port) z37 z38 s37)
    (f38 : Step 2 r38 z38 z39 s38)
    (f39 : Step 3 (⟨1,1,0⟩ : Port) z39 z40 s39)
    (f40 : Step 0 r40 z40 z41 s40)
    (f41 : Step 1 (⟨0,1,0⟩ : Port) z41 z42 s41)
    (g36 : Step 0 s36 v36 v37 t36)
    (lower36 : 6≤v36) (upper36 : v36≤11)
    (b36 : s36.hi≤1) (b37 : s37.hi≤1) (b38 : s38.hi≤1)
    (b39 : s39.hi≤1) (b40 : s40.hi≤1) (b41 : s41.hi≤1)
    (bt36 : t36.hi≤1) :
    r38.hi=1 ∧ E+r40.hi≤1 ∧
    s36=(⟨1,1,E+2*r40.hi⟩ : Port) ∧
    s37=(⟨0,1-E,0⟩ : Port) ∧
    s38.lo=1 ∧ s38.delay=1+E+4*r40.hi+s38.hi ∧
    s39=(⟨1,r40.hi,0⟩ : Port) ∧
    s40.lo=r40.hi ∧ s40.delay+s40.hi+1+2*E=z41+r40.hi ∧
    9≤z41 ∧ v36=9+E+2*r40.hi := by
  have br38:=f38.1.2.1
  have br40:=f40.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at f36 f37 f38 f39 f40 f41 g36
  have a40 : z40=1+2*E+9*r40.hi := by omega
  have a39 : z39=10+E+4*r40.hi := by omega
  have a38 : z38=2+E+4*r40.hi+9*r38.hi := by omega
  have range37 : 5≤z37 ∧ z37≤9 := by omega
  have one36 : s36.hi=1 := by omega
  have a36 : v36=z37+4 := by omega
  have top37 : z37≤7 := by omega
  have one38 : r38.hi=1 := by omega
  have a37 : z37=5+E+2*r40.hi := by omega
  have sum : E+r40.hi≤1 := by omega
  have p36 : s36=(⟨1,1,E+2*r40.hi⟩ : Port) :=
    lowThirtyPortEq s36 1 1 (E+2*r40.hi) (by omega) one36 (by omega)
  have p37 : s37=(⟨0,1-E,0⟩ : Port) :=
    lowThirtyPortEq s37 0 (1-E) 0 (by omega) (by omega) (by omega)
  have p39 : s39=(⟨1,r40.hi,0⟩ : Port) :=
    lowThirtyPortEq s39 1 r40.hi 0 (by omega) (by omega) (by omega)
  exact ⟨one38,sum,p36,p37,by omega,by omega,p39,
    by omega,by omega,by omega,by omega⟩

private theorem zero_zero_right_impossible
    (s38 s40 t36 t37 t38 t39 t40 : Port)
    (v37 v38 v39 v40 v41 : Nat)
    (l38 : s38.lo=1) (d38 : s38.delay=1+s38.hi)
    (l40 : s40.lo=0) (d40 : 8≤s40.delay+s40.hi)
    (g36 : Step 0 (⟨1,1,0⟩ : Port) 9 v37 t36)
    (g37 : Step 1 (⟨0,1,0⟩ : Port) v37 v38 t37)
    (g38 : Step 2 s38 v38 v39 t38)
    (g39 : Step 3 (⟨1,0,0⟩ : Port) v39 v40 t39)
    (g40 : Step 0 s40 v40 v41 t40)
    (b36 : t36.hi≤1) (d36 : t36.delay≤9)
    (b37 : t37.hi≤1) (b38 : t38.hi≤1)
    (b39 : t39.hi≤1) (b40 : t40.hi≤1) : False := by
  have bs38:=g38.1.2.1
  have bs40:=g40.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g36 g37 g38 g39 g40
  have u37 : v37≤9 := by omega
  have a37 : v37=9 := by omega
  have a38 : v38=9 := by omega
  have a39 : v39=1+s38.hi := by omega
  have u40 : v40≤6 := by omega
  have h40 : s40.hi=0 := by omega
  omega

private theorem zero_one_right_impossible
    (s38 s40 t36 t37 t38 t39 t40 : Port)
    (v37 v38 v39 v40 v41 : Nat)
    (l38 : s38.lo=1) (d38 : s38.delay=5+s38.hi)
    (l40 : s40.lo=1) (d40 : 9≤s40.delay+s40.hi)
    (g36 : Step 0 (⟨1,1,2⟩ : Port) 11 v37 t36)
    (g37 : Step 1 (⟨0,1,0⟩ : Port) v37 v38 t37)
    (g38 : Step 2 s38 v38 v39 t38)
    (g39 : Step 3 (⟨1,1,0⟩ : Port) v39 v40 t39)
    (g40 : Step 0 s40 v40 v41 t40)
    (b36 : t36.hi≤1) (d36 : t36.delay≤9)
    (b37 : t37.hi≤1) (b38 : t38.hi≤1)
    (b39 : t39.hi≤1) (b40 : t40.hi≤1) : False := by
  have bs38:=g38.1.2.1
  have bs40:=g40.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g36 g37 g38 g39 g40
  have u37 : v37≤11 := by omega
  have alt38 : v38=9 ∨ v38≤3 := by omega
  have l39 : 9≤v39 := by omega
  have a38 : v38=3 := by omega
  have h38 : s38.hi=0 := by omega
  have a39 : v39=9 := by omega
  have a40 : v40=0 := by omega
  omega

private theorem fifth_prefix_readout
    (t32 t33 t34 t35 : Port) (v32 v33 v34 v35 : Nat)
    (g32 : Step 0 (⟨0,0,0⟩ : Port) v32 v33 t32)
    (g33 : Step 1 (⟨0,1,0⟩ : Port) v33 v34 t33)
    (g34 : Step 2 (⟨1,0,3⟩ : Port) v34 v35 t34)
    (g35 : Step 3 (⟨0,0,0⟩ : Port) v35 10 t35)
    (b32 : t32.hi≤1) (d32 : t32.delay≤9)
    (b33 : t33.hi≤1) (b34 : t34.hi≤1) (b35 : t35.hi≤1) :
    v32=0 ∧ v33=10 ∧ v34=1 ∧ v35=5 ∧
    t32=(⟨0,1,9⟩ : Port) ∧ t33=(⟨1,1,0⟩ : Port) ∧
    t34.lo=0 ∧ t34.delay=1+t34.hi ∧ t35=(⟨0,0,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g32 g33 g34 g35
  have a32 : v32=0 := by omega
  have a35 : v35=5 := by omega
  have a34 : v34=1 := by omega
  have a33 : v33=10 := by omega
  have p32 : t32=(⟨0,1,9⟩ : Port) :=
    lowThirtyPortEq t32 0 1 9 (by omega) (by omega) (by omega)
  have p33 : t33=(⟨1,1,0⟩ : Port) :=
    lowThirtyPortEq t33 1 1 0 (by omega) (by omega) (by omega)
  have p35 : t35=(⟨0,0,0⟩ : Port) :=
    lowThirtyPortEq t35 0 0 0 (by omega) (by omega) (by omega)
  exact ⟨a32,a33,a34,a35,p32,p33,by omega,by omega,p35⟩

theorem b_one_zero38_six_links
    (B : Branches) (p q r s t u : Profile) (x y z v w : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s v t) (hsixth : Link t w u)
    (j : Epoch) (hB : B j=1)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0)
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=0) :
    (q (at80 j ⟨44,by omega⟩)).hi=1 ∧
    r (at80 j ⟨38,by omega⟩)=(⟨1,1,8⟩ : Port) ∧
    r (at80 j ⟨40,by omega⟩)=(⟨0,0,3⟩ : Port) ∧
    s (at80 j ⟨34,by omega⟩)=(⟨1,0,3⟩ : Port) ∧
    s (at80 j ⟨36,by omega⟩)=(⟨1,1,1⟩ : Port) ∧
    s (at80 j ⟨37,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    (s (at80 j ⟨38,by omega⟩)).lo=1 ∧
    (s (at80 j ⟨38,by omega⟩)).delay=2+(s (at80 j ⟨38,by omega⟩)).hi ∧
    s (at80 j ⟨39,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    (s (at80 j ⟨40,by omega⟩)).lo=0 ∧
    (s (at80 j ⟨40,by omega⟩)).delay+(s (at80 j ⟨40,by omega⟩)).hi+3=
      z (at80 j ⟨41,by omega⟩) ∧
    v (at80 j ⟨32,by omega⟩)=0 ∧
    v (at80 j ⟨33,by omega⟩)=10 ∧
    v (at80 j ⟨34,by omega⟩)=1 ∧
    v (at80 j ⟨35,by omega⟩)=5 ∧
    v (at80 j ⟨36,by omega⟩)=10 ∧
    t (at80 j ⟨32,by omega⟩)=(⟨0,1,9⟩ : Port) ∧
    t (at80 j ⟨33,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    (t (at80 j ⟨34,by omega⟩)).lo=0 ∧
    (t (at80 j ⟨34,by omega⟩)).delay=1+(t (at80 j ⟨34,by omega⟩)).hi ∧
    t (at80 j ⟨35,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
    (t (at80 j ⟨36,by omega⟩)).lo=1 := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have ht : ∀ i : Time, Valid i.val (t i) := fun i => (hsixth i).1
  obtain ⟨kc,q38k,er34,er36,hz32,hz33,hz34,hz35,hz36,es32,es33,ls34,ds34,es35,ls36⟩ :=
    b_one_zero_zero_fourth_data B p q r s t x y z v
      hfirst hsecond hthird hfourth hfifth j hB h30 h34 h36
  have kOne : (q (at80 j ⟨34,by omega⟩)).hi=1 := by omega
  have q38One : (q (at80 j ⟨38,by omega⟩)).hi=1 := by omega
  have er36' : r (at80 j ⟨36,by omega⟩)=(⟨1,1,5⟩ : Port) := by
    simpa [h38] using er36
  have hz36' : z (at80 j ⟨36,by omega⟩)=14 := by simpa [h38] using hz36
  have es32' : s (at80 j ⟨32,by omega⟩)=(⟨0,0,0⟩ : Port) := by
    simpa [h38] using es32
  have es33' : s (at80 j ⟨33,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa [h38] using es33
  have ls34' : (s (at80 j ⟨34,by omega⟩)).lo=1 := by simpa [h38] using ls34
  have ds34' : (s (at80 j ⟨34,by omega⟩)).delay=3+(s (at80 j ⟨34,by omega⟩)).hi := by
    simpa [h38] using ds34
  have es35' : s (at80 j ⟨35,by omega⟩)=(⟨0,0,0⟩ : Port) := by
    simpa [h38] using es35
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,exit36,_⟩ :=
    zero_zero_middle B p q r s x y z hfirst hsecond hthird hfourth hs j h30 h34 h36
  have exit36' : (r (at80 j ⟨36,by omega⟩)).delay+
      (r (at80 j ⟨36,by omega⟩)).hi+2=y (at80 j ⟨37,by omega⟩) := by
    simpa [h38] using exit36
  obtain ⟨a,b,c,ha,hb,hc,hp,hw⟩ :=
    donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have hp44ctor:=(patched_third_first_carries B p q r x y hfirst hsecond hthird j).2.2 hB
  have index39 : (⟨39,by omega⟩ : Fin 80)=(39 : Fin 80) := by
    apply Fin.ext
    change (39 : Nat)=(39 : Fin 80).val
    decide +kernel
  have index40 : (⟨40,by omega⟩ : Fin 80)=(40 : Fin 80) := by
    apply Fin.ext
    change (40 : Nat)=(40 : Fin 80).val
    decide +kernel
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
  have right:=b_one_five_links_right_window B p q r s t x y z v
    hfirst hsecond hthird hfourth hfifth j hB hp44 a b c hp
  have hy39 : y (at80 j ⟨39,by omega⟩)=11 := by
    simpa only [index39] using right.coefficient39
  have er39 : r (at80 j ⟨39,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    simpa only [index39] using right.port39
  have lr40 : (r (at80 j ⟨40,by omega⟩)).lo=0 := by
    simpa only [index40] using right.low40
  have dr40 : (r (at80 j ⟨40,by omega⟩)).delay+(r (at80 j ⟨40,by omega⟩)).hi=
      1+2*(q (at80 j 44)).hi := by
    simpa only [index40] using right.delay40
  have er41 : r (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa only [index41] using right.port41
  have qr37 : readProfile j q 37=q (at80 j ⟨37,by omega⟩) :=
    lowThirtyProfileAt j q ⟨37,by omega⟩
  have qr38 : readProfile j q 38=q (at80 j ⟨38,by omega⟩) :=
    lowThirtyProfileAt j q ⟨38,by omega⟩
  have eq37 : q (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port) := by
    simpa only [qr37,hc,h38] using hw.odd37
  have lq38 : (q (at80 j ⟨38,by omega⟩)).lo=0 := by
    simpa only [qr38,hc,h38] using hw.low38
  have dq38 : (q (at80 j ⟨38,by omega⟩)).delay+0=3+(q (at80 j ⟨38,by omega⟩)).hi := by
    have hd:=hw.delay38
    rw [qr38] at hd
    omega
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
  have d37:=lowThirtyLinkAt _ _ _ hthird j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at d37
  have d38:=lowThirtyLinkAt _ _ _ hthird j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at d38
  have f36:=lowThirtyLinkAt _ _ _ hfourth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at f36
  have f37:=lowThirtyLinkAt _ _ _ hfourth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at f37
  have f38:=lowThirtyLinkAt _ _ _ hfourth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at f38
  have f39:=lowThirtyLinkAt _ _ _ hfourth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at f39
  have f40:=lowThirtyLinkAt _ _ _ hfourth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
  simp only [phase40] at f40
  have f41:=lowThirtyLinkAt _ _ _ hfourth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
  simp only [phase41] at f41
  have g32:=lowThirtyLinkAt _ _ _ hfifth j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  simp only [phase32] at g32
  have g33:=lowThirtyLinkAt _ _ _ hfifth j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
  simp only [phase33] at g33
  have g34:=lowThirtyLinkAt _ _ _ hfifth j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34] at g34
  have g35:=lowThirtyLinkAt _ _ _ hfifth j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35] at g35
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
  rw [eq37] at d37
  rw [hy39] at d38
  obtain ⟨_,_,er37,lr38,dr38⟩ :=
    lowZeroThirdRightBits (c := 0) (hc := by omega)
      (l38 := lq38) (d38 := dq38) (exit36 := exit36')
      (g37 := d37) (g38 := d38)
      (v36 := (hr (at80 j ⟨36,by omega⟩)).2.1)
      (vd36 := (hr (at80 j ⟨36,by omega⟩)).2.2.1)
      (v37 := (hr (at80 j ⟨37,by omega⟩)).2.1)
      (v38 := (hr (at80 j ⟨38,by omega⟩)).2.1)
  have er37' : r (at80 j ⟨37,by omega⟩)=(⟨0,0,0⟩ : Port) := by
    simpa [q38One] using er37
  have lr38' : (r (at80 j ⟨38,by omega⟩)).lo=1 := by
    simpa only [q38One] using lr38
  have dr38' : (r (at80 j ⟨38,by omega⟩)).delay=7+(r (at80 j ⟨38,by omega⟩)).hi := by omega
  rw [er36',hz36'] at f36
  rw [er37'] at f37
  rw [er39] at f39
  rw [er41] at f41
  rw [es32'] at g32
  rw [es33'] at g33
  rw [es35'] at g35
  obtain ⟨v36lower,v36upper,high34bound⟩ :=
    fifth_prefix_bounds (l34 := ls34') (d34 := ds34')
      (g32 := g32) (g33 := g33) (g34 := g34) (g35 := g35)
      (b32 := (ht (at80 j ⟨32,by omega⟩)).2.1)
      (d32 := (ht (at80 j ⟨32,by omega⟩)).2.2.1)
      (b33 := (ht (at80 j ⟨33,by omega⟩)).2.1)
      (b34 := (ht (at80 j ⟨34,by omega⟩)).2.1)
      (b35 := (ht (at80 j ⟨35,by omega⟩)).2.1)
  obtain ⟨oneR38,eu,ps36,ps37,ls38,ds38,ps39,ls40,ds40,lower41,v36eq⟩ :=
    zero38_right_candidates
      (E := (q (at80 j 44)).hi) (hE := right.carry44_bound)
      (lr38 := lr38') (dr38 := dr38') (lr40 := lr40) (dr40 := dr40)
      (f36 := f36) (f37 := f37) (f38 := f38)
      (f39 := f39) (f40 := f40) (f41 := f41)
      (g36 := g36) (lower36 := v36lower) (upper36 := v36upper)
      (b36 := (hs (at80 j ⟨36,by omega⟩)).2.1)
      (b37 := (hs (at80 j ⟨37,by omega⟩)).2.1)
      (b38 := (hs (at80 j ⟨38,by omega⟩)).2.1)
      (b39 := (hs (at80 j ⟨39,by omega⟩)).2.1)
      (b40 := (hs (at80 j ⟨40,by omega⟩)).2.1)
      (b41 := (hs (at80 j ⟨41,by omega⟩)).2.1)
      (bt36 := (ht (at80 j ⟨36,by omega⟩)).2.1)
  have gg36:=g36
  have gg37:=g37
  have gg39:=g39
  rw [ps36,v36eq] at gg36
  rw [ps37] at gg37
  rw [ps39] at gg39
  have rightChoice :
      (q (at80 j 44)).hi=1 ∧ (r (at80 j ⟨40,by omega⟩)).hi=0 := by
    by_cases hE0 : (q (at80 j 44)).hi=0
    · exfalso
      by_cases hU0 : (r (at80 j ⟨40,by omega⟩)).hi=0
      · exact zero_zero_right_impossible
          (l38 := ls38) (d38 := by simpa [hE0,hU0] using ds38)
          (l40 := by omega) (d40 := by omega)
          (g36 := by simpa [hE0,hU0] using gg36)
          (g37 := by simpa [hE0] using gg37)
          (g38 := g38) (g39 := by simpa [hU0] using gg39) (g40 := g40)
          (b36 := (ht (at80 j ⟨36,by omega⟩)).2.1)
          (d36 := (ht (at80 j ⟨36,by omega⟩)).2.2.1)
          (b37 := (ht (at80 j ⟨37,by omega⟩)).2.1)
          (b38 := (ht (at80 j ⟨38,by omega⟩)).2.1)
          (b39 := (ht (at80 j ⟨39,by omega⟩)).2.1)
          (b40 := (ht (at80 j ⟨40,by omega⟩)).2.1)
      · have hU1 : (r (at80 j ⟨40,by omega⟩)).hi=1 := by omega
        exact zero_one_right_impossible
          (l38 := ls38) (d38 := by simpa [hE0,hU1] using ds38)
          (l40 := by omega) (d40 := by omega)
          (g36 := by simpa [hE0,hU1] using gg36)
          (g37 := by simpa [hE0] using gg37)
          (g38 := g38) (g39 := by simpa [hU1] using gg39) (g40 := g40)
          (b36 := (ht (at80 j ⟨36,by omega⟩)).2.1)
          (d36 := (ht (at80 j ⟨36,by omega⟩)).2.2.1)
          (b37 := (ht (at80 j ⟨37,by omega⟩)).2.1)
          (b38 := (ht (at80 j ⟨38,by omega⟩)).2.1)
          (b39 := (ht (at80 j ⟨39,by omega⟩)).2.1)
          (b40 := (ht (at80 j ⟨40,by omega⟩)).2.1)
    · exact ⟨by omega,by omega⟩
  rcases rightChoice with ⟨oneE,zeroU⟩
  have v36ten : v (at80 j ⟨36,by omega⟩)=10 := by omega
  have zeroS34 : (s (at80 j ⟨34,by omega⟩)).hi=0 := by
    have bS34:=(hs (at80 j ⟨34,by omega⟩)).2.1
    by_cases hOne : (s (at80 j ⟨34,by omega⟩)).hi=1
    · have bad:=high34bound hOne
      omega
    · omega
  have es34final : s (at80 j ⟨34,by omega⟩)=(⟨1,0,3⟩ : Port) :=
    lowThirtyPortEq _ 1 0 3 ls34' zeroS34 (by omega)
  have es36final : s (at80 j ⟨36,by omega⟩)=(⟨1,1,1⟩ : Port) := by
    simpa [oneE,zeroU] using ps36
  have es37final : s (at80 j ⟨37,by omega⟩)=(⟨0,0,0⟩ : Port) := by
    simpa [oneE] using ps37
  have ds38final : (s (at80 j ⟨38,by omega⟩)).delay=
      2+(s (at80 j ⟨38,by omega⟩)).hi := by omega
  have es39final : s (at80 j ⟨39,by omega⟩)=(⟨1,0,0⟩ : Port) := by
    simpa [zeroU] using ps39
  have ls40final : (s (at80 j ⟨40,by omega⟩)).lo=0 := by omega
  have ds40final : (s (at80 j ⟨40,by omega⟩)).delay+
      (s (at80 j ⟨40,by omega⟩)).hi+3=z (at80 j ⟨41,by omega⟩) := by omega
  have er38final : r (at80 j ⟨38,by omega⟩)=(⟨1,1,8⟩ : Port) :=
    lowThirtyPortEq _ 1 1 8 lr38' oneR38 (by omega)
  have er40final : r (at80 j ⟨40,by omega⟩)=(⟨0,0,3⟩ : Port) :=
    lowThirtyPortEq _ 0 0 3 lr40 zeroU (by omega)
  have oneEctor : (q (at80 j ⟨44,by omega⟩)).hi=1 := by
    simpa only [index44] using oneE
  obtain ⟨v32zero,v33ten,v34one,v35five,et32,et33,lt34,dt34,et35⟩ :=
    fifth_prefix_readout
      (g32 := g32) (g33 := g33)
      (g34 := by simpa only [es34final] using g34)
      (g35 := by simpa only [v36ten] using g35)
      (b32 := (ht (at80 j ⟨32,by omega⟩)).2.1)
      (d32 := (ht (at80 j ⟨32,by omega⟩)).2.2.1)
      (b33 := (ht (at80 j ⟨33,by omega⟩)).2.1)
      (b34 := (ht (at80 j ⟨34,by omega⟩)).2.1)
      (b35 := (ht (at80 j ⟨35,by omega⟩)).2.1)
  have lt36 : (t (at80 j ⟨36,by omega⟩)).lo=1 := by
    simpa [es36final,v36ten] using (g36.2.2.2.1).symm
  exact ⟨oneEctor,er38final,er40final,es34final,es36final,es37final,
    ls38,ds38final,es39final,ls40final,ds40final,
    v32zero,v33ten,v34one,v35five,v36ten,et32,et33,lt34,dt34,et35,lt36⟩

#print axioms b_one_zero38_six_links
end Rec0Rotation.CompactDonorLow30Zero38
