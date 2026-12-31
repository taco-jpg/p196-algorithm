import CompactDonorThirdSeam4856
import CompactDonorPersistentNinePair
import Lean.PrivateName

/-! Actual high50 seam. All profiles and columns belong to the same original
Links. The finite-cap consumer uses the existing persistent nine pair;
no terminal validity is assumed independently of a supplied Link or Joined. -/
namespace Rec0Rotation.CompactDonorHighFiftySeam
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondSeam4952
open Rec0Rotation.CompactDonorThirdSeam4856
open Rec0Rotation.CompactDonorPersistentNinePair
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "highFiftyPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.port_eq))
macro "highFiftyLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.link_at))

private theorem moving_entry
    (h : Nat) (bh : h≤1) (q r : Port) (x y : Nat)
    (ql : q.lo=1) (qd : q.delay+q.hi=4+2*h)
    (g : Step 0 q x y r) (br : r.hi≤1) :
    x=3+2*h+9*q.hi ∧ r.lo=q.hi ∧
    r.delay+r.hi+3+2*h=y+q.hi ∧ 2+2*h≤y := by
  have bq:=g.1.2.1
  have casesQ : q.hi=0 ∨ q.hi=1 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g
  rcases casesQ with hq | hq <;>
    refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem odd_moving
    (h k : Nat) (bh : h≤1) (bk : k≤1)
    (q52 r51 r52 : Port) (y51 y52 y53 : Nat)
    (ql : q52.lo=h) (qd : q52.delay+q52.hi=2+h+4*k)
    (g51 : Step 3 (⟨0,h,0⟩ : Port) y51 y52 r51)
    (g52 : Step 0 q52 y52 y53 r52)
    (b51 : r51.hi≤1) (b52 : r52.hi≤1) :
    y51=1+2*k+4*q52.hi+10*h ∧
    y52=2+4*k+9*q52.hi ∧
    r51=(⟨h,q52.hi,0⟩ : Port) ∧
    r52.lo=q52.hi ∧ r52.delay+r52.hi+2+4*k=y53+q52.hi := by
  have bq:=g52.1.2.1
  have casesH : h=0 ∨ h=1 := by omega
  have casesK : k=0 ∨ k=1 := by omega
  have casesQ : q52.hi=0 ∨ q52.hi=1 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g51 g52
  have ey51 : y51=1+2*k+4*q52.hi+10*h := by
    rcases casesH with hh | hh <;> rcases casesK with hk | hk <;>
      rcases casesQ with hq | hq <;> omega
  have ey52 : y52=2+4*k+9*q52.hi := by
    rcases casesH with hh | hh <;> rcases casesK with hk | hk <;>
      rcases casesQ with hq | hq <;> omega
  have er51 : r51=(⟨h,q52.hi,0⟩ : Port) := by
    apply highFiftyPortEq
    · rcases casesH with hh | hh <;> rcases casesK with hk | hk <;>
        rcases casesQ with hq | hq <;> omega
    · rcases casesH with hh | hh <;> rcases casesK with hk | hk <;>
        rcases casesQ with hq | hq <;> omega
    · omega
  refine ⟨ey51,ey52,er51,?_,?_⟩
  · rcases casesH with hh | hh <;> rcases casesK with hk | hk <;>
      rcases casesQ with hq | hq <;> omega
  · rcases casesH with hh | hh <;> rcases casesK with hk | hk <;>
      rcases casesQ with hq | hq <;> omega

private theorem odd_zero_linear
    (r : Port) (x y : Nat)
    (g : Step 1 (⟨0,0,0⟩ : Port) x y r) (br : r.hi≤1) :
    x≤9 ∧ y=2*x+r.hi ∧ r.lo=0 ∧ r.delay=0 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem growing_linear
    (h : Nat) (q r : Port) (x y : Nat)
    (ql : q.lo=1) (qd : q.delay=3+4*h+q.hi)
    (g : Step 2 q x y r) (br : r.hi≤1) :
    q.hi≤1 ∧ r.lo≤1 ∧
    10*r.lo≤x+1 ∧ x+1<10*r.lo+10 ∧
    10*q.hi≤x+r.hi ∧ x+r.hi<10*q.hi+10 ∧
    x+r.hi=10*q.hi+r.delay ∧
    y+10*r.lo=x+4+4*h+q.hi := by
  have bq:=g.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g
  exact ⟨bq,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem local_modes
    (h k d : Nat) (bh : h≤1) (bk : k≤1) (bd : d≤1)
    (q50 r49 r50 : Port) (y49 y50 y51 : Nat)
    (ql : q50.lo=1) (qd : q50.delay=3+4*h+q50.hi)
    (lower49 : 2+2*h≤y49) (e51 : y51=1+2*k+4*d+10*h)
    (g49 : Step 1 (⟨0,0,0⟩ : Port) y49 y50 r49)
    (g50 : Step 2 q50 y50 y51 r50)
    (b49 : r49.hi≤1) (b50 : r50.hi≤1) :
    (h=0 → q50.hi=0 →
      k=1 ∧ d=0 ∧ y49=4 ∧ y50=9 ∧
      r49=(⟨0,1,0⟩ : Port) ∧ r50=(⟨1,0,9⟩ : Port)) ∧
    (h=0 → q50.hi=1 →
      d=1 ∧ y49=5+k ∧ y50=10+2*k ∧
      r49=(⟨0,0,0⟩ : Port) ∧ r50.lo=1 ∧
      r50.delay=2*k+r50.hi) ∧
    (h=1 →
      q50.hi=1 ∧ y49=6+k+2*d ∧ y50=12+2*k+4*d ∧
      r49=(⟨0,0,0⟩ : Port) ∧ r50.lo=1 ∧
      r50.delay=2+2*k+4*d+r50.hi) := by
  obtain ⟨u49,eq49,lr49,dr49⟩ := odd_zero_linear _ _ _ g49 b49
  obtain ⟨bq,bl,lx,ux,lh,uh,er50,eq50⟩ :=
    growing_linear h q50 r50 y50 y51 ql qd g50 b50
  clear g49 g50
  refine ⟨?_,?_,?_⟩
  · intro hh hb
    have low50 : 4≤y50 := by omega
    have up50 : y50≤9 := by omega
    have up51 : y51≤7 := by omega
    have ey50 : y50=9 := by
      by_cases he : y50=9
      · exact he
      · have l0 : r50.lo=0 := by omega
        omega
    have lr50 : r50.lo=1 := by omega
    have ey51 : y51=3 := by omega
    have hk : k=1 := by omega
    have hd : d=0 := by omega
    have ey49 : y49=4 := by omega
    have hr49 : r49.hi=1 := by omega
    have hr50 : r50.hi=0 := by omega
    exact ⟨hk,hd,ey49,ey50,
      highFiftyPortEq r49 0 1 0 lr49 hr49 dr49,
      highFiftyPortEq r50 1 0 9 lr50 hr50 (by omega)⟩
  · intro hh hb
    have low50 : 9≤y50 := by omega
    have lr50 : r50.lo=1 := by omega
    have ed : d=1 := by omega
    have ey50 : y50=10+2*k := by omega
    have ey49 : y49=5+k := by omega
    have hr49 : r49.hi=0 := by omega
    exact ⟨ed,ey49,ey50,
      highFiftyPortEq r49 0 0 0 lr49 hr49 dr49,lr50,by omega⟩
  · intro hh
    have low50 : 8≤y50 := by omega
    have highQ : q50.hi=1 := by
      by_cases hz : q50.hi=0
      · have up50 : y50≤9 := by omega
        have either : y50=8 ∨ y50=9 := by omega
        rcases either with ey | ey <;> omega
      · omega
    have lr50 : r50.lo=1 := by omega
    have ey50 : y50=12+2*k+4*d := by omega
    have ey49 : y49=6+k+2*d := by omega
    have hr49 : r49.hi=0 := by omega
    exact ⟨highQ,ey49,ey50,
      highFiftyPortEq r49 0 0 0 lr49 hr49 dr49,lr50,by omega⟩

structure HighFiftyReadout (p q r : Profile) (y : Column) (j : Epoch) : Prop where
  coefficient48 : y (at80 j 48)=3+2*(p (at80 j 52)).hi+9*(q (at80 j 48)).hi
  thirdLow48 : (r (at80 j 48)).lo=(q (at80 j 48)).hi
  thirdDelay48 :
    (r (at80 j 48)).delay+(r (at80 j 48)).hi+3+2*(p (at80 j 52)).hi=
      y (at80 j 49)+(q (at80 j 48)).hi
  coefficient51 :
    y (at80 j 51)=1+2*(p (at80 j 54)).hi+4*(q (at80 j 52)).hi+
      10*(p (at80 j 52)).hi
  coefficient52 : y (at80 j 52)=2+4*(p (at80 j 54)).hi+9*(q (at80 j 52)).hi
  third51 : r (at80 j 51)=
    (⟨(p (at80 j 52)).hi,(q (at80 j 52)).hi,0⟩ : Port)
  thirdLow52 : (r (at80 j 52)).lo=(q (at80 j 52)).hi
  thirdDelay52 :
    (r (at80 j 52)).delay+(r (at80 j 52)).hi+2+4*(p (at80 j 54)).hi=
      y (at80 j 53)+(q (at80 j 52)).hi
  low_low : (p (at80 j 52)).hi=0 → (q (at80 j 50)).hi=0 →
    (p (at80 j 54)).hi=1 ∧ (q (at80 j 52)).hi=0 ∧
    y (at80 j 49)=4 ∧ y (at80 j 50)=9 ∧
    r (at80 j 49)=(⟨0,1,0⟩ : Port) ∧ r (at80 j 50)=(⟨1,0,9⟩ : Port)
  low_high : (p (at80 j 52)).hi=0 → (q (at80 j 50)).hi=1 →
    (q (at80 j 52)).hi=1 ∧
    y (at80 j 49)=5+(p (at80 j 54)).hi ∧
    y (at80 j 50)=10+2*(p (at80 j 54)).hi ∧
    r (at80 j 49)=(⟨0,0,0⟩ : Port) ∧ (r (at80 j 50)).lo=1 ∧
    (r (at80 j 50)).delay=2*(p (at80 j 54)).hi+(r (at80 j 50)).hi
  high52 : (p (at80 j 52)).hi=1 →
    (q (at80 j 50)).hi=1 ∧
    y (at80 j 49)=6+(p (at80 j 54)).hi+2*(q (at80 j 52)).hi ∧
    y (at80 j 50)=12+2*(p (at80 j 54)).hi+4*(q (at80 j 52)).hi ∧
    r (at80 j 49)=(⟨0,0,0⟩ : Port) ∧ (r (at80 j 50)).lo=1 ∧
    (r (at80 j 50)).delay=
      2+2*(p (at80 j 54)).hi+4*(q (at80 j 52)).hi+(r (at80 j 50)).hi

theorem b_one_four_links_high_fifty
    (B : Branches) (p q r s : Profile) (x y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r) (hfourth : Link r z s)
    (j : Epoch) (hB : B j=1) (h50 : (p (at80 j 50)).hi=1) :
    HighFiftyReadout p q r y j := by
  have hq : ∀ i : Time, Valid i.val (q i) := fun i => (hthird i).1
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  have i44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat)=44
    rfl
  have hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port) := by
    simpa only [i44] using
      ((patched_third_first_carries B p q r x y hfirst hsecond hthird j).2.2 hB)
  obtain ⟨hs,_,join52⟩ :=
    donor_second_joined_seams B p q x hfirst hsecond hq j
  obtain ⟨_,_,join48⟩ :=
    b_one_high_seam B p q x hfirst hsecond hq j hB hp44
  rcases b_one_second_window B p q x hfirst hsecond hq j hB hp44 with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ql48⟩
  have bp52 := (hsecond (at80 j 52)).1.2.1
  have bp54 := (hsecond (at80 j 54)).1.2.1
  have bq52 := (hthird (at80 j 52)).1.2.1
  have qd48 : (q (at80 j 48)).delay+(q (at80 j 48)).hi=
      4+2*(p (at80 j 52)).hi := by omega
  have q49 : q (at80 j 49)=(⟨0,0,0⟩ : Port) := by
    simpa only [h50,Nat.sub_self] using hs.target49
  have ql50 : (q (at80 j 50)).lo=1 := by
    simpa only [h50] using hs.targetLow50
  have qd50 : (q (at80 j 50)).delay=
      3+4*(p (at80 j 52)).hi+(q (at80 j 50)).hi := by
    have hd:=hs.targetDelay50
    omega
  have phase48 : (48 : Fin 80).val%4=0 := by
    change (48 : Nat)%4=0
    decide +kernel
  have phase49 : (49 : Fin 80).val%4=1 := by
    change (49 : Nat)%4=1
    decide +kernel
  have phase50 : (50 : Fin 80).val%4=2 := by
    change (50 : Nat)%4=2
    decide +kernel
  have phase51 : (51 : Fin 80).val%4=3 := by
    change (51 : Nat)%4=3
    decide +kernel
  have phase52 : (52 : Fin 80).val%4=0 := by
    change (52 : Nat)%4=0
    decide +kernel
  have g48 : Step 0 (q (at80 j 48)) (y (at80 j 48))
      (y (at80 j 49)) (r (at80 j 48)) := by
    simpa only [phase48] using
      (highFiftyLinkAt _ _ _ hthird j (48 : Fin 80) (49 : Fin 80) (by rfl))
  have g49 : Step 1 (⟨0,0,0⟩ : Port) (y (at80 j 49))
      (y (at80 j 50)) (r (at80 j 49)) := by
    simpa only [phase49,q49] using
      (highFiftyLinkAt _ _ _ hthird j (49 : Fin 80) (50 : Fin 80) (by rfl))
  have g50 : Step 2 (q (at80 j 50)) (y (at80 j 50))
      (y (at80 j 51)) (r (at80 j 50)) := by
    simpa only [phase50] using
      (highFiftyLinkAt _ _ _ hthird j (50 : Fin 80) (51 : Fin 80) (by rfl))
  have g51 : Step 3 (⟨0,(p (at80 j 52)).hi,0⟩ : Port) (y (at80 j 51))
      (y (at80 j 52)) (r (at80 j 51)) := by
    have raw:=highFiftyLinkAt _ _ _ hthird j (51 : Fin 80) (52 : Fin 80) (by rfl)
    rw [hs.target51] at raw
    simpa only [phase51] using raw
  have g52 : Step 0 (q (at80 j 52)) (y (at80 j 52))
      (y (at80 j 53)) (r (at80 j 52)) := by
    simpa only [phase52] using
      (highFiftyLinkAt _ _ _ hthird j (52 : Fin 80) (53 : Fin 80) (by rfl))
  obtain ⟨ey48,rl48,rd48,lower49⟩ :=
    moving_entry (h := (p (at80 j 52)).hi) (bh := bp52)
      (ql := ql48) (qd := qd48) (g := g48) (br := (hr (at80 j 48)).2.1)
  obtain ⟨ey51,ey52,er51,rl52,rd52⟩ :=
    odd_moving (h := (p (at80 j 52)).hi) (k := (p (at80 j 54)).hi)
      (bh := bp52) (bk := bp54) (ql := hs.targetLow52) (qd := join52)
      (g51 := g51) (g52 := g52)
      (b51 := (hr (at80 j 51)).2.1) (b52 := (hr (at80 j 52)).2.1)
  obtain ⟨ll,lh,hh⟩ :=
    local_modes (h := (p (at80 j 52)).hi) (k := (p (at80 j 54)).hi)
      (d := (q (at80 j 52)).hi) (bh := bp52) (bk := bp54) (bd := bq52)
      (ql := ql50) (qd := qd50) (lower49 := lower49) (e51 := ey51)
      (g49 := g49) (g50 := g50)
      (b49 := (hr (at80 j 49)).2.1) (b50 := (hr (at80 j 50)).2.1)
  exact {
    coefficient48 := ey48
    thirdLow48 := rl48
    thirdDelay48 := rd48
    coefficient51 := ey51
    coefficient52 := ey52
    third51 := er51
    thirdLow52 := rl52
    thirdDelay52 := rd52
    low_low := ll
    low_high := lh
    high52 := hh
  }

theorem b_one_seven_links_high_fifty_terminal_carries
    (B : Branches) (p q r s t u v : Profile) (x y z a b c : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hB : B j=1) (h50 : (p (at80 j 50)).hi=1)
    (E : Time → Fin 2) (cs : List Column)
    (hcap : Joined cs v (fun i => portFamily i.val (E i))) :
    (q (at80 j 50)).hi=1 ∧
      ((p (at80 j 52)).hi=0 → (q (at80 j 52)).hi=1) := by
  have read:=b_one_four_links_high_fifty B p q r s x y z
    hfirst hsecond hthird hfourth j hB h50
  have b52:=(hsecond (at80 j 52)).1.2.1
  have bq50:=(hthird (at80 j 50)).1.2.1
  have nonzero : (q (at80 j 50)).hi≠0 := by
    intro hz
    by_cases hp52 : (p (at80 j 52)).hi=0
    · obtain ⟨_,hq52,_,_,_,er50⟩:=read.low_low hp52 hz
      have er51 : r (at80 j 51)=(⟨0,0,0⟩ : Port) := by
        simpa only [hp52,hq52] using read.third51
      have hj:=j.isLt
      have hphase : (at80 j 50).val%4=2 := by
        change (80*j.val+50)%4=2
        omega
      have hnext : tick (at80 j 50)=at80 j 51 := by
        apply Fin.ext
        change (80*j.val+50+1)%240=80*j.val+51
        omega
      have pairR : NinePair r (at80 j 50) :=
        ⟨er50,by simpa only [hnext] using er51⟩
      have pairS := (link_preserves_nine_pair r s z _ hphase pairR hfourth).1
      have pairT := (link_preserves_nine_pair s t a _ hphase pairS hfifth).1
      have pairU := (link_preserves_nine_pair t u b _ hphase pairT hsixth).1
      have pairV := (link_preserves_nine_pair u v c _ hphase pairU hseventh).1
      exact nine_pair_no_terminal_cap E cs v _ hphase pairV hcap
    · have hp52one : (p (at80 j 52)).hi=1 := by omega
      have hq50:= (read.high52 hp52one).1
      omega
  have hq50 : (q (at80 j 50)).hi=1 := by omega
  exact ⟨hq50,fun hz => (read.low_high hz hq50).1⟩

#print axioms b_one_four_links_high_fifty
#print axioms b_one_seven_links_high_fifty_terminal_carries
end Rec0Rotation.CompactDonorHighFiftySeam
