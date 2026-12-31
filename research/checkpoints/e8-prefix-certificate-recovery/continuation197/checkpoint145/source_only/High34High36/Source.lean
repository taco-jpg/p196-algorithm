import CompactDonorHigh30Obstruction
import CompactDonorLow30Window
import CompactDonorEscapeSecondBarrier
import CompactDonorHighFiftyHigh52
import Lean.PrivateName

/-! The actual high34/high36 donor arm has low second-target carries.
The local readout uses only the original third Link and actual target bounds.
The terminal consequence keeps the SAME eight Links and finite Joined tail.
The generic moving-nine supplier remains a separate source dependency. -/
namespace Rec0Rotation.CompactDonorHigh34High36
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorHighFiftyHigh52
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "high3436Delete" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeSecondBarrier
    `Rec0Rotation.CompactDonorEscapeSecondBarrier.delete_linear))
macro "high3436Grow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeSecondBarrier
    `Rec0Rotation.CompactDonorEscapeSecondBarrier.grow_linear))
macro "high3436Odd" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeSecondBarrier
    `Rec0Rotation.CompactDonorEscapeSecondBarrier.odd_linear))

private theorem local_high_high
    (c : Nat) (bc : c≤1) (q34 q36 r32 r33 r34 r35 r36 : Port)
    (y33 y34 y35 y36 y37 : Nat)
    (l34 : q34.lo=1) (d34 : q34.delay=6+q34.hi)
    (l36 : q36.lo=1) (d36 : q36.delay+q36.hi=4+4*c)
    (f32 : Step 0 (⟨0,0,6⟩ : Port) 6 y33 r32)
    (f33 : Step 1 (⟨0,1,0⟩ : Port) y33 y34 r33)
    (f34 : Step 2 q34 y34 y35 r34)
    (f35 : Step 3 (⟨0,1,0⟩ : Port) y35 y36 r35)
    (f36 : Step 0 q36 y36 y37 r36)
    (b32 : r32.hi≤1) (bd32 : r32.delay≤9)
    (b33 : r33.hi≤1) (b34 : r34.hi≤1)
    (b35 : r35.hi≤1) (b36 : r36.hi≤1) :
    q36.hi=0 ∧
    y33=12+c+4*q34.hi ∧ y34=4+2*c+9*q34.hi ∧
    y35=11+2*c ∧ y36=3+4*c ∧
    r32.lo=0 ∧ r32.delay+r32.hi=6+c+4*q34.hi ∧
    r33=(⟨1,q34.hi,0⟩ : Port) ∧
    r34.lo=q34.hi ∧ r34.delay+q34.hi=4+2*c+r34.hi ∧
    r35=(⟨1,1,0⟩ : Port) ∧
    (q34.hi=1 → c=0 ∧ r32=(⟨0,1,9⟩ : Port) ∧
      r33=(⟨1,1,0⟩ : Port)) := by
  obtain ⟨_,_,_,_,u33,bl32,e32,balance32,_,_⟩ :=
    high3436Delete 0 _ _ _ _ f32 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,u34,bl33,dr33,e33,ll33,ul33,lh33,uh33⟩ :=
    high3436Odd 1 _ _ _ _ f33 (by rfl) (by rfl)
  obtain ⟨_,bq34,_,_,u35,bl34,_,e34,balance34,ll34,ul34⟩ :=
    high3436Grow 2 _ _ _ _ f34 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,u36,bl35,dr35,e35,ll35,ul35,lh35,uh35⟩ :=
    high3436Odd 3 _ _ _ _ f35 (by rfl) (by rfl)
  obtain ⟨_,bq36,_,_,_,bl36,e36,balance36,lh36,uh36⟩ :=
    high3436Delete 0 _ _ _ _ f36 (by rfl) (by rfl)
  clear f32 f33 f34 f35 f36
  change 6+0=10*r32.lo+6 at e32
  change 6+r32.hi+r32.delay=10*0+y33 at balance32
  change 2*y33+0+r33.hi=10*r33.lo+10*1+y34 at e33
  change 10*r33.lo≤y33+0 at ll33
  change y33+0≤10*r33.lo+9 at ul33
  change 10*1≤y33+r33.hi at lh33
  change y33+r33.hi≤10*1+9 at uh33
  change 2*y35+0+r35.hi=10*r35.lo+10*1+y36 at e35
  change 10*r35.lo≤y35+0 at ll35
  change y35+0≤10*r35.lo+9 at ul35
  change 10*1≤y35+r35.hi at lh35
  change y35+r35.hi≤10*1+9 at uh35
  have lr32 : r32.lo=0 := by omega
  have er32 : r32.delay+r32.hi+6=y33 := by omega
  have upper34 : y34≤17 := by omega
  have zero36 : q36.hi=0 := by
    by_cases hz : q36.hi=0
    · exact hz
    · have one36 : q36.hi=1 := by omega
      have lr36 : r36.lo=1 := by omega
      have ey36 : y36=12+4*c := by omega
      have lr35 : r35.lo=1 := by omega
      have ey35 : y35=16+2*c := by omega
      have zeroC : c=0 := by omega
      have one34 : q34.hi=1 := by omega
      have lr34 : r34.lo=1 := by omega
      have ey34 : y34=18 := by omega
      omega
  have lr36 : r36.lo=0 := by omega
  have ey36 : y36=3+4*c := by omega
  have lr35 : r35.lo=1 := by omega
  have ey35 : y35=11+2*c := by omega
  have hr35 : r35.hi=1 := by omega
  have lr34 : r34.lo=q34.hi := by omega
  have ey34 : y34=4+2*c+9*q34.hi := by omega
  have lr33 : r33.lo=1 := by omega
  have ey33 : y33=12+c+4*q34.hi := by omega
  have hr33 : r33.hi=q34.hi := by omega
  have eq33 : r33=(⟨1,q34.hi,0⟩ : Port) :=
    lowThirtyPortEq _ 1 q34.hi 0 lr33 hr33 dr33
  have eq35 : r35=(⟨1,1,0⟩ : Port) :=
    lowThirtyPortEq _ 1 1 0 lr35 hr35 dr35
  refine ⟨zero36,ey33,ey34,ey35,ey36,lr32,by omega,
    eq33,lr34,by omega,eq35,?_⟩
  intro high34
  have zeroC : c=0 := by omega
  have hr32 : r32.hi=1 := by omega
  have dr32 : r32.delay=9 := by omega
  exact ⟨zeroC,lowThirtyPortEq _ 0 1 9 lr32 hr32 dr32,
    by simpa only [high34] using eq33⟩

/-- Both high first-profile carries force an exact SAME third-column window.
The conditional moving pair belongs to the actual third target r. -/
theorem patched_high34_high36_readout
    (B : Branches) (p q r : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) (j : Epoch)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=1)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=1) :
    (q (at80 j ⟨36,by omega⟩)).hi=0 ∧
    y (at80 j ⟨33,by omega⟩)=12+(p (at80 j ⟨38,by omega⟩)).hi+
      4*(q (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨34,by omega⟩)=4+2*(p (at80 j ⟨38,by omega⟩)).hi+
      9*(q (at80 j ⟨34,by omega⟩)).hi ∧
    y (at80 j ⟨35,by omega⟩)=11+2*(p (at80 j ⟨38,by omega⟩)).hi ∧
    y (at80 j ⟨36,by omega⟩)=3+4*(p (at80 j ⟨38,by omega⟩)).hi ∧
    (r (at80 j ⟨32,by omega⟩)).lo=0 ∧
    (r (at80 j ⟨32,by omega⟩)).delay+(r (at80 j ⟨32,by omega⟩)).hi=
      6+(p (at80 j ⟨38,by omega⟩)).hi+4*(q (at80 j ⟨34,by omega⟩)).hi ∧
    r (at80 j ⟨33,by omega⟩)=(⟨1,(q (at80 j ⟨34,by omega⟩)).hi,0⟩ : Port) ∧
    (r (at80 j ⟨34,by omega⟩)).lo=(q (at80 j ⟨34,by omega⟩)).hi ∧
    (r (at80 j ⟨34,by omega⟩)).delay+(q (at80 j ⟨34,by omega⟩)).hi=
      4+2*(p (at80 j ⟨38,by omega⟩)).hi+(r (at80 j ⟨34,by omega⟩)).hi ∧
    r (at80 j ⟨35,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    ((q (at80 j ⟨34,by omega⟩)).hi=1 →
      (p (at80 j ⟨38,by omega⟩)).hi=0 ∧
      r (at80 j ⟨32,by omega⟩)=(⟨0,1,9⟩ : Port) ∧
      r (at80 j ⟨33,by omega⟩)=(⟨1,1,0⟩ : Port)) := by
  obtain ⟨_,_,_,_,eq32,_,_,_,_,hy32,_,_,_,_,_,_⟩ :=
    patched_low30_readout B p q r x y hfirst hsecond hthird hr j h30
  have eq32' : q (at80 j ⟨32,by omega⟩)=(⟨0,0,6⟩ : Port) := by
    simpa only [h34,h36,Nat.mul_one,Nat.reduceAdd] using eq32
  have hy32' : y (at80 j ⟨32,by omega⟩)=6 := by
    simpa only [h34,h36,Nat.mul_one,Nat.reduceAdd] using hy32
  obtain ⟨a,b,c,ha,hb,hc,hp,hw⟩ :=
    donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have qr33 : readProfile j q 33=q (at80 j ⟨33,by omega⟩) :=
    lowThirtyProfileAt j q ⟨33,by omega⟩
  have qr34 : readProfile j q 34=q (at80 j ⟨34,by omega⟩) :=
    lowThirtyProfileAt j q ⟨34,by omega⟩
  have qr35 : readProfile j q 35=q (at80 j ⟨35,by omega⟩) :=
    lowThirtyProfileAt j q ⟨35,by omega⟩
  have qr36 : readProfile j q 36=q (at80 j ⟨36,by omega⟩) :=
    lowThirtyProfileAt j q ⟨36,by omega⟩
  have eq33 : q (at80 j ⟨33,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa only [qr33,ha,h34] using hw.odd33
  have eq35 : q (at80 j ⟨35,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa only [qr35,hb,h36] using hw.odd35
  have l34 : (q (at80 j ⟨34,by omega⟩)).lo=1 := by
    simpa only [qr34,ha,h34] using hw.low34
  have d34 : (q (at80 j ⟨34,by omega⟩)).delay=
      6+(q (at80 j ⟨34,by omega⟩)).hi := by
    have h:=hw.delay34
    rw [qr34,hb,h36] at h
    omega
  have l36 : (q (at80 j ⟨36,by omega⟩)).lo=1 := by
    simpa only [qr36,hb,h36] using hw.low36
  have d36 : (q (at80 j ⟨36,by omega⟩)).delay+
      (q (at80 j ⟨36,by omega⟩)).hi=
      4+4*(p (at80 j ⟨38,by omega⟩)).hi := by
    have h:=hw.delay36
    rw [qr36,hb,hc,h36] at h
    omega
  have phase32 : (⟨32,by omega⟩ : Fin 80).val%4=0 := by
    change (32 : Nat)%4=0
    decide +kernel
  have phase33 : (⟨33,by omega⟩ : Fin 80).val%4=1 := by
    change (33 : Nat)%4=1
    decide +kernel
  have phase34 : (⟨34,by omega⟩ : Fin 80).val%4=2 := by
    change (34 : Nat)%4=2
    decide +kernel
  have phase35 : (⟨35,by omega⟩ : Fin 80).val%4=3 := by
    change (35 : Nat)%4=3
    decide +kernel
  have phase36 : (⟨36,by omega⟩ : Fin 80).val%4=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have f32 := lowThirtyLinkAt _ _ _ hthird j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
  have f33 := lowThirtyLinkAt _ _ _ hthird j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
  have f34 := lowThirtyLinkAt _ _ _ hthird j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  have f35 := lowThirtyLinkAt _ _ _ hthird j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  have f36 := lowThirtyLinkAt _ _ _ hthird j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase32,eq32',hy32'] at f32
  simp only [phase33,eq33] at f33
  simp only [phase34] at f34
  simp only [phase35,eq35] at f35
  simp only [phase36] at f36
  exact local_high_high
    (bc := (hsecond (at80 j ⟨38,by omega⟩)).1.2.1)
    (l34 := l34) (d34 := d34) (l36 := l36) (d36 := d36)
    (f32 := f32) (f33 := f33) (f34 := f34) (f35 := f35) (f36 := f36)
    (b32 := (hr (at80 j ⟨32,by omega⟩)).2.1)
    (bd32 := (hr (at80 j ⟨32,by omega⟩)).2.2.1)
    (b33 := (hr (at80 j ⟨33,by omega⟩)).2.1)
    (b34 := (hr (at80 j ⟨34,by omega⟩)).2.1)
    (b35 := (hr (at80 j ⟨35,by omega⟩)).2.1)
    (b36 := (hr (at80 j ⟨36,by omega⟩)).2.1)

/-- The two original first-target carries stay high; the SAME terminal tail
forces the second-target carries low and preserves the exact third window. -/
theorem b_one_high34_high36_terminal_readout
    (B : Branches) (p q r s t u v w : Profile) (x y z a b c d : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v) (heighth : Link v d w)
    (j : Epoch) (hB : B j=1)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=1)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=1)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs w (fun i => portFamily i.val (E i))) :
    (q (at80 j ⟨34,by omega⟩)).hi=0 ∧
    (q (at80 j ⟨36,by omega⟩)).hi=0 ∧
    y (at80 j ⟨33,by omega⟩)=12+(p (at80 j ⟨38,by omega⟩)).hi ∧
    y (at80 j ⟨34,by omega⟩)=4+2*(p (at80 j ⟨38,by omega⟩)).hi ∧
    y (at80 j ⟨35,by omega⟩)=11+2*(p (at80 j ⟨38,by omega⟩)).hi ∧
    y (at80 j ⟨36,by omega⟩)=3+4*(p (at80 j ⟨38,by omega⟩)).hi ∧
    (r (at80 j ⟨32,by omega⟩)).lo=0 ∧
    (r (at80 j ⟨32,by omega⟩)).delay+(r (at80 j ⟨32,by omega⟩)).hi=
      6+(p (at80 j ⟨38,by omega⟩)).hi ∧
    r (at80 j ⟨33,by omega⟩)=(⟨1,0,0⟩ : Port) ∧
    (r (at80 j ⟨34,by omega⟩)).lo=0 ∧
    (r (at80 j ⟨34,by omega⟩)).delay=
      4+2*(p (at80 j ⟨38,by omega⟩)).hi+(r (at80 j ⟨34,by omega⟩)).hi ∧
    r (at80 j ⟨35,by omega⟩)=(⟨1,1,0⟩ : Port) := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  have h30 :=
    Rec0Rotation.CompactDonorHigh30Obstruction.patched_fifth_forces_low30
      B p q r s t x y z a hfirst hsecond hthird hfourth hfifth
      (fun i => (hsixth i).1) j
  obtain ⟨qh36,hy33,hy34,hy35,hy36,rl32,rd32,er33,rl34,rd34,er35,hpair⟩ :=
    patched_high34_high36_readout B p q r x y hfirst hsecond hthird hr
      j h30 h34 h36
  have htailr : Joined (z::a::b::c::d::cs) r (fun i => portFamily i.val (E i)) :=
    ⟨s,hfourth,⟨t,hfifth,⟨u,hsixth,⟨v,hseventh,⟨w,heighth,htail⟩⟩⟩⟩⟩
  have qh34 : (q (at80 j ⟨34,by omega⟩)).hi=0 := by
    by_cases hz : (q (at80 j ⟨34,by omega⟩)).hi=0
    · exact hz
    · exfalso
      have bound := (hthird (at80 j ⟨34,by omega⟩)).1.2.1
      have high34 : (q (at80 j ⟨34,by omega⟩)).hi=1 := by omega
      obtain ⟨_,er32,er33one⟩ := hpair high34
      have hj:=j.isLt
      have phase32 : (at80 j ⟨32,by omega⟩).val%4=0 := by
        dsimp only [at80]
        omega
      have successor : tick (at80 j ⟨32,by omega⟩)=at80 j ⟨33,by omega⟩ := by
        apply Fin.ext
        dsimp only [tick,at80]
        omega
      have moving : MovingNinePair r (at80 j ⟨32,by omega⟩) :=
        ⟨er32,by simpa only [successor] using er33one⟩
      exact moving_nine_pair_no_terminal_cap E (z::a::b::c::d::cs) r
        (at80 j ⟨32,by omega⟩) phase32 moving htailr
  refine ⟨qh34,qh36,?_,?_,hy35,hy36,rl32,?_,?_,?_,?_,er35⟩
  · simpa only [qh34,Nat.mul_zero,Nat.add_zero] using hy33
  · simpa only [qh34,Nat.mul_zero,Nat.add_zero] using hy34
  · simpa only [qh34,Nat.mul_zero,Nat.add_zero] using rd32
  · simpa only [qh34] using er33
  · simpa only [qh34] using rl34
  · simpa only [qh34,Nat.add_zero] using rd34

#print axioms patched_high34_high36_readout
#print axioms b_one_high34_high36_terminal_readout
end Rec0Rotation.CompactDonorHigh34High36
