import CompactDonorHigh34High36

/-! A further exact restriction in the same high34/high36 donor arm.
The original third and fourth columns share every coefficient used below. -/
namespace Rec0Rotation.CompactDonorHigh34High36GrowCarry
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorSecondWindow32Actual
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorHigh34High36
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_zero_grow_carry_contradiction
    (c : Nat) (bc : c≤1)
    (q36 q38 r32 r34 r36 r37 r38 r39 s32 s33 s34 s35 s36 : Port)
    (y37 y38 y39 y40 z32 z33 z34 z35 z36 z37 : Nat)
    (lq36 : q36.lo=1) (hq36 : q36.hi=0) (dq36 : q36.delay=4+4*c)
    (lq38 : q38.lo=c) (dq38 : q38.delay+q38.lo=3+q38.hi)
    (lr32 : r32.lo=0) (dr32 : r32.delay+r32.hi=6+c)
    (lr34 : r34.lo=0) (hr34 : r34.hi=0) (dr34 : r34.delay=4+2*c)
    (t36 : Step 0 q36 (3+4*c) y37 r36)
    (t37 : Step 1 (⟨1,c,0⟩ : Port) y37 y38 r37)
    (t38 : Step 2 q38 y38 y39 r38)
    (t39 : Step 3 (⟨1,1,0⟩ : Port) y39 y40 r39)
    (f32 : Step 0 r32 z32 z33 s32)
    (f33 : Step 1 (⟨1,0,0⟩ : Port) z33 z34 s33)
    (f34 : Step 2 r34 z34 z35 s34)
    (f35 : Step 3 (⟨1,1,0⟩ : Port) z35 z36 s35)
    (f36 : Step 0 r36 z36 z37 s36)
    (br37 : r37.hi≤1) (br38 : r38.hi≤1) (br39 : r39.hi≤1)
    (bs32 : s32.hi≤1) (bs33 : s33.hi≤1) (bs34 : s34.hi≤1)
    (bs35 : s35.hi≤1) (bs36 : s36.hi≤1) : False := by
  obtain ⟨_,_,_,_,_,bl36,e3_36,b3_36,_,_⟩ :=
    high3436Delete 0 _ _ _ _ t36 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,bl37,_,e3_37,ll3_37,ul3_37,lh3_37,uh3_37⟩ :=
    high3436Odd 1 _ _ _ _ t37 (by rfl) (by rfl)
  obtain ⟨_,bq38,_,_,_,bl38,_,e3_38,b3_38,ll3_38,ul3_38⟩ :=
    high3436Grow 2 _ _ _ _ t38 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lh3_39,_⟩ :=
    high3436Odd 3 _ _ _ _ t39 (by rfl) (by rfl)
  obtain ⟨_,bh32,_,_,_,bslo32,e4_32,b4_32,lh4_32,uh4_32⟩ :=
    high3436Delete 0 _ _ _ _ f32 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,bslo33,_,e4_33,ll4_33,ul4_33,_,uh4_33⟩ :=
    high3436Odd 1 _ _ _ _ f33 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,bslo34,ds34,e4_34,b4_34,ll4_34,ul4_34⟩ :=
    high3436Grow 2 _ _ _ _ f34 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,bslo35,_,e4_35,ll4_35,ul4_35,_,_⟩ :=
    high3436Odd 3 _ _ _ _ f35 (by rfl) (by rfl)
  obtain ⟨_,bh36,bd36,_,_,bslo36,e4_36,b4_36,lh4_36,uh4_36⟩ :=
    high3436Delete 0 _ _ _ _ f36 (by rfl) (by rfl)
  clear t36 t37 t38 t39 f32 f33 f34 f35 f36
  change 2*y37+1+r37.hi=10*r37.lo+10*c+y38 at e3_37
  change 10*r37.lo≤y37+1 at ll3_37
  change y37+1≤10*r37.lo+9 at ul3_37
  change 10*c≤y37+r37.hi at lh3_37
  change y37+r37.hi≤10*c+9 at uh3_37
  change 10*1≤y39+r39.hi at lh3_39
  change 2*z33+1+s33.hi=10*s33.lo+10*0+z34 at e4_33
  change 10*s33.lo≤z33+1 at ll4_33
  change z33+1≤10*s33.lo+9 at ul4_33
  change z33+s33.hi≤10*0+9 at uh4_33
  change 2*z35+1+s35.hi=10*s35.lo+10*1+z36 at e4_35
  change 10*s35.lo≤z35+1 at ll4_35
  change z35+1≤10*s35.lo+9 at ul4_35
  have same32 : s32.lo=r32.hi := by omega
  have lower33 : 5≤z33 := by omega
  have upper34 : z34≤9 := by omega
  have nine33 : z33=9 := by omega
  have nine34 : z34=9 := by omega
  have out35 : z35=13+2*c := by omega
  have low35 : s35.lo=1 := by omega
  have out36 : z36=7+4*c+s35.hi := by omega
  have low36 : r36.lo=0 := by omega
  by_cases hz : c=0
  · have upperDelay : r36.delay≤6 := by omega
    have lowerDelay : 7≤r36.delay := by omega
    omega
  · have hc : c=1 := by omega
    have delayChoice : r36.delay=1 ∨ r36.delay=2 := by omega
    have high36 : r36.hi=1 := by omega
    have coefficient37 : y37=9 ∨ y37=10 := by omega
    have low37 : r37.lo=1 := by omega
    have small38 : y38≤2 := by omega
    have zeroHigh38 : q38.hi=0 := by omega
    have zeroLow38 : r38.lo=0 := by omega
    have small39 : y39≤5 := by omega
    omega

/-- The same finite terminal cap forces the actual third-target growing carry. -/
theorem b_one_high34_high36_terminal_high_r34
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
    (r (at80 j ⟨34,by omega⟩)).hi=1 := by
  obtain ⟨qh34,qh36,hy33,hy34,hy35,hy36,rl32,rd32,eq33,rl34,rd34,eq35⟩ :=
    b_one_high34_high36_terminal_readout
      B p q r s t u v w x y z a b c d
      hfirst hsecond hthird hfourth hfifth hsixth hseventh heighth
      j hB h34 h36 E cs htail
  obtain ⟨k34,k36,k38,hk34,hk36,hk38,hp,hw⟩ :=
    donor_second_window B p q x hfirst hsecond (fun i => (hthird i).1) j
  have qr36 : readProfile j q 36=q (at80 j ⟨36,by omega⟩) :=
    lowThirtyProfileAt j q ⟨36,by omega⟩
  have qr37 : readProfile j q 37=q (at80 j ⟨37,by omega⟩) :=
    lowThirtyProfileAt j q ⟨37,by omega⟩
  have qr38 : readProfile j q 38=q (at80 j ⟨38,by omega⟩) :=
    lowThirtyProfileAt j q ⟨38,by omega⟩
  have qr39 : readProfile j q 39=q (at80 j ⟨39,by omega⟩) :=
    lowThirtyProfileAt j q ⟨39,by omega⟩
  have lq36 : (q (at80 j ⟨36,by omega⟩)).lo=1 := by
    simpa only [qr36,hk36,h36] using hw.low36
  have dq36 : (q (at80 j ⟨36,by omega⟩)).delay=
      4+4*(p (at80 j ⟨38,by omega⟩)).hi := by
    have h:=hw.delay36
    rw [qr36,hk36,hk38,h36,qh36] at h
    omega
  have eq37 : q (at80 j ⟨37,by omega⟩)=
      (⟨1,(p (at80 j ⟨38,by omega⟩)).hi,0⟩ : Port) := by
    simpa only [qr37,hk38] using hw.odd37
  have lq38 : (q (at80 j ⟨38,by omega⟩)).lo=
      (p (at80 j ⟨38,by omega⟩)).hi := by
    simpa only [qr38,hk38] using hw.low38
  have dq38 : (q (at80 j ⟨38,by omega⟩)).delay+
      (q (at80 j ⟨38,by omega⟩)).lo=
      3+(q (at80 j ⟨38,by omega⟩)).hi := by
    simpa only [qr38] using hw.delay38
  have eq39 : q (at80 j ⟨39,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    simpa only [qr39] using hw.odd39
  by_cases hh : (r (at80 j ⟨34,by omega⟩)).hi=1
  · exact hh
  · exfalso
    have bound := (hfourth (at80 j ⟨34,by omega⟩)).1.2.1
    have hz : (r (at80 j ⟨34,by omega⟩)).hi=0 := by omega
    have dr34 : (r (at80 j ⟨34,by omega⟩)).delay=
        4+2*(p (at80 j ⟨38,by omega⟩)).hi := by
      simpa only [hz,Nat.add_zero] using rd34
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
    have phase37 : (⟨37,by omega⟩ : Fin 80).val%4=1 := by
      change (37 : Nat)%4=1
      decide +kernel
    have phase38 : (⟨38,by omega⟩ : Fin 80).val%4=2 := by
      change (38 : Nat)%4=2
      decide +kernel
    have phase39 : (⟨39,by omega⟩ : Fin 80).val%4=3 := by
      change (39 : Nat)%4=3
      decide +kernel
    have t36 := lowThirtyLinkAt _ _ _ hthird j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
    have t37 := lowThirtyLinkAt _ _ _ hthird j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
    have t38 := lowThirtyLinkAt _ _ _ hthird j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
    have t39 := lowThirtyLinkAt _ _ _ hthird j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
    have f32 := lowThirtyLinkAt _ _ _ hfourth j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl)
    have f33 := lowThirtyLinkAt _ _ _ hfourth j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl)
    have f34 := lowThirtyLinkAt _ _ _ hfourth j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
    have f35 := lowThirtyLinkAt _ _ _ hfourth j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
    have f36 := lowThirtyLinkAt _ _ _ hfourth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
    simp only [phase36,hy36] at t36
    simp only [phase37,eq37] at t37
    simp only [phase38] at t38
    simp only [phase39,eq39] at t39
    simp only [phase32] at f32
    simp only [phase33,eq33] at f33
    simp only [phase34] at f34
    simp only [phase35,eq35] at f35
    simp only [phase36] at f36
    exact local_zero_grow_carry_contradiction
      (bc := (hsecond (at80 j ⟨38,by omega⟩)).1.2.1)
      (lq36 := lq36) (hq36 := qh36) (dq36 := dq36)
      (lq38 := lq38) (dq38 := dq38)
      (lr32 := rl32) (dr32 := rd32) (lr34 := rl34) (hr34 := hz) (dr34 := dr34)
      (t36 := t36) (t37 := t37) (t38 := t38) (t39 := t39)
      (f32 := f32) (f33 := f33) (f34 := f34) (f35 := f35) (f36 := f36)
      (br37 := (hfourth (at80 j ⟨37,by omega⟩)).1.2.1)
      (br38 := (hfourth (at80 j ⟨38,by omega⟩)).1.2.1)
      (br39 := (hfourth (at80 j ⟨39,by omega⟩)).1.2.1)
      (bs32 := (hfifth (at80 j ⟨32,by omega⟩)).1.2.1)
      (bs33 := (hfifth (at80 j ⟨33,by omega⟩)).1.2.1)
      (bs34 := (hfifth (at80 j ⟨34,by omega⟩)).1.2.1)
      (bs35 := (hfifth (at80 j ⟨35,by omega⟩)).1.2.1)
      (bs36 := (hfifth (at80 j ⟨36,by omega⟩)).1.2.1)

#print axioms b_one_high34_high36_terminal_high_r34
end Rec0Rotation.CompactDonorHigh34High36GrowCarry
