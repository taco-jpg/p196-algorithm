import CompactDonorThirdWindow4044

namespace Rec0Rotation.CompactDonorBOneRightWindow
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorSecondWindow32
open Rec0Rotation.CompactDonorThirdWindow4044
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure RightReadout (q r : Profile) (z : Column) (j : Epoch) : Prop where
  coefficient39 : z (at80 j 39)=11
  coefficient40 : z (at80 j 40)=4
  coefficient41 : z (at80 j 41)=5+2*(q (at80 j 44)).hi
  coefficient42 : z (at80 j 42)=11+4*(q (at80 j 44)).hi
  coefficient43 : z (at80 j 43)=10+4*(q (at80 j 44)).hi
  coefficient44 : z (at80 j 44)=1+9*(q (at80 j 44)).hi
  port39 : r (at80 j 39)=(⟨1,1,0⟩ : Port)
  low40 : (r (at80 j 40)).lo=0
  delay40 : (r (at80 j 40)).delay+(r (at80 j 40)).hi=1+2*(q (at80 j 44)).hi
  port41 : r (at80 j 41)=(⟨0,1,0⟩ : Port)
  low42 : (r (at80 j 42)).lo=1
  delay42 : (r (at80 j 42)).delay=1+4*(q (at80 j 44)).hi+(r (at80 j 42)).hi
  port43 : r (at80 j 43)=(⟨1,(q (at80 j 44)).hi,0⟩ : Port)
  low44 : (r (at80 j 44)).lo=(q (at80 j 44)).hi
  exit44 : (r (at80 j 44)).delay+(r (at80 j 44)).hi+1=
    z (at80 j 45)+(q (at80 j 44)).hi
  carry44_bound : (q (at80 j 44)).hi≤1

private theorem local_right
    (q44 r39 r40 r41 r42 r43 r44 : Port)
    (z39 z40 z41 z42 z43 z44 z45 : Nat)
    (l44 : q44.lo=0) (d44 : q44.delay+q44.hi=1)
    (g39 : Step 3 (⟨1,1,0⟩ : Port) z39 z40 r39)
    (g40 : Step 0 (⟨0,0,4⟩ : Port) z40 z41 r40)
    (g41 : Step 1 (⟨0,0,0⟩ : Port) z41 z42 r41)
    (g42 : Step 2 (⟨0,1,9⟩ : Port) z42 z43 r42)
    (g43 : Step 3 (⟨1,1,0⟩ : Port) z43 z44 r43)
    (g44 : Step 0 q44 z44 z45 r44)
    (v39 : r39.hi≤1) (v40 : r40.hi≤1) (v41 : r41.hi≤1)
    (v42 : r42.hi≤1) (v43 : r43.hi≤1) (v44 : r44.hi≤1) :
    z39=11 ∧ z40=4 ∧ z41=5+2*q44.hi ∧ z42=11+4*q44.hi ∧
    z43=10+4*q44.hi ∧ z44=1+9*q44.hi ∧
    r39=(⟨1,1,0⟩ : Port) ∧ r40.lo=0 ∧ r40.delay+r40.hi=1+2*q44.hi ∧
    r41=(⟨0,1,0⟩ : Port) ∧ r42.lo=1 ∧ r42.delay=1+4*q44.hi+r42.hi ∧
    r43=(⟨1,q44.hi,0⟩ : Port) ∧ r44.lo=q44.hi ∧
    r44.delay+r44.hi+1=z45+q44.hi ∧ q44.hi≤1 := by
  have b44:=g44.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
    at g39 g40 g41 g42 g43 g44
  have e40 : z40=4 := by omega
  have e44 : z44=1+9*q44.hi := by omega
  have e43 : z43=10+4*q44.hi := by
    have sourceBit : q44.hi=0 ∨ q44.hi=1 := by omega
    have targetBit : r43.hi=0 ∨ r43.hi=1 := by omega
    rcases sourceBit with hs0 | hs1 <;>
      rcases targetBit with ht0 | ht1 <;> omega
  have e42 : z42=11+4*q44.hi := by omega
  have e41 : z41=5+2*q44.hi := by omega
  have e39 : z39=11 := by omega
  have p39 : r39=(⟨1,1,0⟩ : Port) :=
    third4044PortEq r39 1 1 0 (by omega) (by omega) (by omega)
  have p41 : r41=(⟨0,1,0⟩ : Port) :=
    third4044PortEq r41 0 1 0 (by omega) (by omega) (by omega)
  have p43 : r43=(⟨1,q44.hi,0⟩ : Port) :=
    third4044PortEq r43 1 q44.hi 0 (by omega) (by omega) (by omega)
  exact ⟨e39,e40,e41,e42,e43,e44,p39,by omega,by omega,p41,
    by omega,by omega,p43,by omega,by omega,b44⟩

theorem b_one_low42_right_window
    (B : Branches) (p q r : Profile) (y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hr : ∀ i : Time, Valid i.val (r i))
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port))
    (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p))
    (hzero : (p (at80 j 42)).hi=0) :
    RightReadout q r z j := by
  obtain ⟨q40,_,q42⟩:=b_one_third_carry_window
    B p q r y z hfirst hsecond hthird hr j hB hp44 a b c hp
  have eq40 : q (at80 j 40)=(⟨0,0,4⟩ : Port) := by
    simpa only [hzero,Nat.mul_zero,Nat.add_zero] using q40
  have eq42 : q (at80 j 42)=(⟨0,1,9⟩ : Port) := q42 hzero
  rcases b_one_third_window B p q r y z hfirst hsecond hthird j hB hp44 with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,q41,_,_,q43,q44l,q44d,_,_,_,_,_⟩
  have eq41 : q (at80 j 41)=(⟨0,0,0⟩ : Port) := by
    simpa only [hzero] using q41
  have win:=next_link_window p q r y z hsecond hthird j a b c hp
  have eq39 : q (at80 j 39)=(⟨1,1,0⟩ : Port) := win.odd39
  have hphase39 : ((39 : Fin 80).val%4)=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have g39 : Step 3 (q (at80 j 39)) (z (at80 j 39))
      (z (at80 j 40)) (r (at80 j 39)) := by
    simpa only [hphase39] using
      (third4044LinkAt q r z hthird j (39 : Fin 80) (40 : Fin 80) (by rfl))
  have hphase40 : ((40 : Fin 80).val%4)=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have g40 : Step 0 (q (at80 j 40)) (z (at80 j 40))
      (z (at80 j 41)) (r (at80 j 40)) := by
    simpa only [hphase40] using
      (third4044LinkAt q r z hthird j (40 : Fin 80) (41 : Fin 80) (by rfl))
  have hphase41 : ((41 : Fin 80).val%4)=1 := by
    change (41 : Nat)%4=1
    decide +kernel
  have g41 : Step 1 (q (at80 j 41)) (z (at80 j 41))
      (z (at80 j 42)) (r (at80 j 41)) := by
    simpa only [hphase41] using
      (third4044LinkAt q r z hthird j (41 : Fin 80) (42 : Fin 80) (by rfl))
  have hphase42 : ((42 : Fin 80).val%4)=2 := by
    change (42 : Nat)%4=2
    decide +kernel
  have g42 : Step 2 (q (at80 j 42)) (z (at80 j 42))
      (z (at80 j 43)) (r (at80 j 42)) := by
    simpa only [hphase42] using
      (third4044LinkAt q r z hthird j (42 : Fin 80) (43 : Fin 80) (by rfl))
  have hphase43 : ((43 : Fin 80).val%4)=3 := by
    change (43 : Nat)%4=3
    decide +kernel
  have g43 : Step 3 (q (at80 j 43)) (z (at80 j 43))
      (z (at80 j 44)) (r (at80 j 43)) := by
    simpa only [hphase43] using
      (third4044LinkAt q r z hthird j (43 : Fin 80) (44 : Fin 80) (by rfl))
  have hphase44 : ((44 : Fin 80).val%4)=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have g44 : Step 0 (q (at80 j 44)) (z (at80 j 44))
      (z (at80 j 45)) (r (at80 j 44)) := by
    simpa only [hphase44] using
      (third4044LinkAt q r z hthird j (44 : Fin 80) (45 : Fin 80) (by rfl))
  rw [eq39] at g39
  rw [eq40] at g40
  rw [eq41] at g41
  rw [eq42] at g42
  rw [q43] at g43
  obtain ⟨c39,c40,c41,c42,c43,c44,p39,l40,d40,p41,l42,d42,p43,l44,d44,b44⟩ :=
    local_right (l44 := q44l) (d44 := q44d)
      (g39 := g39) (g40 := g40) (g41 := g41)
      (g42 := g42) (g43 := g43) (g44 := g44)
      (v39 := (hr (at80 j 39)).2.1) (v40 := (hr (at80 j 40)).2.1)
      (v41 := (hr (at80 j 41)).2.1) (v42 := (hr (at80 j 42)).2.1)
      (v43 := (hr (at80 j 43)).2.1) (v44 := (hr (at80 j 44)).2.1)
  exact ⟨c39,c40,c41,c42,c43,c44,p39,l40,d40,p41,l42,d42,p43,l44,d44,b44⟩

theorem b_one_five_links_right_window
    (B : Branches) (p q r s t : Profile) (y z w v : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hfourth : Link r w s) (hfifth : Link s v t)
    (j : Epoch) (hB : B j=1)
    (hp44 : p (at80 j 44)=(⟨0,0,6⟩ : Port))
    (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p)) :
    RightReadout q r z j := by
  have hzero:=(b_one_five_links_low42 B p q r s t y z w v
    hfirst hsecond hthird hfourth hfifth j hB hp44 a b c hp).1
  exact b_one_low42_right_window B p q r y z hfirst hsecond hthird
    (fun i => (hfourth i).1) j hB hp44 a b c hp hzero

#print axioms b_one_low42_right_window
#print axioms b_one_five_links_right_window
end Rec0Rotation.CompactDonorBOneRightWindow
