import Lean
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
A local actual-orbit restriction on the five-column family
[18,4+9*a,5+9*b,4,9]. The second source bit is zero.
All predecessor steps use the same actual witness and complete map.
No finite inverse evaluator or native computation is used in this source.
-/
namespace Actual196EighteenFourThirteenSecondBit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_nine_small_second
    (v : Nat) (p s : List Nat) (hv : v<8)
    (h : OverflowTail (v::p) s 18 1 1) : False := by
  obtain ⟨a,z,r,_hs,_ha,hz,_hy,hemit,_tail⟩ := overflow_uncons h
  have hdelay : 8≤lowDigit 18 z := by
    unfold SevenColumn.lowDigit
    omega
  omega

private theorem growing_four_thirteen_eight_zero
    (s : List Nat) (h : OverflowTail [13,8,0] s 13 1 1) : False := by
  obtain ⟨a,p,r1,_hs0,ha,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨b,q,r2,_hs1,hb,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  have hp1 : p=1 := by
    have hlow : lowDigit a 1≤9 := by unfold SevenColumn.lowDigit; omega
    have hdelay : lowDigit 13 p=3+p := by
      unfold SevenColumn.lowDigit
      omega
    omega
  have ha18 : a=18 := by
    rw [hp1] at hv0 hy1
    simp only [SevenColumn.lowDigit,SevenColumn.carry,
      Nat.reduceAdd,Nat.reduceMod] at hv0 hy1
    omega
  have hq0 : q=0 := by
    rw [ha18] at hv1
    change 8=lowDigit b 1+lowDigit 18 q at hv1
    have hdelay : lowDigit 18 q=8+q := by
      unfold SevenColumn.lowDigit
      omega
    omega
  have hb9 : b=9 := by
    rw [ha18,hq0] at hv1
    simp only [SevenColumn.carry,SevenColumn.lowDigit,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hv1
    omega
  rw [ha18,hb9,hq0] at tail1
  change OverflowTail [0] r2 9 1 0 at tail1
  obtain ⟨c,z,r3,_hs2,_hc,hz,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hz0 : z=0 := by
    unfold SevenColumn.carry at hy2
    omega
  rw [hz0] at hv2
  have hdelay : lowDigit 9 0=9 := rfl
  rw [hdelay] at hv2
  omega

private theorem nongrowing_four_thirteen_eight_zero
    (s : List Nat) (h : NoOverflow [4,13,8,0] s 0 0) : False := by
  obtain ⟨a,p,r1,_hs0,ha,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hap : a=2 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨ha2,hp0⟩
  rw [ha2,hp0] at tail0
  change NoOverflow [13,8,0] r1 0 0 at tail0
  obtain ⟨b,q,r2,_hs1,hb,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hbq : b=6 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hb6,hq1⟩
  rw [hb6,hq1] at tail1
  change NoOverflow [8,0] r2 0 1 at tail1
  obtain ⟨c,r,r3,_hs2,hc,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hcr : c=14 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hc14,hr0⟩
  rw [hc14,hr0] at tail2
  change NoOverflow [0] r3 1 0 at tail2
  obtain ⟨d,z,r4,_hs3,hd,hz,hy3,hv3,_tail3⟩ := nongrowing_uncons tail2
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
  omega

private theorem growing_four_eleven_three
    (p s : List Nat) (h : OverflowTail (11::3::p) s 13 1 1) : False := by
  obtain ⟨a,z,r1,_hs0,ha,hz,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨b,r,r2,_hs1,_hb,hr,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨heq,hcarry⟩ := growing_source_balance
    4 7 1 a z r (by decide) (by decide) (by decide)
    ha hz hr hy0 hv0 hy1
  rw [hcarry,heq] at hv1
  rw [heq] at hy1
  have hbnd := growing_output_bounds 7 z 3 b r hz hr hy1 hv1
  omega

private theorem growing_one_two_fifteen
    (p s : List Nat) (h : OverflowTail (2::15::p) s 10 1 1) : False := by
  obtain ⟨a,z,r1,_hs0,ha,hz,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨b,r,r2,_hs1,_hb,hr,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨heq,hcarry⟩ := growing_source_balance
    1 1 1 a z r (by decide) (by decide) (by decide)
    ha hz hr hy0 hv0 hy1
  rw [hcarry,heq] at hv1
  rw [heq] at hy1
  have hbnd := growing_output_bounds 1 z 15 b r hz hr hy1 hv1
  omega

private theorem growing_two_five_eleven_ten_zero
    (s : List Nat) (h : OverflowTail [5,11,10,0] s 11 1 1) : False := by
  obtain ⟨a,p,r1,_hs0,ha,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨b,q,r2,_hs1,hb,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨c,r,r3,_hs2,hc,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨d,z,r4,_hs3,_hd,hz,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨haeq,halow⟩ := growing_source_balance
    2 3 1 a p q (by decide) (by decide) (by decide)
    ha hp hq hy0 hv0 hy1
  rw [halow,haeq] at hv1
  rw [haeq] at hy1
  obtain ⟨hbeq,hblow⟩ := growing_source_balance
    3 8 p b q r (by decide) (by decide) hp hb hq hr hy1 hv1 hy2
  rw [halow,hblow,hbeq] at hv2
  rw [hbeq] at hy2
  obtain ⟨hceq,hclow⟩ := growing_source_balance
    8 2 q c r z (by decide) (by decide) hq hc hr hz hy2 hv2 hy3
  rw [halow,hblow,hclow,hceq] at hv3
  rw [hceq] at hy3
  have hbnd := growing_output_bounds 2 r 0 d z hr hz hy3 hv3
  omega

private theorem ng_eighteen_four_fourteen_four_nine (s : List Nat)
    (h : NoOverflow [18,4,14,4,9] s 0 0) :
    s=[9,2,7,2,4] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=9 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [4,14,4,9] r1 0 0 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=2 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [14,4,9] r2 0 0 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=7 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,hb2⟩
  rw [he2,hb2] at tail2
  change NoOverflow [4,9] r3 0 0 at tail2
  obtain ⟨a3,z3,r4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hpair3 : a3=2 ∧ z3=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨he3,hb3⟩
  rw [he3,hb3] at tail3
  change NoOverflow [9] r4 0 0 at tail3
  obtain ⟨a4,z4,r5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hpair4 : a4=4 ∧ z4=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hpair4 with ⟨he4,hb4⟩
  rw [he4,hb4] at tail4
  change NoOverflow [] r5 0 1 at tail4
  have hnil : r5=[] := by cases tail4; rfl
  rw [hs0,hs1,hs2,hs3,hs4,hnil,he0,he1,he2,he3,he4]

private theorem ng_nine_two_seven_two_four (s : List Nat)
    (h : NoOverflow [9,2,7,2,4] s 0 0) :
    s=[4,11,3,1,2] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=4 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [2,7,2,4] r1 0 1 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=11 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [7,2,4] r2 1 0 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=3 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,hb2⟩
  rw [he2,hb2] at tail2
  change NoOverflow [2,4] r3 0 0 at tail2
  obtain ⟨a3,z3,r4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hpair3 : a3=1 ∧ z3=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨he3,hb3⟩
  rw [he3,hb3] at tail3
  change NoOverflow [4] r4 0 0 at tail3
  obtain ⟨a4,z4,r5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hpair4 : a4=2 ∧ z4=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hpair4 with ⟨he4,hb4⟩
  rw [he4,hb4] at tail4
  change NoOverflow [] r5 0 0 at tail4
  have hnil : r5=[] := by cases tail4; rfl
  rw [hs0,hs1,hs2,hs3,hs4,hnil,he0,he1,he2,he3,he4]

private theorem ng_four_eleven_three_one_two (s : List Nat)
    (h : NoOverflow [4,11,3,1,2] s 0 0) :
    s=[2,5,11,10,0] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=2 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [11,3,1,2] r1 0 0 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=5 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [3,1,2] r2 0 1 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=11 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,hb2⟩
  rw [he2,hb2] at tail2
  change NoOverflow [1,2] r3 1 1 at tail2
  obtain ⟨a3,z3,r4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hpair3 : a3=10 ∧ z3=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨he3,hb3⟩
  rw [he3,hb3] at tail3
  change NoOverflow [2] r4 1 0 at tail3
  obtain ⟨a4,z4,r5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hpair4 : a4=0 ∧ z4=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hpair4 with ⟨he4,hb4⟩
  rw [he4,hb4] at tail4
  change NoOverflow [] r5 0 1 at tail4
  have hnil : r5=[] := by cases tail4; rfl
  rw [hs0,hs1,hs2,hs3,hs4,hnil,he0,he1,he2,he3,he4]

private theorem ng_two_five_eleven_ten_zero (s : List Nat)
    (h : NoOverflow [2,5,11,10,0] s 0 0) :
    s=[1,2,15,14,9] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=1 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [5,11,10,0] r1 0 0 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=2 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [11,10,0] r2 0 1 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=15 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,hb2⟩
  rw [he2,hb2] at tail2
  change NoOverflow [10,0] r3 1 1 at tail2
  obtain ⟨a3,z3,r4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hpair3 : a3=14 ∧ z3=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨he3,hb3⟩
  rw [he3,hb3] at tail3
  change NoOverflow [0] r4 1 1 at tail3
  obtain ⟨a4,z4,r5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hpair4 : a4=9 ∧ z4=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hpair4 with ⟨he4,hb4⟩
  rw [he4,hb4] at tail4
  change NoOverflow [] r5 1 1 at tail4
  have hnil : r5=[] := by cases tail4; rfl
  rw [hs0,hs1,hs2,hs3,hs4,hnil,he0,he1,he2,he3,he4]

private theorem ng_eighteen_thirteen_fourteen_four (s : List Nat)
    (h : NoOverflow [18,13,14,4] s 0 0) :
    s=[9,6,17,1] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=9 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [13,14,4] r1 0 0 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=6 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [14,4] r2 0 1 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=17 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,hb2⟩
  rw [he2,hb2] at tail2
  change NoOverflow [4] r3 1 0 at tail2
  obtain ⟨a3,z3,r4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hpair3 : a3=1 ∧ z3=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨he3,hb3⟩
  rw [he3,hb3] at tail3
  change NoOverflow [] r4 0 1 at tail3
  have hnil : r4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,he0,he1,he2,he3]

private theorem ng_nine_six_seventeen_one (s : List Nat)
    (h : NoOverflow [9,6,17,1] s 0 0) :
    s=[4,13,8,0] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=4 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [6,17,1] r1 0 1 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=13 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [17,1] r2 1 0 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=8 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,hb2⟩
  rw [he2,hb2] at tail2
  change NoOverflow [1] r3 0 0 at tail2
  obtain ⟨a3,z3,r4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hpair3 : a3=0 ∧ z3=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨he3,hb3⟩
  rw [he3,hb3] at tail3
  change NoOverflow [] r4 0 1 at tail3
  have hnil : r4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,he0,he1,he2,he3]

/- The five-column relation uses the same actual-predecessor construction as
the accepted four-column helper; only the retained prefix length is extended. -/
private theorem actual_nongrowing_five_relation
    (t L u v w x y : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[u,v,w,x,y])
    (hmode : ∀ q K, Admissible K q → 5≤K →
      wordPrefix (nextColumns q K) 5=[u,v,w,x,y] →
      DecimalDigits.carry q K=0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      NoOverflow [u,v,w,x,y] (wordPrefix (columnSum e K) 5) 0 0 := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change (∀ i, i<L → nextColumns q K i=columnSum d L i) at hcols
  change nextWidth q K=L at hwidth
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  have hip : wordPrefix (nextColumns q K) 5=[u,v,w,x,y] := by
    calc
      wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d L) 5 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3,nextColumns q K 4]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,
            columnSum d L 3,columnSum d L 4]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega)]
      _ = [u,v,w,x,y] := hp
  have ho := hmode q K ha hK hip
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
    rw [if_pos ho] at hwidth
    exact hwidth
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 5 [u,v,w,x,y] ha hK ho hip⟩

private theorem actual_four_thirteen_eight_zero
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,13,8,0]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[4,13,8,0] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 4 [13,8,0] (by decide) (by decide)
      growing_four_thirteen_eight_zero q K ha hK hip
  obtain ⟨e,K,_he,_hKL,_hwidth,_hcols,_ho,rel⟩ :=
    actual_nongrowing_four_relation t L 4 13 8 0 d hL hd hp hmode
  exact nongrowing_four_thirteen_eight_zero _ rel

private theorem actual_one_two_fifteen
    (t L F : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,2,15,F]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[1,2,15,F] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 1 [2,15,F] (by decide) (by decide)
      (growing_one_two_fifteen [F]) q K ha hK hip
  obtain ⟨e,K,he,_hKL,_hwidth,_hcols,_ho,rel⟩ :=
    actual_nongrowing_four_relation t L 1 2 15 F d hL hd hp hmode
  obtain ⟨a,z,r,hs,ha,hz,hy,hv,_tail⟩ := nongrowing_uncons rel
  have ha0 : a=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy hv
    omega
  have haHead : columnSum e K 0=a :=
    congrArg (fun xs : List Nat => xs.headD 0) hs
  have heAdmissible := canonical_admissible _ _ _ he
  have hpositive : 0<columnSum e K 0 := heAdmissible.2.1
  omega

private theorem actual_two_five_eleven_ten_zero
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[2,5,11,10,0]) : False := by
  have hmode : ∀ q K, Admissible K q → 5≤K →
      wordPrefix (nextColumns q K) 5=[2,5,11,10,0] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 2 [5,11,10,0] (by decide) (by decide)
      growing_two_five_eleven_ten_zero q K ha hK hip
  obtain ⟨e,K,he,hKL,_hwidth,_hcols,_ho,rel⟩ :=
    actual_nongrowing_five_relation t L 2 5 11 10 0 d hL hd hp hmode
  have he5 := ng_two_five_eleven_ten_zero _ rel
  have he4 := congrArg (fun xs : List Nat => xs.take 4) he5
  change wordPrefix (columnSum e K) 4=[1,2,15,14] at he4
  exact actual_one_two_fifteen (t-1) K 14 e (by omega) he he4

private theorem actual_four_eleven_three_one_two
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,11,3,1,2]) : False := by
  have hmode : ∀ q K, Admissible K q → 5≤K →
      wordPrefix (nextColumns q K) 5=[4,11,3,1,2] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 4 [11,3,1,2] (by decide) (by decide)
      (growing_four_eleven_three [1,2]) q K ha hK hip
  obtain ⟨e,K,he,hKL,_hwidth,_hcols,_ho,rel⟩ :=
    actual_nongrowing_five_relation t L 4 11 3 1 2 d hL hd hp hmode
  have he5 := ng_four_eleven_three_one_two _ rel
  exact actual_two_five_eleven_ten_zero (t-1) K e (by omega) he he5

private theorem actual_nine_two_seven_two_four
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[9,2,7,2,4]) : False := by
  have hmode : ∀ q K, Admissible K q → 5≤K →
      wordPrefix (nextColumns q K) 5=[9,2,7,2,4] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 9 [2,7,2,4] (by decide) (by decide)
      (fun s h => growing_nine_small_second 2 [7,2,4] s (by decide) h) q K ha hK hip
  obtain ⟨e,K,he,hKL,_hwidth,_hcols,_ho,rel⟩ :=
    actual_nongrowing_five_relation t L 9 2 7 2 4 d hL hd hp hmode
  have he5 := ng_nine_two_seven_two_four _ rel
  exact actual_four_eleven_three_one_two (t-1) K e (by omega) he he5

private theorem actual_eighteen_four_fourteen_four_nine
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[18,4,14,4,9]) : False := by
  have hmode : ∀ q K, Admissible K q → 5≤K →
      wordPrefix (nextColumns q K) 5=[18,4,14,4,9] →
      DecimalDigits.carry q K=0 := by
    intro q K ha _hK hip
    have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
    change nextColumns q K 0=18 at hhead
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,_hwidth,_hcols,_ho,rel⟩ :=
    actual_nongrowing_five_relation t L 18 4 14 4 9 d hL hd hp hmode
  have he5 := ng_eighteen_four_fourteen_four_nine _ rel
  exact actual_nine_two_seven_two_four (t-1) K e (by omega) he he5

private theorem actual_nine_six_seventeen_one
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[9,6,17,1]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[9,6,17,1] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 9 [6,17,1] (by decide) (by decide)
      (fun s h => growing_nine_small_second 6 [17,1] s (by decide) h) q K ha hK hip
  obtain ⟨e,K,he,hKL,_hwidth,_hcols,_ho,rel⟩ :=
    actual_nongrowing_four_relation t L 9 6 17 1 d hL hd hp hmode
  have he4 := ng_nine_six_seventeen_one _ rel
  exact actual_four_thirteen_eight_zero (t-1) K e (by omega) he he4

private theorem actual_eighteen_thirteen_fourteen_four
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[18,13,14,4]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[18,13,14,4] →
      DecimalDigits.carry q K=0 := by
    intro q K ha _hK hip
    have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
    change nextColumns q K 0=18 at hhead
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,_hwidth,_hcols,_ho,rel⟩ :=
    actual_nongrowing_four_relation t L 18 13 14 4 d hL hd hp hmode
  have he4 := ng_eighteen_thirteen_fourteen_four _ rel
  exact actual_nine_six_seventeen_one (t-1) K e (by omega) he he4

theorem actual_eighteen_fourth_four_second_bit_zero
    (t L a b : Nat) (d : Nat → Nat)
    (hL : 6≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[18,4+9*a,5+9*b,4,9]) :
    b=0 := by
  by_cases hb0 : b=0
  · exact hb0
  · have hb1 : b=1 := by omega
    by_cases ha0 : a=0
    · subst b
      subst a
      exact False.elim
        (actual_eighteen_four_fourteen_four_nine t L d hL hd hp)
    · have ha1 : a=1 := by omega
      subst b
      subst a
      have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
      change wordPrefix (columnSum d L) 4=[18,13,14,4] at hp4
      exact False.elim
        (actual_eighteen_thirteen_fourteen_four t L d (by omega) hd hp4)

#print axioms actual_eighteen_fourth_four_second_bit_zero

end Actual196EighteenFourThirteenSecondBit
