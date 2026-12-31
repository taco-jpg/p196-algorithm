import Lean
import P196.Actual196EighteenFourThirteenSecondBit
import P196.Actual196FiveThirteenZeroObstruction

/-!
The low-first-bit four-prefix [18,4,5,4] has no actual orbit-196 witness
at width at least six. Every predecessor is the same canonical predecessor
supplied by the complete actual map. The source-zero and source-nine cases
in the growing branch are retained through their final reverse port.
No inverse evaluator or native computation is used in this source.
The imported private helpers are reused by their exact Lean identifiers.
-/
namespace Actual196EighteenFourFiveFourObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "lowFirstPrevious%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FiveThirteenZeroObstruction
    (`Actual196FiveThirteenZeroObstruction ++ n.getId)))

macro "lowFirstSecondBit%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196EighteenFourThirteenSecondBit
    (`Actual196EighteenFourThirteenSecondBit ++ n.getId)))

private theorem growing_one_nine_small_third
    (b : Nat) (s : List Nat) (hb : b<2)
    (h : OverflowTail [9,b] s 10 1 1) : False := by
  obtain ⟨a,z,r1,_hs0,ha,hz,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨c,r,r2,_hs1,_hc,hr,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨heq,hcarry⟩ := growing_source_balance
    1 8 1 a z r (by decide) (by decide) (by decide)
    ha hz hr hy0 hv0 hy1
  rw [hcarry,heq] at hv1
  rw [heq] at hy1
  have hbound := growing_output_bounds 8 z b c r hz hr hy1 hv1
  omega

private theorem growing_two_large_second
    (v : Nat) (p s : List Nat) (hv : 13≤v)
    (h : OverflowTail (v::p) s 11 1 1) : False := by
  obtain ⟨a,z,r,_hs,_ha,hz,hy,hemit,_tail⟩ := overflow_uncons h
  have hbound := growing_output_bounds 2 1 v a z (by decide) hz hy hemit
  omega

private theorem growing_five_sixteen
    (p s : List Nat) (h : OverflowTail (16::p) s 14 1 1) : False := by
  obtain ⟨a,z,r,_hs,_ha,hz,hy,hemit,_tail⟩ := overflow_uncons h
  have hbound := growing_output_bounds 5 1 16 a z (by decide) hz hy hemit
  omega

private theorem growing_five_eleven_seventeen
    (p s : List Nat) (h : OverflowTail (11::17::p) s 14 1 1) : False := by
  obtain ⟨a,z,r1,_hs0,ha,hz,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨b,r,r2,_hs1,_hb,hr,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨heq,hcarry⟩ := growing_source_balance
    5 6 1 a z r (by decide) (by decide) (by decide)
    ha hz hr hy0 hv0 hy1
  rw [hcarry,heq] at hv1
  rw [heq] at hy1
  have hbound := growing_output_bounds 6 z 17 b r hz hr hy1 hv1
  omega

private theorem growing_four_eleven_zero
    (p s : List Nat) (h : OverflowTail (11::0::p) s 13 1 1) : False := by
  obtain ⟨a,z,r1,_hs0,ha,hz,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨b,r,r2,_hs1,_hb,hr,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨heq,hcarry⟩ := growing_source_balance
    4 7 1 a z r (by decide) (by decide) (by decide)
    ha hz hr hy0 hv0 hy1
  rw [hcarry,heq] at hv1
  rw [heq] at hy1
  have hbound := growing_output_bounds 7 z 0 b r hz hr hy1 hv1
  omega

private theorem nongrowing_last_pair_seven_sixteen
    (b a z : Nat) (hb : b<2) (_ha : a<19) (hz : z<2)
    (hy : SevenColumn.carry a z=0)
    (hv : 7+9*b=SevenColumn.lowDigit a 1+SevenColumn.lowDigit a z) :
    a=3+4*b ∧ z=b := by
  have haz : a+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have ha9 : a≠9 := by
    intro he
    have hz0 : z=0 := by omega
    rw [he,hz0] at hv
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hv
    omega
  have ha1 : a+1<10 := by omega
  have hlin : 7+9*b=(a+1)+(a+z) := by
    simpa only [SevenColumn.lowDigit,Nat.mod_eq_of_lt ha1,
      Nat.mod_eq_of_lt haz] using hv
  have hbCases : b=0 ∨ b=1 := by omega
  have hzCases : z=0 ∨ z=1 := by omega
  rcases hbCases with rfl | rfl <;>
    rcases hzCases with rfl | rfl <;> constructor <;> omega

private theorem ng_eleven_twelve_seven_sixteen (b : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [11,12,7+9*b] s 0 0) :
    s=[5,16,3+4*b] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=5 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [12,7+9*b] r1 0 1 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=16 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [7+9*b] r2 1 0 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=3+4*b ∧ z2=b := by
    exact nongrowing_last_pair_seven_sixteen b a2 z2 hb ha2 hz2 hy2 hv2
  rcases hpair2 with ⟨he2,_hb2⟩
  have hnil : r3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,he0,he1,he2]
  all_goals rfl

private theorem ng_five_sixteen_three_seven (b : Nat) (_hb : b<2) (s : List Nat)
    (h : NoOverflow [5,16,3+4*b] s 0 0) :
    s=[2,18,1+2*b] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=2 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [16,3+4*b] r1 0 1 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=18 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [3+4*b] r2 1 0 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=1+2*b ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,_hb2⟩
  have hnil : r3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,he0,he1,he2]
  all_goals rfl

private theorem ng_two_eighteen_one_three (b : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [2,18,1+2*b] s 0 0) :
    s=[1,9,b] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=1 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [18,1+2*b] r1 0 0 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=9 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [1+2*b] r2 0 0 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=b ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,_hb2⟩
  have hnil : r3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,he0,he1,he2]
  all_goals rfl

private theorem ng_five_eleven_seventeen  (s : List Nat)
    (h : NoOverflow [5,11,17] s 0 0) :
    s=[2,15,18] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=2 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [11,17] r1 0 1 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=15 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [17] r2 1 1 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=18 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,_hb2⟩
  have hnil : r3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,he0,he1,he2]
  all_goals rfl

private theorem ng_eleven_three_sixteen  (s : List Nat)
    (h : NoOverflow [11,3,16] s 0 0) :
    s=[5,11,17] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=5 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [3,16] r1 0 1 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=11 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [16] r2 1 1 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=17 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,_hb2⟩
  have hnil : r3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,he0,he1,he2]
  all_goals rfl

private theorem ng_two_five_ten_seven  (s : List Nat)
    (h : NoOverflow [2,5,10,7] s 0 0) :
    s=[1,2,15,3] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=1 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [5,10,7] r1 0 0 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=2 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [10,7] r2 0 1 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=15 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,hb2⟩
  rw [he2,hb2] at tail2
  change NoOverflow [7] r3 1 0 at tail2
  obtain ⟨a3,z3,r4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hpair3 : a3=3 ∧ z3=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨he3,_hb3⟩
  have hnil : r4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,he0,he1,he2,he3]
  all_goals rfl

private theorem ng_four_eleven_zero_sixteen  (s : List Nat)
    (h : NoOverflow [4,11,0,16] s 0 0) :
    s=[2,5,10,7] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=2 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [11,0,16] r1 0 0 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=5 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [0,16] r2 0 1 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=10 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,hb2⟩
  rw [he2,hb2] at tail2
  change NoOverflow [16] r3 1 0 at tail2
  obtain ⟨a3,z3,r4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hpair3 : a3=7 ∧ z3=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨he3,_hb3⟩
  have hnil : r4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,he0,he1,he2,he3]
  all_goals rfl

private theorem ng_nine_two_two_twelve  (s : List Nat)
    (h : NoOverflow [9,2,2,12] s 0 0) :
    s=[4,11,0,16] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=4 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [2,2,12] r1 0 1 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=11 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [2,12] r2 1 0 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=0 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,hb2⟩
  rw [he2,hb2] at tail2
  change NoOverflow [12] r3 0 1 at tail2
  obtain ⟨a3,z3,r4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hpair3 : a3=16 ∧ z3=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨he3,_hb3⟩
  have hnil : r4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,he0,he1,he2,he3]
  all_goals rfl

private theorem ng_eighteen_four_five_four  (s : List Nat)
    (h : NoOverflow [18,4,5,4] s 0 0) :
    s=[9,2,2,12] := by
  obtain ⟨a0,z0,r1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hpair0 : a0=9 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨he0,hb0⟩
  rw [he0,hb0] at tail0
  change NoOverflow [4,5,4] r1 0 0 at tail0
  obtain ⟨a1,z1,r2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hpair1 : a1=2 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨he1,hb1⟩
  rw [he1,hb1] at tail1
  change NoOverflow [5,4] r2 0 0 at tail1
  obtain ⟨a2,z2,r3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hpair2 : a2=2 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨he2,hb2⟩
  rw [he2,hb2] at tail2
  change NoOverflow [4] r3 0 1 at tail2
  obtain ⟨a3,z3,r4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hpair3 : a3=12 ∧ z3=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨he3,_hb3⟩
  have hnil : r4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,he0,he1,he2,he3]
  all_goals rfl

private theorem ng_two_fifteen_eighteen_false
    (s : List Nat) (h : NoOverflow [2,15,18] s 0 0) : False := by
  obtain ⟨a,p,r1,_hs0,ha,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hap : a=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨ha1,hp0⟩
  rw [ha1,hp0] at tail0
  change NoOverflow [15,18] r1 0 0 at tail0
  obtain ⟨b,q,r2,_hs1,hb,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hbq : b=7 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hb7,hq1⟩
  rw [hb7,hq1] at tail1
  change NoOverflow [18] r2 0 1 at tail1
  obtain ⟨c,z,r3,_hs2,hc,hz,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
  omega

private theorem ng_eleven_three_seven_zero_false
    (s : List Nat) (h : NoOverflow [11,3,7,0] s 0 0) : False := by
  obtain ⟨a,p,r1,_hs0,ha,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hap : a=5 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨ha5,hp1⟩
  rw [ha5,hp1] at tail0
  change NoOverflow [3,7,0] r1 0 1 at tail0
  obtain ⟨b,q,r2,_hs1,hb,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hbq : b=11 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hb11,hq1⟩
  rw [hb11,hq1] at tail1
  change NoOverflow [7,0] r2 1 1 at tail1
  obtain ⟨c,r,r3,_hs2,hc,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hcr : c=13 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hc13,hr0⟩
  rw [hc13,hr0] at tail2
  change NoOverflow [0] r3 1 0 at tail2
  obtain ⟨a3,z,r4,_hs3,ha3,hz,hy3,hv3,_tail3⟩ := nongrowing_uncons tail2
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
  omega

private theorem actual_one_nine_small_third
    (t L b : Nat) (d : Nat → Nat) (hL : 4≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[1,9,b]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d hL hd
  have hhead := congrArg (fun xs : List Nat => xs.headD 0) hp
  change columnSum d L 0=1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3≤K := by omega
  have ha := canonical_admissible _ _ _ he
  have hip : wordPrefix (nextColumns (columnSum e K) K) 3=
      wordPrefix (columnSum d L) 3 := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2]=[columnSum d L 0,columnSum d L 1,
      columnSum d L 2]
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]
  have hf := Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
    1 [9,b] (columnSum e K) K ha hK ho (hip.trans hp)
  exact growing_one_nine_small_third b _ hb hf.2

private theorem actual_two_eighteen_one_three
    (t L b : Nat) (d : Nat → Nat) (hL : 4≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,18,1+2*b]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    (lowFirstPrevious% actual_previous_3_prefix) t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 3=[2,18,1+2*b] := hip.trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos ho] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 3 [2,18,1+2*b] ha hK ho hip'
    have he3 := ng_two_eighteen_one_three b hb _ rel
    exact actual_one_nine_small_third (t-1) K b e (by omega) hb he he3
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have hf := Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
      2 [18,1+2*b] q K ha hK hg hip'
    exact growing_two_large_second 18 [1+2*b] _ (by decide) hf.2

private theorem actual_five_sixteen_three_seven
    (t L b : Nat) (d : Nat → Nat) (hL : 4≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,16,3+4*b]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    (lowFirstPrevious% actual_previous_3_prefix) t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 3=[5,16,3+4*b] := hip.trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos ho] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 3 [5,16,3+4*b] ha hK ho hip'
    have he3 := ng_five_sixteen_three_seven b hb _ rel
    exact actual_two_eighteen_one_three (t-1) K b e (by omega) hb he he3
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have hf := Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
      5 [16,3+4*b] q K ha hK hg hip'
    exact growing_five_sixteen [3+4*b] _ hf.2

private theorem actual_eleven_twelve_seven_sixteen
    (t L b : Nat) (d : Nat → Nat) (hL : 4≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[11,12,7+9*b]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    (lowFirstPrevious% actual_previous_3_prefix) t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 3=[11,12,7+9*b] := hip.trans hp
  have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip'
  change nextColumns q K 0=11 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
    rw [if_pos ho] at hwidth
    exact hwidth
  have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 3 [11,12,7+9*b] ha hK ho hip'
  have he3 := ng_eleven_twelve_seven_sixteen b hb _ rel
  exact actual_five_sixteen_three_seven (t-1) K b e (by omega) hb he he3

private theorem actual_two_fifteen_eighteen
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,15,18]) : False := by
  obtain ⟨e,K,he,hK,_ht,_hwidth,_hcols,hip⟩ :=
    (lowFirstPrevious% actual_previous_3_prefix) t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 3=[2,15,18] := hip.trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 3 [2,15,18] ha hK ho hip'
    exact ng_two_fifteen_eighteen_false _ rel
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have hf := Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
      2 [15,18] q K ha hK hg hip'
    exact growing_two_large_second 15 [18] _ (by decide) hf.2

private theorem actual_five_eleven_seventeen
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,11,17]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    (lowFirstPrevious% actual_previous_3_prefix) t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 3=[5,11,17] := hip.trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos ho] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 3 [5,11,17] ha hK ho hip'
    have he3 := ng_five_eleven_seventeen _ rel
    exact actual_two_fifteen_eighteen (t-1) K e (by omega) he he3
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have hf := Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
      5 [11,17] q K ha hK hg hip'
    exact growing_five_eleven_seventeen [] _ hf.2

private theorem actual_eleven_three_sixteen
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[11,3,16]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    (lowFirstPrevious% actual_previous_3_prefix) t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 3=[11,3,16] := hip.trans hp
  have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip'
  change nextColumns q K 0=11 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
    rw [if_pos ho] at hwidth
    exact hwidth
  have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 3 [11,3,16] ha hK ho hip'
  have he3 := ng_eleven_three_sixteen _ rel
  exact actual_five_eleven_seventeen (t-1) K e (by omega) he he3

private theorem actual_eleven_three_seven_zero
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[11,3,7,0]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[11,3,7,0] →
      DecimalDigits.carry q K=0 := by
    intro q K ha _hK hip
    have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
    change nextColumns q K 0=11 at hhead
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,_he,_hKL,_hwidth,_hcols,_ho,rel⟩ :=
    actual_nongrowing_four_relation t L 11 3 7 0 d hL hd hp hmode
  exact ng_eleven_three_seven_zero_false _ rel

theorem actual_eleven_three_twelve_seven_sixteen_fourth_impossible
    (t L a b c : Nat) (d : Nat → Nat)
    (hL : 5≤L) (ha : a<2) (hb : b<2) (hc : c<2) (hcb : c≤b)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[11,3+9*a,7+9*b,9*c]) :
    False := by
  have _hc_preserved := hc
  by_cases ha0 : a=0
  · subst a
    by_cases hb0 : b=0
    · have hc0 : c=0 := by omega
      subst b
      subst c
      exact actual_eleven_three_seven_zero t L d hL hd hp
    · have hb1 : b=1 := by omega
      subst b
      have hp3 := congrArg (fun xs : List Nat => xs.take 3) hp
      change wordPrefix (columnSum d L) 3=[11,3,16] at hp3
      exact actual_eleven_three_sixteen t L d (by omega) hd hp3
  · have ha1 : a=1 := by omega
    subst a
    have hp3 := congrArg (fun xs : List Nat => xs.take 3) hp
    change wordPrefix (columnSum d L) 3=[11,12,7+9*b] at hp3
    exact actual_eleven_twelve_seven_sixteen t L b d (by omega) hb hd hp3

private theorem growing_two_five_ten_seven_shape
    (s : List Nat) (h : OverflowTail [5,10,7] s 11 1 1) :
    ∃ a b c, a<2 ∧ b<2 ∧ c<2 ∧ c≤b ∧
      s=[3+9*a,7+9*b,9*c] := by
  obtain ⟨x,a,s1,hs0,hx,ha,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨y,b,s2,hs1,hy,hb,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨z,c,s3,hs2,hz,hc,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r,hr,hreverse⟩ := tail2.outer_carry
  obtain ⟨hxeq,hxlow⟩ := growing_source_balance
    2 3 1 x a b (by decide) (by decide) (by decide)
    hx ha hb hy0 hv0 hy1
  rw [hxlow,hxeq] at hv1
  rw [hxeq] at hy1
  obtain ⟨hyeq,hylow⟩ := growing_source_balance
    3 7 a y b c (by decide) (by decide) ha hy hb hc hy1 hv1 hy2
  rw [hxlow,hylow,hyeq] at hv2
  rw [hyeq] at hy2
  obtain ⟨hzeq,_hzlow,hcb⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_equal_balance
      7 b z c r hb hz hc hr hy2 hv2 hreverse
  have hnil : s3=[] := by cases tail2; rfl
  refine ⟨a,b,c,ha,hb,hc,hcb,?_⟩
  rw [hs0,hs1,hs2,hnil,hxeq,hyeq,hzeq]
  all_goals rfl

theorem actual_two_five_ten_seven_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,5,10,7]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  have ha := canonical_admissible _ _ _ he
  have hip : wordPrefix (nextColumns (columnSum e K) K) 4=
      wordPrefix (columnSum d L) 4 := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
    rw [hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega)]
  have hip' := hip.trans hp
  by_cases ho : DecimalDigits.carry (columnSum e K) K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry (columnSum e K) K=0 then K else K+1)=L
        at hwidth
      rw [if_pos ho] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      (columnSum e K) K 4 [2,5,10,7] ha (by omega) ho hip'
    have he4 := ng_two_five_ten_seven _ rel
    exact (lowFirstSecondBit% actual_one_two_fifteen)
      (t-1) K 3 e (by omega) he he4
  · have hbit := DecimalDigits.carry_bounded (columnSum e K) K
      ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry (columnSum e K) K=1 := by omega
    have hf := Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
      2 [5,10,7] (columnSum e K) K ha (by change 4≤K; omega) hg hip'
    have hhead : columnSum e K 0=11 := hf.1
    have htail := hf.2
    change OverflowTail [5,10,7] (segment (columnSum e K) 1 3) 11 1 1
      at htail
    obtain ⟨a,b,c,ha',hb,hc,hcb,hshape⟩ :=
      growing_two_five_ten_seven_shape _ htail
    have he4 : wordPrefix (columnSum e K) 4=
        [11,3+9*a,7+9*b,9*c] := by
      change columnSum e K 0::segment (columnSum e K) 1 3=
        [11,3+9*a,7+9*b,9*c]
      rw [hhead,hshape]
      all_goals rfl
    exact actual_eleven_three_twelve_seven_sixteen_fourth_impossible
      (t-1) K a b c e hK ha' hb hc hcb he he4

private theorem actual_four_eleven_zero_sixteen
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,11,0,16]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[4,11,0,16] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 4 [11,0,16] (by decide) (by decide)
      (growing_four_eleven_zero [16]) q K ha hK hip
  obtain ⟨e,K,he,hKL,_hwidth,_hcols,_ho,rel⟩ :=
    actual_nongrowing_four_relation t L 4 11 0 16 d (by omega) hd hp hmode
  have he4 := ng_four_eleven_zero_sixteen _ rel
  exact actual_two_five_ten_seven_impossible (t-1) K e (by omega) he he4

private theorem actual_nine_two_two_twelve
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[9,2,2,12]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[9,2,2,12] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 9 [2,2,12] (by decide) (by decide)
      (fun s h => (lowFirstSecondBit% growing_nine_small_second)
        2 [2,12] s (by decide) h) q K ha hK hip
  obtain ⟨e,K,he,hKL,_hwidth,_hcols,_ho,rel⟩ :=
    actual_nongrowing_four_relation t L 9 2 2 12 d (by omega) hd hp hmode
  have he4 := ng_nine_two_two_twelve _ rel
  exact actual_four_eleven_zero_sixteen (t-1) K e (by omega) he he4

theorem actual_eighteen_four_five_four_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[18,4,5,4]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[18,4,5,4] →
      DecimalDigits.carry q K=0 := by
    intro q K ha _hK hip
    have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
    change nextColumns q K 0=18 at hhead
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,_hwidth,_hcols,_ho,rel⟩ :=
    actual_nongrowing_four_relation t L 18 4 5 4 d (by omega) hd hp hmode
  have he4 := ng_eighteen_four_five_four _ rel
  exact actual_nine_two_two_twelve (t-1) K e (by omega) he he4

#print axioms actual_eleven_three_twelve_seven_sixteen_fourth_impossible
#print axioms actual_two_five_ten_seven_impossible
#print axioms actual_eighteen_four_five_four_impossible

end Actual196EighteenFourFiveFourObstruction
