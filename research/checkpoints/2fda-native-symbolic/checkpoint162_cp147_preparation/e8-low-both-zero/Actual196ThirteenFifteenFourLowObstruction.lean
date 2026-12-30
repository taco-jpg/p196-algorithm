import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
Exclude the second-high, third-four arm of the SAME low-fourth source.
The fourth coefficient is retained through both actual nongrowing maps.
The two named nongrowing/growing helpers are exact private copies from
source3c6db670 with zero helper novelty. No additional age premise is used.
-/
namespace Actual196ThirteenFifteenFourLowObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem image_four
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 4=wordPrefix (columnSum d L) 4 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,nextColumns q K 3]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
  rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),hmap 3 (by omega)]

private theorem three_eight_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,8] s 0 0) :
    s = [1,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=1 ∧ z0=1 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=14 ∧ z1=0 ∧ SevenColumn.carry a1 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  cases tail1
  rw [hs0,hs1,hf0.1,hf1.1]

private theorem six_seventeen_growing_false
    (v : Nat) (s : List Nat) (h : OverflowTail [17,v] s 15 1 1) :
    False := by
  obtain ⟨a,z,_tail,_hs,_ha,hz,hy,he,_hrest⟩ := overflow_uncons h
  have hb := growing_output_bounds 6 1 17 a z (by decide) hz hy he
  omega

private theorem three_eight_fifteen_high_growing_false
    (C : Nat) (hC : 10≤C) (s : List Nat)
    (h : OverflowTail [8,15,C] s 12 1 1) : False := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨m,hm,hr0⟩ := tail0.outer_carry
  obtain ⟨haEq,haLow⟩ := growing_source_balance 3 5 1 a p m
    (by decide) (by decide) (by decide) ha hp hm hy0 he0 hr0
  rw [haLow,haEq] at tail0
  obtain ⟨b,z,_s2,_hs1,hb,hz,_hy1,he1,tail1⟩ := overflow_uncons tail0
  have hframe : p=0 ∧ b=9 ∧ z=1 ∧ SevenColumn.carry b p=0 := by
    have hpCases : p=0 ∨ p=1 := by omega
    rcases hpCases with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he1 ⊢ <;>
      omega
  rw [hframe.2.2.2,hframe.2.1,hframe.2.2.1] at tail1
  obtain ⟨c,u,_s3,_hs2,_hc,hu,hy2,he2,_tail2⟩ := overflow_uncons tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2
  omega

private theorem thirteen_fifteen_four_low_nongrowing_source
    (r : Nat) (hr : r<2) (s : List Nat)
    (h : NoOverflow [13,15,4,2+9*r] s 0 0) :
    s=[6,17,11,10+5*r] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=6 ∧ z0=1 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=17 ∧ z1=1 ∧ SevenColumn.carry a1 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=11 ∧ z2=1 ∧ SevenColumn.carry a2 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rw [hf2.2.2,hf2.2.1] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hf3 : a3=10+5*r := by
    have hrCases : r=0 ∨ r=1 := by omega
    rcases hrCases with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy3 he3 ⊢ <;>
      omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,hf0.1,hf1.1,hf2.1,hf3]

private theorem six_seventeen_eleven_low_nongrowing_source
    (r : Nat) (hr : r<2) (s : List Nat)
    (h : NoOverflow [6,17,11,10+5*r] s 0 0) :
    s=[3,8,15,14+3*r] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=3 ∧ z0=0 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=8 ∧ z1=1 ∧ SevenColumn.carry a1 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=15 ∧ z2=1 ∧ SevenColumn.carry a2 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rw [hf2.2.2,hf2.2.1] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hf3 : a3=14+3*r := by
    have hrCases : r=0 ∨ r=1 := by omega
    rcases hrCases with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy3 he3 ⊢ <;>
      omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,hf0.1,hf1.1,hf2.1,hf3]

theorem actual_three_eight_fifteen_high_impossible
    (t L C : Nat) (d : Nat → Nat) (hL : 5≤L) (hC : 10≤C)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,8,15,C]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip := (image_four q K L d (by omega) hmap).trans hp
  have hg : DecimalDigits.carry q K=1 := by
    have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (by omega)
    by_cases hn : DecimalDigits.carry q K=0
    · have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
      have hip2 := congrArg (fun s : List Nat => s.take 2) hip
      change wordPrefix (nextColumns q K) 2=[3,8] at hip2
      have hno := nongrowing_prefix q K 2 [3,8] ha (by omega) hn hip2
      have hs := three_eight_nongrowing_source _ hno
      have h0 : q 0=1 := congrArg (fun s : List Nat => s.getD 0 0) hs
      have h1 : q 1=14 := congrArg (fun s : List Nat => s.getD 1 0) hs
      have hprev := actual_width_four_positive (t-1) K e (by omega) he
      exact False.elim
        (Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
          (t-1) K e hprev (by omega) he h0 (by change 11≤q 1; omega))
    · omega
  obtain ⟨_hfirst,htail⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
      3 [8,15,C] q K ha (by change 4≤K; omega) hg hip
  change OverflowTail [8,15,C] (segment q 1 3) 12 1 1 at htail
  exact three_eight_fifteen_high_growing_false C hC _ htail

private theorem actual_six_seventeen_eleven_low_impossible
    (t L r : Nat) (d : Nat → Nat) (hL : 5≤L) (hr : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,17,11,10+5*r]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip := (image_four q K L d (by omega) hmap).trans hp
  have hip3 := congrArg (fun s : List Nat => s.take 3) hip
  change wordPrefix (nextColumns q K) 3=[6,17,11] at hip3
  have hn := short_forward_nongrowing 6 [17,11] (by decide) (by decide)
    (six_seventeen_growing_false 11) q K ha (by change 3≤K; omega) hip3
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hno := nongrowing_prefix q K 4 [6,17,11,10+5*r] ha (by omega) hn hip
  have hs := six_seventeen_eleven_low_nongrowing_source r hr _ hno
  exact actual_three_eight_fifteen_high_impossible
    (t-1) K (14+3*r) e (by omega) (by omega) he hs

theorem actual_thirteen_fifteen_four_low_impossible
    (t L r : Nat) (d : Nat → Nat) (hL : 5≤L) (hr : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[13,15,4,2+9*r]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hip := (image_four q K L d (by omega) hmap).trans hp
  have hzero : nextColumns q K 0=13 := congrArg (fun s : List Nat => s.getD 0 0) hip
  have hn := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hno := nongrowing_prefix q K 4 [13,15,4,2+9*r] ha (by omega) hn hip
  have hs := thirteen_fifteen_four_low_nongrowing_source r hr _ hno
  exact actual_six_seventeen_eleven_low_impossible (t-1) K r e (by omega) hr he hs

#print axioms actual_three_eight_fifteen_high_impossible
#print axioms actual_thirteen_fifteen_four_low_impossible

end Actual196ThirteenFifteenFourLowObstruction
