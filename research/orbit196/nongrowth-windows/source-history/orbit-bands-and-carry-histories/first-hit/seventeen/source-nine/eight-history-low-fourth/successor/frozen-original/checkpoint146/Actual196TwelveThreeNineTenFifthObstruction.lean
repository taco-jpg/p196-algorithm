import P196.Actual196OneTenNineEightSmallObstruction
import P196.Actual196FourteenSourceEighteenZeroRestriction

/-!
The fifth coefficient closes the previously surviving source-nine branch.
Both third-source alternatives are retained at every nongrowing step.
The complete actual prefix [12,3,9,10,1+2*a+9*b] is excluded for two bits.
All earlier witnesses have unchanged width; no extra age premise is used.
-/
namespace Actual196TwelveThreeNineTenFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196OneTenNineEightSmallObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d L) 5 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4]
  rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
    hmap 3 (by omega),hmap 4 (by omega)]

private theorem three_zero_growing_false
    (s : List Nat) (h : OverflowTail [0] s 12 1 1) : False := by
  obtain ⟨a,z,_s,_hs,_ha,hz,hy,he,_tail⟩ := overflow_uncons h
  have hbound := growing_output_bounds 3 1 0 a z (by decide) hz hy he
  omega

private theorem six_one_growing_false
    (s : List Nat) (h : OverflowTail [1] s 15 1 1) : False := by
  obtain ⟨a,z,_s,_hs,_ha,hz,hy,he,_tail⟩ := overflow_uncons h
  have hbound := growing_output_bounds 6 1 1 a z (by decide) hz hy he
  omega

private theorem three_zero_fourteen_seventeen_source
    (s : List Nat) (h : NoOverflow [3,0,14,17] s 0 0) :
    s=[1,10,6,18] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=1 ∧ z0=1 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=10 ∧ z1=0 ∧ SevenColumn.carry a1 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=6 ∧ z2=1 ∧ SevenColumn.carry a2 1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rw [hf2.2.2,hf2.2.1] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hf3 : a3=18 ∧ z3=1 ∧ SevenColumn.carry a3 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
    omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,hf0.1,hf1.1,hf2.1,hf3.1]

private theorem three_zero_seventeen_six_source
    (s : List Nat) (h : NoOverflow [3,0,17,6] s 0 0) :
    s=[1,10,8,3] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=1 ∧ z0=1 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=10 ∧ z1=0 ∧ SevenColumn.carry a1 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=8 ∧ z2=0 ∧ SevenColumn.carry a2 1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rw [hf2.2.2,hf2.2.1] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hf3 : a3=3 ∧ z3=0 ∧ SevenColumn.carry a3 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
    omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,hf0.1,hf1.1,hf2.1,hf3.1]

private theorem six_one_fourteen_fourteen_source
    (s : List Nat) (h : NoOverflow [6,1,14,14] s 0 0) :
    s=[3,0,17,6] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=3 ∧ z0=0 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=0 ∧ z1=1 ∧ SevenColumn.carry a1 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=17 ∧ z2=0 ∧ SevenColumn.carry a2 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rw [hf2.2.2,hf2.2.1] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hf3 : a3=6 ∧ z3=1 ∧ SevenColumn.carry a3 1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
    omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,hf0.1,hf1.1,hf2.1,hf3.1]

private theorem actual_three_zero_fourteen_seventeen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,0,14,17]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip : wordPrefix (nextColumns q K) 4=[3,0,14,17] := by
    have him : wordPrefix (nextColumns q K) 4=wordPrefix (columnSum d L) 4 := by
      change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
        nextColumns q K 3]=
        [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
      rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),hmap 3 (by omega)]
    exact him.trans hp
  have hip2 := congrArg (fun s : List Nat => s.take 2) hip
  change wordPrefix (nextColumns q K) 2=[3,0] at hip2
  have hn := short_forward_nongrowing 3 [0] (by decide) (by decide)
    three_zero_growing_false q K ha (by change 2≤K; omega) hip2
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hno := nongrowing_prefix q K 4 [3,0,14,17] ha (by omega) hn hip
  have hs := three_zero_fourteen_seventeen_source _ hno
  have hs3 := congrArg (fun s : List Nat => s.take 3) hs
  change wordPrefix q 3=[1,10,6] at hs3
  exact Actual196FourteenSourceEighteenZeroRestriction.actual_one_ten_small_impossible
    (t-1) K 6 e (by omega) (by decide) he hs3

private theorem actual_three_zero_seventeen_six_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,0,17,6]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip : wordPrefix (nextColumns q K) 4=[3,0,17,6] := by
    have him : wordPrefix (nextColumns q K) 4=wordPrefix (columnSum d L) 4 := by
      change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
        nextColumns q K 3]=
        [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
      rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),hmap 3 (by omega)]
    exact him.trans hp
  have hip2 := congrArg (fun s : List Nat => s.take 2) hip
  change wordPrefix (nextColumns q K) 2=[3,0] at hip2
  have hn := short_forward_nongrowing 3 [0] (by decide) (by decide)
    three_zero_growing_false q K ha (by change 2≤K; omega) hip2
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hno := nongrowing_prefix q K 4 [3,0,17,6] ha (by omega) hn hip
  have hs := three_zero_seventeen_six_source _ hno
  exact actual_one_ten_eight_three_impossible (t-1) K e (by omega) he hs

private theorem actual_six_one_fourteen_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,1,14,14]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip : wordPrefix (nextColumns q K) 4=[6,1,14,14] := by
    have him : wordPrefix (nextColumns q K) 4=wordPrefix (columnSum d L) 4 := by
      change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
        nextColumns q K 3]=
        [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
      rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),hmap 3 (by omega)]
    exact him.trans hp
  have hip2 := congrArg (fun s : List Nat => s.take 2) hip
  change wordPrefix (nextColumns q K) 2=[6,1] at hip2
  have hn := short_forward_nongrowing 6 [1] (by decide) (by decide)
    six_one_growing_false q K ha (by change 2≤K; omega) hip2
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hno := nongrowing_prefix q K 4 [6,1,14,14] ha (by omega) hn hip
  have hs := six_one_fourteen_fourteen_source _ hno
  exact actual_three_zero_seventeen_six_impossible (t-1) K e (by omega) he hs

private theorem three_zero_nine_seventeen_fifth_sources
    (a b : Nat) (haBit : a<2) (hbBit : b<2)
    (s : List Nat) (h : NoOverflow [3,0,9,17,9+a+2*b] s 0 0) :
    s.take 4=[1,10,4,8] ∨ s=[1,10,9,8,4+a+b] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=1 ∧ z0=1 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=10 ∧ z1=0 ∧ SevenColumn.carry a1 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hcases :
    (a2=4 ∧ z2=0 ∧ SevenColumn.carry a2 1=0) ∨
    (a2=9 ∧ z2=0 ∧ SevenColumn.carry a2 1=1) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rcases hcases with ⟨heq,hzEq,hlow⟩ | ⟨heq,hzEq,hlow⟩
  · rw [hlow,hzEq] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have hf3 : a3=8 ∧ z3=1 ∧ SevenColumn.carry a3 0=0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
      omega
    exact Or.inl (by rw [hs0,hs1,hs2,hs3,hf0.1,hf1.1,heq,hf3.1])
  · rw [hlow,hzEq] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have hf3 : a3=8 ∧ z3=0 ∧ SevenColumn.carry a3 1=0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
      omega
    rw [hf3.2.2,hf3.2.1] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
    have hf4 : a4=4+a+b := by
      have haCases : a=0 ∨ a=1 := by omega
      have hbCases : b=0 ∨ b=1 := by omega
      rcases haCases with rfl | rfl <;> rcases hbCases with rfl | rfl <;>
        simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
          Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy4 he4 ⊢ <;>
        omega
    cases tail4
    exact Or.inr (by rw [hs0,hs1,hs2,hs3,hs4,hf0.1,hf1.1,heq,hf3.1,hf4])

private theorem six_one_nine_fifteen_fifth_sources
    (a b : Nat) (haBit : a<2) (hbBit : b<2)
    (s : List Nat) (h : NoOverflow [6,1,9,15,a+4*b] s 0 0) :
    s=[3,0,9,17,9+a+2*b] ∨ s.take 4=[3,0,14,17] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=3 ∧ z0=0 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=0 ∧ z1=1 ∧ SevenColumn.carry a1 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hcases :
    (a2=9 ∧ z2=1 ∧ SevenColumn.carry a2 0=0) ∨
    (a2=14 ∧ z2=1 ∧ SevenColumn.carry a2 0=1) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rcases hcases with ⟨heq,hzEq,hlow⟩ | ⟨heq,hzEq,hlow⟩
  · rw [hlow,hzEq] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have hf3 : a3=17 ∧ z3=1 ∧ SevenColumn.carry a3 0=1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
      omega
    rw [hf3.2.2,hf3.2.1] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
    have hf4 : a4=9+a+2*b := by
      have haCases : a=0 ∨ a=1 := by omega
      have hbCases : b=0 ∨ b=1 := by omega
      rcases haCases with rfl | rfl <;> rcases hbCases with rfl | rfl <;>
        simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
          Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy4 he4 ⊢ <;>
        omega
    cases tail4
    exact Or.inl (by rw [hs0,hs1,hs2,hs3,hs4,hf0.1,hf1.1,heq,hf3.1,hf4])
  · rw [hlow,hzEq] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have hf3 : a3=17 ∧ z3=0 ∧ SevenColumn.carry a3 1=1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
      omega
    exact Or.inr (by rw [hs0,hs1,hs2,hs3,hf0.1,hf1.1,heq,hf3.1])

private theorem twelve_three_nine_ten_fifth_sources
    (a b : Nat) (haBit : a<2) (hbBit : b<2)
    (s : List Nat) (h : NoOverflow [12,3,9,10,1+2*a+9*b] s 0 0) :
    s=[6,1,9,15,a+4*b] ∨ s.take 4=[6,1,14,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=6 ∧ z0=0 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=1 ∧ z1=1 ∧ SevenColumn.carry a1 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hcases :
    (a2=9 ∧ z2=1 ∧ SevenColumn.carry a2 0=0) ∨
    (a2=14 ∧ z2=1 ∧ SevenColumn.carry a2 0=1) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rcases hcases with ⟨heq,hzEq,hlow⟩ | ⟨heq,hzEq,hlow⟩
  · rw [hlow,hzEq] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have hf3 : a3=15 ∧ z3=0 ∧ SevenColumn.carry a3 0=1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
      omega
    rw [hf3.2.2,hf3.2.1] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
    have hf4 : a4=a+4*b := by
      have haCases : a=0 ∨ a=1 := by omega
      have hbCases : b=0 ∨ b=1 := by omega
      rcases haCases with rfl | rfl <;> rcases hbCases with rfl | rfl <;>
        simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
          Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy4 he4 ⊢ <;>
        omega
    cases tail4
    exact Or.inl (by rw [hs0,hs1,hs2,hs3,hs4,hf0.1,hf1.1,heq,hf3.1,hf4])
  · rw [hlow,hzEq] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have hf3 : a3=14 ∧ z3=1 ∧ SevenColumn.carry a3 1=1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
      omega
    exact Or.inr (by rw [hs0,hs1,hs2,hs3,hf0.1,hf1.1,heq,hf3.1])

private theorem actual_three_zero_nine_seventeen_fifth_impossible
    (t L a b : Nat) (d : Nat → Nat) (hL : 6≤L)
    (haBit : a<2) (hbBit : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[3,0,9,17,9+a+2*b]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip := (image_five q K L d (by omega) hmap).trans hp
  have hip2 := congrArg (fun s : List Nat => s.take 2) hip
  change wordPrefix (nextColumns q K) 2=[3,0] at hip2
  have hn := short_forward_nongrowing 3 [0] (by decide) (by decide)
    three_zero_growing_false q K ha (by change 2≤K; omega) hip2
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hno := nongrowing_prefix q K 5 [3,0,9,17,9+a+2*b] ha (by omega) hn hip
  have hs := three_zero_nine_seventeen_fifth_sources a b haBit hbBit _ hno
  rcases hs with hsSmall | hsNine
  · have hs3 := congrArg (fun s : List Nat => s.take 3) hsSmall
    change wordPrefix q 3=[1,10,4] at hs3
    exact Actual196FourteenSourceEighteenZeroRestriction.actual_one_ten_small_impossible
      (t-1) K 4 e (by omega) (by decide) he hs3
  · exact actual_one_ten_nine_eight_small_impossible
      (t-1) K (4+a+b) e (by omega) (by omega) he hsNine

private theorem actual_six_one_nine_fifteen_fifth_impossible
    (t L a b : Nat) (d : Nat → Nat) (hL : 6≤L)
    (haBit : a<2) (hbBit : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,1,9,15,a+4*b]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip := (image_five q K L d (by omega) hmap).trans hp
  have hip2 := congrArg (fun s : List Nat => s.take 2) hip
  change wordPrefix (nextColumns q K) 2=[6,1] at hip2
  have hn := short_forward_nongrowing 6 [1] (by decide) (by decide)
    six_one_growing_false q K ha (by change 2≤K; omega) hip2
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hno := nongrowing_prefix q K 5 [6,1,9,15,a+4*b] ha (by omega) hn hip
  have hs := six_one_nine_fifteen_fifth_sources a b haBit hbBit _ hno
  rcases hs with hsNine | hsFourteen
  · exact actual_three_zero_nine_seventeen_fifth_impossible
      (t-1) K a b e (by omega) haBit hbBit he hsNine
  · change wordPrefix q 4=[3,0,14,17] at hsFourteen
    exact actual_three_zero_fourteen_seventeen_impossible
      (t-1) K e (by omega) he hsFourteen

theorem actual_twelve_three_nine_ten_fifth_impossible
    (t L a b : Nat) (d : Nat → Nat) (hL : 6≤L)
    (haBit : a<2) (hbBit : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[12,3,9,10,1+2*a+9*b]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip := (image_five q K L d (by omega) hmap).trans hp
  have hzero : nextColumns q K 0=12 := congrArg (fun s : List Nat => s.getD 0 0) hip
  have hn := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hno := nongrowing_prefix q K 5 [12,3,9,10,1+2*a+9*b] ha (by omega) hn hip
  have hs := twelve_three_nine_ten_fifth_sources a b haBit hbBit _ hno
  rcases hs with hsNine | hsFourteen
  · exact actual_six_one_nine_fifteen_fifth_impossible
      (t-1) K a b e (by omega) haBit hbBit he hsNine
  · change wordPrefix q 4=[6,1,14,14] at hsFourteen
    exact actual_six_one_fourteen_fourteen_impossible
      (t-1) K e (by omega) he hsFourteen

#print axioms actual_twelve_three_nine_ten_fifth_impossible

end Actual196TwelveThreeNineTenFifthObstruction
