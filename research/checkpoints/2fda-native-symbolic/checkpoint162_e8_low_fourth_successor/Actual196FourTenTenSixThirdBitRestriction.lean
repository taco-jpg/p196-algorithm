import P196.Actual196TwelveThreeNineTenFifthObstruction
import P196.Actual196FourTenTenSixIncoming

/-!
Exclude the third-high arm of the SAME low-fourth growing predecessor.
The original r<=z relation and the fifth coefficient are retained.
All actual earlier times are supplied by canonical predecessor maps.
The image_five helper is an exact private copy from source1ec93864,
with zero helper novelty. This source has not entered native verification.
-/
namespace Actual196FourTenTenSixThirdBitRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TwelveThreeNineTenFifthObstruction
open Actual196FourTenTenSixIncoming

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

private theorem thirteen_six_thirteen_low_source
    (r z : Nat) (hr : r<2) (hz : z<2) (hrz : r≤z)
    (s : List Nat) (h : NoOverflow [13,6,13,2+9*r,9+9*z] s 0 0) :
    r=0 ∧ s=[6,13,6,1,4+5*z] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=6 ∧ z0=1 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=13 ∧ z1=0 ∧ SevenColumn.carry a1 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=6 ∧ z2=0 ∧ SevenColumn.carry a2 1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rw [hf2.2.2,hf2.2.1] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hf3 : a3=1+4*r ∧ z3=r ∧ SevenColumn.carry a3 0=0 := by
    have hrCases : r=0 ∨ r=1 := by omega
    rcases hrCases with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy3 he3 ⊢ <;>
      omega
  rw [hf3.2.2,hf3.2.1] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hrZero : r=0 := by
    by_cases hzero : r=0
    · exact hzero
    · have hone : r=1 := by omega
      have hzOne : z=1 := by omega
      exact False.elim
        (Actual196FourteenSourceNineReturnSlice.nongrowing_eighteen_upper_one_impossible
          a4 z4 ha4 hz4 (by simpa only [hone] using hy4)
          (by simpa only [hzOne,Nat.mul_one,Nat.reduceAdd] using he4))
  have hf4 : a4=4+5*z := by
    rw [hrZero] at hy4
    have hzCases : z=0 ∨ z=1 := by omega
    rcases hzCases with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy4 he4 ⊢ <;>
      omega
  cases tail4
  refine ⟨hrZero,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hf0.1,hf1.1,hf2.1,hf3.1,hf4,hrZero]

private theorem six_thirteen_six_one_growing_false
    (s : List Nat) (h : OverflowTail [13,6,1] s 15 1 1) : False := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨m,hm,hr0⟩ := tail0.outer_carry
  obtain ⟨haEq,haLow⟩ := growing_source_balance 6 7 1 a p m
    (by decide) (by decide) (by decide) ha hp hm hy0 he0 hr0
  rw [haLow,haEq] at tail0
  obtain ⟨b,z,_s2,_hs1,hb,hz,_hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨n,hn,hr1⟩ := tail1.outer_carry
  have hf : p=1 ∧ b=9 ∧ z=0 ∧ SevenColumn.carry b p=1 := by
    have hpCases : p=0 ∨ p=1 := by omega
    rcases hpCases with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he1 hr1 ⊢ <;>
      omega
  rw [hf.2.2.2,hf.2.1,hf.2.2.1] at tail1
  obtain ⟨c,u,_s3,_hs2,_hc,hu,hy2,he2,_tail2⟩ := overflow_uncons tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2
  omega

private theorem three_six_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,6] s 0 0) :
    s=[1,13] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=1 ∧ z0=1 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=13 ∧ z1=0 ∧ SevenColumn.carry a1 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  cases tail1
  rw [hs0,hs1,hf0.1,hf1.1]

private theorem six_thirteen_six_one_nongrowing_source
    (z : Nat) (hz : z<2)
    (s : List Nat) (h : NoOverflow [6,13,6,1,4+5*z] s 0 0) :
    s=[3,6,13,0,2+2*z] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=3 ∧ z0=0 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=6 ∧ z1=1 ∧ SevenColumn.carry a1 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=13 ∧ z2=0 ∧ SevenColumn.carry a2 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rw [hf2.2.2,hf2.2.1] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hf3 : a3=0 ∧ z3=0 ∧ SevenColumn.carry a3 1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
    omega
  rw [hf3.2.2,hf3.2.1] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hf4 : a4=2+2*z := by
    have hzCases : z=0 ∨ z=1 := by omega
    rcases hzCases with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy4 he4 ⊢ <;>
      omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,hf0.1,hf1.1,hf2.1,hf3.1,hf4]

private theorem three_six_thirteen_low_growing_source
    (z : Nat) (hz : z<2) (s : List Nat)
    (h : OverflowTail [6,13,0,2+2*z] s 12 1 1) :
    ∃ k, k<2 ∧ s=[3,9,10,1+2*z+9*k] := by
  obtain ⟨a,p,_s1,hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨m,hm,hr0⟩ := tail0.outer_carry
  obtain ⟨haEq,haLow⟩ := growing_source_balance 3 3 1 a p m
    (by decide) (by decide) (by decide) ha hp hm hy0 he0 hr0
  rw [haLow,haEq] at tail0
  obtain ⟨b,q,_s2,hs1,hb,hq,_hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨n,hn,hr1⟩ := tail1.outer_carry
  have hf : p=0 ∧ b=9 ∧ q=1 ∧ SevenColumn.carry b p=0 := by
    have hpCases : p=0 ∨ p=1 := by omega
    rcases hpCases with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he1 hr1 ⊢ <;>
      omega
  rw [hf.2.2.2,hf.2.1,hf.2.2.1] at tail1
  obtain ⟨c,r,_s3,hs2,hc,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨u,hu,hr2⟩ := tail2.outer_carry
  have hcFrame : c=10 ∧ r=1 ∧ SevenColumn.carry c 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 hr2 ⊢
    omega
  rw [hcFrame.2.2,hcFrame.1,hcFrame.2.1] at tail2
  obtain ⟨d,k,_s4,hs3,hd,hk,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨v,hv,hr3⟩ := tail3.outer_carry
  have heNorm : 1+(1+2*z)=
      SevenColumn.lowDigit d 1+SevenColumn.lowDigit 10 k := by omega
  obtain ⟨hdEq,_hdLow⟩ := growing_source_balance 1 (1+2*z) 1 d k v
    (by omega) (by omega) (by decide) hd hk hv hy3 heNorm hr3
  cases tail3
  refine ⟨k,hk,?_⟩
  rw [hs0,hs1,hs2,hs3,haEq,hf.1,hf.2.1,hcFrame.1,hdEq]

private theorem actual_three_six_thirteen_low_fifth_impossible
    (t L z : Nat) (d : Nat → Nat) (hL : 7≤L) (hz : z<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[3,6,13,0,2+2*z]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip := (image_five q K L d (by omega) hmap).trans hp
  have hg : DecimalDigits.carry q K=1 := by
    have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (by omega)
    by_cases hn : DecimalDigits.carry q K=0
    · have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
      have hip2 := congrArg (fun s : List Nat => s.take 2) hip
      change wordPrefix (nextColumns q K) 2=[3,6] at hip2
      have hno := nongrowing_prefix q K 2 [3,6] ha (by omega) hn hip2
      have hs := three_six_nongrowing_source _ hno
      have h0 : q 0=1 := congrArg (fun s : List Nat => s.getD 0 0) hs
      have h1 : q 1=13 := congrArg (fun s : List Nat => s.getD 1 0) hs
      have hprev := actual_width_four_positive (t-1) K e (by omega) he
      exact False.elim
        (Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
          (t-1) K e hprev (by omega) he h0 (by change 11≤q 1; omega))
    · omega
  have hKL : K+1=L := by
    simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hw
  obtain ⟨hfirst,htail⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
      3 [6,13,0,2+2*z] q K ha (by change 5≤K; omega) hg hip
  change q 0=12 at hfirst
  change OverflowTail [6,13,0,2+2*z] (segment q 1 4) 12 1 1 at htail
  obtain ⟨k,hk,hs⟩ := three_six_thirteen_low_growing_source z hz _ htail
  have hpre : wordPrefix q 5=[12,3,9,10,1+2*z+9*k] := by
    change [q 1,q 2,q 3,q 4]=[3,9,10,1+2*z+9*k] at hs
    change q 0 :: [q 1,q 2,q 3,q 4]=[12,3,9,10,1+2*z+9*k]
    rw [hfirst]
    exact congrArg (List.cons 12) hs
  exact actual_twelve_three_nine_ten_fifth_impossible
    (t-1) K z k e (by omega) hz hk he hpre

private theorem actual_six_thirteen_six_one_fifth_impossible
    (t L z : Nat) (d : Nat → Nat) (hL : 7≤L) (hz : z<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,13,6,1,4+5*z]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip := (image_five q K L d (by omega) hmap).trans hp
  have hip4 := congrArg (fun s : List Nat => s.take 4) hip
  change wordPrefix (nextColumns q K) 4=[6,13,6,1] at hip4
  have hn := short_forward_nongrowing 6 [13,6,1] (by decide) (by decide)
    six_thirteen_six_one_growing_false q K ha (by change 4≤K; omega) hip4
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hno := nongrowing_prefix q K 5 [6,13,6,1,4+5*z] ha (by omega) hn hip
  have hs := six_thirteen_six_one_nongrowing_source z hz _ hno
  exact actual_three_six_thirteen_low_fifth_impossible
    (t-1) K z e (by omega) hz he hs

theorem actual_thirteen_six_thirteen_low_impossible
    (t L r z : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hr : r<2) (hz : z<2) (hrz : r≤z)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[13,6,13,2+9*r,9+9*z]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hip := (image_five q K L d (by omega) hmap).trans hp
  have hzero : nextColumns q K 0=13 := congrArg (fun s : List Nat => s.getD 0 0) hip
  have hn := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hno := nongrowing_prefix q K 5 [13,6,13,2+9*r,9+9*z] ha (by omega) hn hip
  obtain ⟨_hrZero,hs⟩ := thirteen_six_thirteen_low_source r z hr hz hrz _ hno
  exact actual_six_thirteen_six_one_fifth_impossible
    (t-1) K z e (by omega) hz he hs

def FourTenTenSixThirdZeroSource (t L : Nat) (d : Nat → Nat) : Prop :=
  FourTenTenSixGrowingSource t L d ∧
  11≤L ∧
  ∃ e K p r z n,
    Canonical (orbit 196 (t-1)) e K ∧ 10≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    p<2 ∧ r<2 ∧ z<2 ∧ n<2 ∧ r≤z ∧ n≤z ∧
    wordPrefix (columnSum e K) 6=[13,6+9*p,4,2+9*r,9+9*z,5+9*n] ∧
    OverflowTail [10,10,6,11,14] (segment (columnSum e K) 1 5) 13 1 1

theorem refine_four_ten_ten_six_third_zero
    (t L : Nat) (d : Nat → Nat)
    (history : FourTenTenSixGrowingSource t L d) :
    FourTenTenSixThirdZeroSource t L d := by
  have historyCopy := history
  rcases historyCopy with
    ⟨hL,e,K,p,q,r,z,n,he,hK,hKL,hw,hmap,hg,
      hpBit,hqBit,hr,hz,hn,hrz,hnz,hchoice,hprefix,htail⟩
  have hqZero : q=0 := by
    by_cases hzero : q=0
    · exact hzero
    · have hqOne : q=1 := by omega
      have hpZero : p=0 := by omega
      have hpre5 := congrArg (fun s : List Nat => s.take 5) hprefix
      change wordPrefix (columnSum e K) 5=
        [13,6+9*p,4+9*q,2+9*r,9+9*z] at hpre5
      have hbad : wordPrefix (columnSum e K) 5=[13,6,13,2+9*r,9+9*z] := by
        simpa only [hpZero,hqOne,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd]
          using hpre5
      exact False.elim
        (actual_thirteen_six_thirteen_low_impossible
          (t-1) K r z e (by omega) hr hz hrz he hbad)
  have hfixed : wordPrefix (columnSum e K) 6=
      [13,6+9*p,4,2+9*r,9+9*z,5+9*n] := by
    simpa only [hqZero,Nat.mul_zero,Nat.add_zero] using hprefix
  exact ⟨history,hL,e,K,p,r,z,n,he,hK,hKL,hw,hmap,hg,
    hpBit,hr,hz,hn,hrz,hnz,hfixed,htail⟩

#print axioms actual_thirteen_six_thirteen_low_impossible
#print axioms refine_four_ten_ten_six_third_zero

end Actual196FourTenTenSixThirdBitRestriction
