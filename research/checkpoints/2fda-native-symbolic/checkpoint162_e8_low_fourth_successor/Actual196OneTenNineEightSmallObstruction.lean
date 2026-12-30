import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode

/-!
Two actual terminal obstructions for the retained E8 incoming branch.
The second result keeps the source-nine wrap in the third growing frame.
All local positive-time facts follow from the supplied actual width.
Existing head-one incoming and scalar balance APIs have zero helper credit.
-/
namespace Actual196OneTenNineEightSmallObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem ten_after_ten_source
    (a p m : Nat) (ha : a<19) (hp : p<2) (hm : m<2)
    (hy : SevenColumn.carry 10 p=1)
    (he : 10=SevenColumn.lowDigit a 1+SevenColumn.lowDigit 10 p)
    (hr : SevenColumn.carry a m=p) :
    a=18 ∧ p=1 ∧ SevenColumn.carry a 1=1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy he hr ⊢
  omega

private theorem one_ten_eight_three_growing_false
    (s : List Nat) (h : OverflowTail [10,8,3] s 10 1 1) : False := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨m,hm,hr0⟩ := tail0.outer_carry
  obtain ⟨haEq,hpEq,haLow⟩ := ten_after_ten_source a p m ha hp hm hy0 he0 hr0
  rw [haLow,haEq,hpEq] at tail0
  obtain ⟨b,z,_s2,_hs1,hb,hz,_hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨n,hn,hr1⟩ := tail1.outer_carry
  have hf : b=9 ∧ z=0 ∧ SevenColumn.carry b 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he1 hr1 ⊢
    omega
  rw [hf.2.2,hf.1,hf.2.1] at tail1
  obtain ⟨c,r,_s3,_hs2,_hc,hr,hy2,he2,_tail2⟩ := overflow_uncons tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2
  omega

private theorem one_ten_nine_eight_small_growing_false
    (v : Nat) (hv : v≤6) (s : List Nat)
    (h : OverflowTail [10,9,8,v] s 10 1 1) : False := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨m,hm,hr0⟩ := tail0.outer_carry
  obtain ⟨haEq,hpEq,haLow⟩ := ten_after_ten_source a p m ha hp hm hy0 he0 hr0
  rw [haLow,haEq,hpEq] at tail0
  obtain ⟨b,z,_s2,_hs1,hb,hz,_hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨n,hn,hr1⟩ := tail1.outer_carry
  have hf : b=9*z ∧ SevenColumn.carry b 1=z := by
    have hzCases : z=0 ∨ z=1 := by omega
    rcases hzCases with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he1 hr1 ⊢ <;>
      omega
  rw [hf.2,hf.1] at tail1
  obtain ⟨c,r,_s3,_hs2,hc,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨k,hk,hr2⟩ := tail2.outer_carry
  obtain ⟨hcEq,hcLow⟩ := growing_source_balance 0 8 z c r k
    (by decide) (by decide) hz hc hr hk
    (by simpa only [Nat.zero_add] using hy2)
    (by simpa only [Nat.zero_add] using he2) hr2
  rw [hcLow,hcEq] at tail2
  obtain ⟨d,u,_s4,_hs3,_hd,hu,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have hbound := growing_output_bounds 8 r v d u hr hu hy3 he3
  omega

theorem actual_one_ten_eight_three_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,10,8,3]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have h0 : columnSum d L 0=1 := congrArg (fun s : List Nat => s.getD 0 0) hp
  obtain ⟨e,K,he,hw,hmap,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd h0
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change DecimalDigits.carry q K=1 at hg
  have hKL : K+1=L := by
    simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hw
  have hip : wordPrefix (nextColumns q K) 4=[1,10,8,3] := by
    have him : wordPrefix (nextColumns q K) 4=wordPrefix (columnSum d L) 4 := by
      change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,nextColumns q K 3]=[columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
      rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),hmap 3 (by omega)]
    exact him.trans hp
  obtain ⟨_hfirst,htail⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
      1 [10,8,3] q K ha (by change 4≤K; omega) hg hip
  change OverflowTail [10,8,3] (segment q 1 3) 10 1 1 at htail
  exact one_ten_eight_three_growing_false _ htail

theorem actual_one_ten_nine_eight_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 6≤L) (hv : v≤6)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,10,9,8,v]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have h0 : columnSum d L 0=1 := congrArg (fun s : List Nat => s.getD 0 0) hp
  obtain ⟨e,K,he,hw,hmap,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd h0
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change DecimalDigits.carry q K=1 at hg
  have hKL : K+1=L := by
    simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hw
  have hip : wordPrefix (nextColumns q K) 5=[1,10,9,8,v] := by
    have him : wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d L) 5 := by
      change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,nextColumns q K 3,nextColumns q K 4]=[columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
      rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),hmap 3 (by omega),hmap 4 (by omega)]
    exact him.trans hp
  obtain ⟨_hfirst,htail⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
      1 [10,9,8,v] q K ha (by change 5≤K; omega) hg hip
  change OverflowTail [10,9,8,v] (segment q 1 4) 10 1 1 at htail
  exact one_ten_nine_eight_small_growing_false v hv _ htail

#print axioms actual_one_ten_eight_three_impossible
#print axioms actual_one_ten_nine_eight_small_impossible

end Actual196OneTenNineEightSmallObstruction
