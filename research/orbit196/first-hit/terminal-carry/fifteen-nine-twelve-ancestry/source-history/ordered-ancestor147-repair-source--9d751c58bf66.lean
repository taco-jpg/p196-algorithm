import Lean
import P196.Actual196FifteenNineTwelveIncoming

/-! The actual sixteen-seven-seventeen prefix is excluded.
This removes exactly the a=0,b=1 corner of the SAME growing ancestor
[16,7+9*a,8+9*b]. All other original history witnesses remain. -/
namespace Actual196FifteenNineTwelveOrderedAncestorBits

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FifteenNineTwelveIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem eight_three_eighteen_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [8,3,18] s 0 0) : False := by
  obtain ⟨A,z0,_s1,_hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=4 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 8 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,_hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ z1=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 3 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,_hs2,hC,hz2,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2
  omega

private theorem sixteen_seven_seventeen_nongrowing_source
    (s : List Nat) (h : NoOverflow [16,7,17] s 0 0) :
    s=[8,3,18] := by
  obtain ⟨A,z0,s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=8 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 16 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=3 ∧ z1=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 7 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=18 :=
    (nongrowing_inverse_unique 17 C 0 1 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2).1
  have hs3 : s3=[] := by cases tail2 <;> rfl
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2]

private theorem image_three
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (hL : 3≤L)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 3=wordPrefix (columnSum d L) 3 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2]
  rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega)]

theorem actual_eight_three_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[8,3,18]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hmap).trans hp
  have hdead : ∀ s, OverflowTail [3,18] s 17 1 1 → False := by
    intro s htail
    obtain ⟨A,z,_s1,_hs,_hA,hz,hy,hemit,_tail⟩ := overflow_uncons htail
    have hbound := growing_output_bounds 8 1 3 A z (by decide) hz hy hemit
    omega
  have ho := short_forward_nongrowing 8 [3,18]
    (by decide) (by decide) hdead q K ha (by change 3≤K; omega) hip
  have hno := nongrowing_prefix q K 3 [8,3,18] ha (by omega) ho hip
  exact eight_three_eighteen_nongrowing_impossible _ hno

theorem actual_sixteen_seven_seventeen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[16,7,17]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hmap).trans hp
  have hhead : nextColumns q K 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 3 [16,7,17] ha (by omega) ho hip
  have hprefix := sixteen_seven_seventeen_nongrowing_source _ hno
  exact actual_eight_three_eighteen_impossible (t-1) K e (by omega) he hprefix

theorem actual_sixteen_seven_eight_ordered_bits
    (t L a b : Nat) (d : Nat → Nat) (hL : 4≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[16,7+9*a,8+9*b]) : b≤a := by
  by_cases hgood : b≤a
  · exact hgood
  · have ha0 : a=0 := by omega
    have hb1 : b=1 := by omega
    have hbad : wordPrefix (columnSum d L) 3=[16,7,17] := by
      simpa only [ha0,hb1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using hp
    exact False.elim (actual_sixteen_seven_seventeen_impossible t L d hL hd hbad)


def OrderedAncestorBitsHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  FifteenNineTwelveActualHistory t L d ∧
  ∃ e K f J a b,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 5≤K ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ J+1=K ∧ 4≤J ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 3=[7,14,15] ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J=1 ∧ a<2 ∧ b<2 ∧
    wordPrefix (columnSum f J) 3=[16,7+9*a,8+9*b] ∧
    t-1<t ∧ (t-1)-1<t-1 ∧ b≤a

theorem refine_ordered_ancestor_bits
    (t L : Nat) (d : Nat → Nat) (h : FifteenNineTwelveActualHistory t L d) :
    OrderedAncestorBitsHistory t L d := by
  obtain ⟨e,K,f,J,a,b,he,hKL,hK,hf,hJK,hJ,heWidth,heMap,heMode,hePrefix,
    hfWidth,hfMap,hfMode,ha,hb,hfPrefix,heAge,hfAge⟩ := h.2.2.2
  have hord := actual_sixteen_seven_eight_ordered_bits
    ((t-1)-1) J a b f hJ ha hb hf hfPrefix
  exact ⟨h,e,K,f,J,a,b,he,hKL,hK,hf,hJK,hJ,heWidth,heMap,heMode,hePrefix,
    hfWidth,hfMap,hfMode,ha,hb,hfPrefix,heAge,hfAge,hord⟩

end Actual196FifteenNineTwelveOrderedAncestorBits

#print axioms Actual196FifteenNineTwelveOrderedAncestorBits.actual_eight_three_eighteen_impossible
#print axioms Actual196FifteenNineTwelveOrderedAncestorBits.actual_sixteen_seven_seventeen_impossible
#print axioms Actual196FifteenNineTwelveOrderedAncestorBits.actual_sixteen_seven_eight_ordered_bits
#print axioms Actual196FifteenNineTwelveOrderedAncestorBits.refine_ordered_ancestor_bits
