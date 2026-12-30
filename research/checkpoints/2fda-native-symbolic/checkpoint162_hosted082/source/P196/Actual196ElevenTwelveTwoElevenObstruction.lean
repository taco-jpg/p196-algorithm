import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode

/-!
The remaining high-fourth source bit is constrained by actual ancestry.
The two one-nine-small private declarations are exact attributed copies
from accepted cf54f55ccdc45f2504d172ef4596e1b28e4e1b52 (historical afc0574c).
They receive no new mathematical credit.
-/
namespace Actual196ElevenTwelveTwoElevenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000



private theorem one_nine_small_growing_impossible
    (u : Nat) (hu : u ≤ 6) (s : List Nat)
    (h : OverflowTail [9,u] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨haeq,hlow⟩ := growing_source_balance 1 8 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,haeq] at hv2
  rw [haeq] at hy2
  have hbound := growing_output_bounds 8 z u b w hz hw hy2 hv2
  omega

private theorem actual_one_nine_small_impossible
    (t L u : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hu : u ≤ 6)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,9,u]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hzero := short_forward_nongrowing 1 [9,u] (by decide) (by decide)
    (one_nine_small_growing_impossible u hu) q K ha
    (by change 3 ≤ K; omega) hip
  omega

private theorem two_eighteen_two_nongrowing_source
    (xs : List Nat) (h : NoOverflow [2,18,2] xs 0 0) :
    xs=[1,9,1] := by
  obtain ⟨a,z,_s1,hs0,ha,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a=1 ∧ z=0 ∧ SevenColumn.carry a 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨b,w,_s2,hs1,hb,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : b=9 ∧ w=0 ∧ SevenColumn.carry b 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨c,v,_s3,hs2,hc,hv,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : c=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2
    omega
  cases tail2
  rw [hs0,hs1,hs2,hf0.1,hf1.1,hf2]

private theorem two_eighteen_growing_false
    (xs : List Nat) (h : OverflowTail [18] xs 11 1 1) : False := by
  obtain ⟨a,z,_s,_hs,_ha,hz,hy,he,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 2 1 18 a z (by decide) hz hy he
  omega

private theorem five_sixteen_growing_false
    (xs : List Nat) (h : OverflowTail [16] xs 14 1 1) : False := by
  obtain ⟨a,z,_s,_hs,_ha,hz,hy,he,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 5 1 16 a z (by decide) hz hy he
  omega


private theorem five_sixteen_nongrowing_source
    (b : Nat) (hb : b<2) (xs : List Nat)
    (h : NoOverflow [5,16,5*b] xs 0 0) :
    b=1 ∧ xs=[2,18,2] := by
  obtain ⟨a,z,_s1,hs0,ha,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a=2 ∧ z=1 ∧ SevenColumn.carry a 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨c,w,_s2,hs1,hc,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : c=18 ∧ w=0 ∧ SevenColumn.carry c 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨d,v,_s3,hs2,hd,hv,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : b=1 ∧ d=2 := by
    have finite_column : ∀ (bb : Fin 2) (dd : Fin 19) (vv : Fin 2),
        SevenColumn.carry dd.val vv.val = 0 →
        5*bb.val = SevenColumn.lowDigit dd.val 1 + SevenColumn.lowDigit dd.val vv.val →
        bb.val=1 ∧ dd.val=2 := by decide +kernel
    exact finite_column ⟨b,hb⟩ ⟨d,hd⟩ ⟨v,hv⟩ hy2 he2
  cases tail2
  refine ⟨hf2.1,?_⟩
  rw [hs0,hs1,hs2,hf0.1,hf1.1,hf2.2]

private theorem eleven_twelve_nongrowing_source
    (b : Nat) (hb : b<2) (xs : List Nat)
    (h : NoOverflow [11,12,2+9*b] xs 0 0) :
    xs=[5,16,5*b] := by
  obtain ⟨a,z,_s1,hs0,ha,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a=5 ∧ z=1 ∧ SevenColumn.carry a 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨c,w,_s2,hs1,hc,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : c=16 ∧ w=0 ∧ SevenColumn.carry c 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨d,v,_s3,hs2,hd,hv,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : d=5*b := by
    have hbCases : b=0 ∨ b=1 := by omega
    rcases hbCases with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at hy2 he2 ⊢ <;>
      omega
  cases tail2
  rw [hs0,hs1,hs2,hf0.1,hf1.1,hf2]


private theorem actual_two_eighteen_two_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,18,2]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let a := columnSum e K
  have ha : Admissible K a := canonical_admissible _ _ _ he
  change nextWidth a K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip := (image_three a K L d (by omega) hcols).trans hp
  have hip2 : wordPrefix (nextColumns a K) 2=[2,18] := by
    exact congrArg (List.take 2) hip
  have ho := short_forward_nongrowing 2 [18] (by decide) (by decide)
    two_eighteen_growing_false a K ha (by change 2≤K; omega) hip2
  have hKL : K=L := by simpa only [nextWidth,ho,if_true] using hw
  have hno := nongrowing_prefix a K 3 [2,18,2] ha (by omega) ho hip
  have hs := two_eighteen_two_nongrowing_source _ hno
  exact actual_one_nine_small_impossible (t-1) K 1 e (by omega) (by decide) he hs

private theorem actual_five_sixteen_zero_or_five_impossible
    (t L b : Nat) (d : Nat → Nat) (hL : 4≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,16,5*b]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let a := columnSum e K
  have ha : Admissible K a := canonical_admissible _ _ _ he
  change nextWidth a K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip := (image_three a K L d (by omega) hcols).trans hp
  have hip2 : wordPrefix (nextColumns a K) 2=[5,16] := by
    exact congrArg (List.take 2) hip
  have ho := short_forward_nongrowing 5 [16] (by decide) (by decide)
    five_sixteen_growing_false a K ha (by change 2≤K; omega) hip2
  have hKL : K=L := by simpa only [nextWidth,ho,if_true] using hw
  have hno := nongrowing_prefix a K 3 [5,16,5*b] ha (by omega) ho hip
  obtain ⟨_hbOne,hs⟩ := five_sixteen_nongrowing_source b hb _ hno
  exact actual_two_eighteen_two_impossible (t-1) K e (by omega) he hs


theorem actual_eleven_twelve_two_or_eleven_impossible
    (t L b : Nat) (d : Nat → Nat) (hL : 4≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[11,12,2+9*b]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let a := columnSum e K
  have ha : Admissible K a := canonical_admissible _ _ _ he
  change nextWidth a K=L at hw
  have hip := (image_three a K L d (by omega) hcols).trans hp
  have hhead : nextColumns a K 0=11 := congrArg (fun xs : List Nat => xs.getD 0 0) hip
  have ho := forward_head_gt_ten_nongrowing a K ha (by omega)
  have hKL : K=L := by simpa only [nextWidth,ho,if_true] using hw
  have hno := nongrowing_prefix a K 3 [11,12,2+9*b] ha (by omega) ho hip
  have hs := eleven_twelve_nongrowing_source b hb _ hno
  exact actual_five_sixteen_zero_or_five_impossible (t-1) K b e (by omega) hb he hs

theorem actual_eleven_source_first_bit_zero
    (t L p q : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hpBit : p<2) (hqBit : q<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[11,3+9*p,2+9*q]) : p=0 := by
  by_cases hp0 : p=0
  · exact hp0
  · have hp1 : p=1 := by omega
    have hs : wordPrefix (columnSum d L) 3=[11,12,2+9*q] := by
      simpa only [hp1,Nat.mul_one,Nat.reduceAdd] using hp
    exact False.elim (actual_eleven_twelve_two_or_eleven_impossible t L q d hL hqBit hd hs)

#print axioms actual_eleven_twelve_two_or_eleven_impossible
#print axioms actual_eleven_source_first_bit_zero

end Actual196ElevenTwelveTwoElevenObstruction
