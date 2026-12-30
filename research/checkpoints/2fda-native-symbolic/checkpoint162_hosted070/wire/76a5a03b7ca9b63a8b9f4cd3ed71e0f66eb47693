import P196.Actual196FiveFamilyFinalFReuse
import P196.Actual196FourteenSourceNineReturnSlice02

/-!
The zero-bit F arm needs the formerly unexcluded fifth9 at [5,4,11,11,9].
Its growing source actually permits the stronger three-column obstruction below.
The existing [3,12,v<8] endpoint is reused with its exact width4 guard.
No existing large-fourth theorem or historical helper receives new credit.
-/
namespace Actual196FiveFamilyFinalFZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem seven_four_ten_nongrowing_source
    (src : List Nat) (h : NoOverflow [7,4,10] src 0 0) :
    src = [3,12,4] := by
  obtain ⟨a,z,_s1,hs1,ha,hz,hy,hv,tail1⟩ := nongrowing_uncons h
  obtain ⟨heq,hport,hlow⟩ := nongrowing_inverse_unique 7 a 0 0 z
    (by decide) (by decide) (by decide) ha (by decide) hz hy hv
  have ha3 : a = 3 := by simpa using heq
  have hz1 : z = 1 := by simpa using hport
  rw [hlow,hz1] at tail1
  obtain ⟨b,w,_s2,hs2,hb,hw,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 4 b 0 1 w
    (by decide) (by decide) (by decide) hb (by decide) hw hy2 hv2
  have hb12 : b = 12 := by simpa using heq2
  have hw0 : w = 0 := by simpa using hport2
  rw [hlow2,hw0] at tail2
  obtain ⟨c,x,_s3,hs3,hc,hx,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 10 c 1 0 x
    (by decide) (by decide) (by decide) hc (by decide) hx hy3 hv3
  have hc4 : c = 4 := by simpa using heq3
  cases tail3
  rw [hs1,hs2,hs3,ha3,hb12,hc4]

private theorem fourteen_nine_one_nongrowing_source
    (src : List Nat) (h : NoOverflow [14,9,1] src 0 0) :
    src = [7,4,10] := by
  obtain ⟨a,z,_s1,hs1,ha,hz,hy,hv,tail1⟩ := nongrowing_uncons h
  obtain ⟨heq,hport,hlow⟩ := nongrowing_inverse_unique 14 a 0 0 z
    (by decide) (by decide) (by decide) ha (by decide) hz hy hv
  have ha7 : a = 7 := by simpa using heq
  have hz0 : z = 0 := by simpa using hport
  rw [hlow,hz0] at tail1
  obtain ⟨b,w,_s2,hs2,hb,hw,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hb4,hw1,hlow2⟩ := nine_zero_ports b w hb hw hy2 hv2
  rw [hlow2,hw1] at tail2
  obtain ⟨c,x,_s3,hs3,hc,hx,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 1 c 0 1 x
    (by decide) (by decide) (by decide) hc (by decide) hx hy3 hv3
  have hc10 : c = 10 := by simpa using heq3
  cases tail3
  rw [hs1,hs2,hs3,ha7,hb4,hc10]

theorem actual_seven_four_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,4,10]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hip := (image_three q K L d (by omega) hmap).trans hp
  have hdead : ∀ src, OverflowTail [4,10] src 16 1 1 → False := by
    intro src h
    obtain ⟨a,z,_s,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at hv
    omega
  have ho := short_forward_nongrowing 7 [4,10] (by decide) (by decide)
    hdead q K ha (by change 3 ≤ K; omega) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 3 [7,4,10] ha (by omega) ho hip
  have hs := seven_four_ten_nongrowing_source _ hno
  exact Actual196FourteenSourceNineReturnSlice.actual_three_twelve_small_impossible
    (t-1) K 4 e (by omega) (by decide) he hs

theorem actual_fourteen_nine_one_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [14,9,1]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hip := (image_three q K L d (by omega) hmap).trans hp
  have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 3 [14,9,1] ha (by omega) ho hip
  have hs := fourteen_nine_one_nongrowing_source _ hno
  exact actual_seven_four_ten_impossible (t-1) K e (by omega) he hs

theorem actual_five_four_eleven_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,4,11]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hmap).trans hp
  by_cases ho : DecimalDigits.carry q K = 0
  · have hno := nongrowing_prefix q K 3 [5,4,11] ha (by omega) ho hip
    have hs := Actual196FiveFamilyFinalFReuse.five_four_eleven_nongrowing_source _ hno
    exact Actual196FiveFamilyFinalFReuse.actual_two_twelve_five_impossible
      (t-1) K e hK he hs
  · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hip
    have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hip
    have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hip
    change nextColumns q K 0 = 5 at h0
    change nextColumns q K 1 = 4 at h1
    change nextColumns q K 2 = 11 at h2
    have hip4 : wordPrefix (nextColumns q K) 4 =
        [5,4,11,nextColumns q K 3] := by
      rw [prefix_four,h0,h1,h2]
    obtain ⟨hq0,htail⟩ := growing_four_frame 5 4 11 (nextColumns q K 3)
      (by decide) (by decide) q K ha hK ho1 hip4
    change q 0 = 14 at hq0
    change OverflowTail [4,11,nextColumns q K 3] (segment q 1 3) 14 1 1 at htail
    obtain ⟨a,z,_s1,hs1,ha1,hz,hy,hv,tail1⟩ := overflow_uncons htail
    obtain ⟨_hpone,hz0,ha9,hlow⟩ := growing_minus_one_balance
      5 1 a z (by decide) (by decide) ha1 hz hy hv
    rw [hlow,ha9,hz0] at tail1
    obtain ⟨b,w,_s2,hs2,hb,hwbit,hy2,hv2,tail2⟩ := overflow_uncons tail1
    obtain ⟨r,hr,hrev⟩ := tail2.outer_carry
    have hbw : b = 1 ∧ w = 0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2 hrev
      omega
    have hq1 := congrArg (fun xs : List Nat => xs.getD 0 0) hs1
    change q 1 = a at hq1
    have hq2 := congrArg (fun xs : List Nat => xs.getD 1 0) hs1
    rw [hs2] at hq2
    change q 2 = b at hq2
    have hs : wordPrefix q 3 = [14,9,1] := by
      rw [prefix_three,hq0,hq1,hq2,ha9,hbw.1]
    exact actual_fourteen_nine_one_impossible (t-1) K e hK he hs

end Actual196FiveFamilyFinalFZero

#print axioms Actual196FiveFamilyFinalFZero.actual_seven_four_ten_impossible
#print axioms Actual196FiveFamilyFinalFZero.actual_fourteen_nine_one_impossible
#print axioms Actual196FiveFamilyFinalFZero.actual_five_four_eleven_impossible
