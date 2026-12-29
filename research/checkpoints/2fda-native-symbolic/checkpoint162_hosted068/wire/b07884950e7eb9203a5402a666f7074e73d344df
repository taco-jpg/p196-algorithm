import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyNineNineTenIncomingBalances

/-! Complete actual fourth-column obstructions force the SAME Q predecessor
to be nongrowing. Every local positive-time fact comes from the accepted
actual canonical-width adapter; no new original-time premise is used. -/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_five_family_four_ten_one_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,10,1,18]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [4,10,1,18] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 4 [10,1,18] (by decide) (by decide)
      five_family_four_ten_one_eighteen_growing_impossible q K ha
      (by change 4 ≤ K; exact hK) hip
  obtain ⟨_e,_K,_he,_hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 4 10 1 18 d hL hd hp hmode
  exact five_family_four_ten_one_eighteen_nongrowing_impossible _ hno

theorem actual_five_family_nine_zero_four_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,0,4,16]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [9,0,4,16] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    apply short_forward_nongrowing 9 [0,4,16] (by decide) (by decide)
      (q := q) (K := K) (ha := ha) (hK := by change 4 ≤ K; exact hK)
      (hp := hip)
    intro s h
    obtain ⟨A,a,_s1,_hs,_hA,haBit,_hy,hv,_tail⟩ := overflow_uncons h
    change 0 = (A+1)%10+(18+a)%10 at hv
    omega
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 9 0 4 16 d hL hd hp hmode
  have hs := five_family_nine_zero_four_sixteen_nongrowing_source _ hno
  exact actual_five_family_four_ten_one_eighteen_impossible
    (t-1) K e (by omega) he hs

theorem actual_five_family_eighteen_zero_nine_twelve_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [18,0,9,12]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [18,0,9,12] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha _hK hip
    have hhead := congrArg (fun s : List Nat => s.headD 0) hip
    change nextColumns q K 0 = 18 at hhead
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 18 0 9 12 d hL hd hp hmode
  have hs := five_family_eighteen_zero_nine_twelve_nongrowing_source _ hno
  exact actual_five_family_nine_zero_four_sixteen_impossible
    (t-1) K e (by omega) he hs

theorem actual_five_family_nine_nine_ten_two_plus_nongrowing_predecessor
    (t L a : Nat) (d : Nat → Nat) (hL : 6 ≤ L) (ha : a < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,9,10,2+9*a]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [9,9,10,2+9*a] (wordPrefix (columnSum e K) 4) 0 0 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hmap).trans hp
  have ho : DecimalDigits.carry q K = 0 := by
    by_cases hz : DecimalDigits.carry q K = 0
    · exact hz
    · have hbound := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
      have ho1 : DecimalDigits.carry q K = 1 := by omega
      obtain ⟨hzero,htail⟩ := growing_four_frame 9 9 10 (2+9*a)
        (by decide) (by decide) q K hadm (by omega) ho1 hip
      obtain ⟨_ha0,hsegment⟩ :=
        five_family_nine_nine_ten_two_plus_growing_source a ha _ htail
      have hs : wordPrefix q 4 = [18,0,9,12] := by
        have h := congrArg (fun s : List Nat => 18 :: s) hsegment
        change [18,q 1,q 2,q 3] = [18,0,9,12] at h
        rw [prefix_four,hzero]
        exact h
      exact False.elim
        (actual_five_family_eighteen_zero_nine_twelve_impossible
          (t-1) K e hK he hs)
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  exact ⟨e,K,he,hKL,hw,hmap,ho,
    nongrowing_prefix q K 4 [9,9,10,2+9*a] hadm (by omega) ho hip⟩

#print axioms actual_five_family_four_ten_one_eighteen_impossible
#print axioms actual_five_family_nine_zero_four_sixteen_impossible
#print axioms actual_five_family_eighteen_zero_nine_twelve_impossible
#print axioms actual_five_family_nine_nine_ten_two_plus_nongrowing_predecessor

end Actual196TwoFourteenOuterOneZero
