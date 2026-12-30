import P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineBalances

/-!
Exclude the third-nine branch of the SAME [16,18,9*b,...] predecessor.
Each nongrowing step retains the genuine canonical row and all pointwise
columns. The final [1,1,3,1] row has a genuine growing predecessor, whose
fourth output is too small. Width>=5 supplies all positive-age premises;
no extra original time hypothesis is introduced.
Source-only preparation; independent review and native execution are pending.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
  (actual_head_one_growing_predecessor)
open Actual196FourteenSourceEighteenZeroReturn
  (actual_width_four_positive image_four growing_four_frame
   short_forward_nongrowing actual_nongrowing_four_relation
   forward_head_gt_ten_nongrowing)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_five_family_one_one_three_one_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,1,3,1]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨_hzero,htail⟩ := growing_four_frame 1 1 3 1
    (by decide) (by decide) q K ha (by omega) ho hip
  exact five_family_equal_second_small_fourth_impossible 1 3 1
    (by decide) (by decide) (by decide) _ htail

theorem actual_five_family_two_two_six_three_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,2,6,3]) : False := by
  have hdead : ∀ s, OverflowTail [2,6,3] s 11 1 1 → False := by
    intro s h
    exact five_family_equal_second_small_fourth_impossible 2 6 3
      (by decide) (by decide) (by decide) s h
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [2,2,6,3] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 2 [2,6,3] (by decide) (by decide)
      hdead q K ha (by change 4 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 2 6 3 d hL hd hp hmode
  have hs := five_family_two_two_six_three_nongrowing_source _ hno
  exact actual_five_family_one_one_three_one_impossible (t-1) K e
    (by omega) he hs

theorem actual_five_family_four_four_twelve_seven_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,4,12,7]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [4,4,12,7] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 4 [4,12,7] (by decide) (by decide)
      (five_family_four_four_twelve_growing_impossible 7)
      q K ha (by change 4 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 4 4 12 7 d hL hd hp hmode
  have hs := five_family_four_four_twelve_seven_nongrowing_source _ hno
  exact actual_five_family_two_two_six_three_impossible (t-1) K e
    (by omega) he hs

theorem actual_five_family_eight_nine_four_high_impossible
    (t L k : Nat) (d : Nat → Nat) (hk : k < 2) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,9,4,15+k]) : False := by
  have hdead : ∀ s, OverflowTail [9,4,15+k] s 17 1 1 → False := by
    intro s h
    have hb := five_family_eight_nine_four_growing_upper (15+k) s h
    omega
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [8,9,4,15+k] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 8 [9,4,15+k] (by decide) (by decide)
      hdead q K ha (by change 4 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 8 9 4 (15+k) d hL hd hp hmode
  have hs := five_family_eight_nine_four_high_nongrowing_source k hk _ hno
  exact actual_five_family_four_four_twelve_seven_impossible (t-1) K e
    (by omega) he hs

theorem actual_five_family_sixteen_eighteen_nine_impossible
    (t L v : Nat) (d : Nat → Nat)
    (hv : v = 10 ∨ v = 13 ∨ v = 18) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,18,9,v]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [16,18,9,v] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha _hK hip
    have hhead := congrArg (fun s : List Nat => s.headD 0) hip
    change nextColumns q K 0 = 16 at hhead
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 16 18 9 v d hL hd hp hmode
  obtain ⟨k,hk,hs⟩ := five_family_sixteen_eighteen_nine_nongrowing_cases v hv _ hno
  exact actual_five_family_eight_nine_four_high_impossible (t-1) K k e
    hk (by omega) he hs

#print axioms actual_five_family_one_one_three_one_impossible
#print axioms actual_five_family_two_two_six_three_impossible
#print axioms actual_five_family_four_four_twelve_seven_impossible
#print axioms actual_five_family_eight_nine_four_high_impossible
#print axioms actual_five_family_sixteen_eighteen_nine_impossible

end Actual196TwoFourteenOuterOneZero
