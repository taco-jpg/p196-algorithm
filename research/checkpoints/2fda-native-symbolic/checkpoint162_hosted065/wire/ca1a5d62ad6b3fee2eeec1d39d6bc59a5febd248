import P196.Actual196FiveFamilyFinalFBalances

/-!
New fifth-specific exclusions required by the retained F branch.
The old three/four-column obstructions are invoked through the attributed
reuse module; every inverse step below uses the SAME actual predecessor.
-/
namespace Actual196FiveFamilyFinalF

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FiveFamilyFinalFReuse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


private theorem four_fourteen_growing_impossible
    (C E : Nat) (src : List Nat)
    (h : OverflowTail [14,16,C,E] src 13 1 1) : False := by
  obtain ⟨a,z,_s,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  have hm := Nat.mod_lt (a+1) (by decide : 0 < 10)
  simp only [SevenColumn.lowDigit] at hv
  omega

theorem actual_two_seven_eight_bad_fifth_impossible
    (t L C E : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hcase : (C = 2 ∧ E = 4) ∨ (C = 4 ∧ E = 14))
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,7,8,C,E]) : False := by
  have ht := Actual196FiveFamilyFinalFReuse.actual_width_seven_time t L d hL hd
  have hp4 := first_four_of_five (columnSum d L) 2 7 8 C E hp
  obtain ⟨e,K,he,hKL,hw,hmap,ho⟩ :=
    Actual196NineNineSixteenIncomingModes.actual_two_seven_eight_growing_predecessor
      C t L d (by omega) (by omega) hd hp4
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_five q K L d (by omega) hmap).trans hp
  obtain ⟨_hzero,htail⟩ := growing_five_frame 2 7 8 C E q K ha (by omega) ho hip
  change OverflowTail [7,8,C,E] (segment q 1 4) 11 1 1 at htail
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact two_seven_eight_two_fifth_growing_impossible _ htail
  · exact two_seven_eight_four_fifth_growing_impossible _ htail

theorem actual_four_fourteen_sixteen_bad_fifth_impossible
    (t L C E : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hcase : (C = 4 ∧ E = 9) ∨ (C = 9 ∧ E = 8))
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [4,14,16,C,E]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_five_relation t L 4 14 16 C E d (by omega) hd hp
      (fun q K ha hK hip =>
        short_forward_nongrowing 4 [14,16,C,E] (by decide) (by decide)
          (four_fourteen_growing_impossible C E) q K ha
          (by change 5 ≤ K; omega) hip)
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hs := ng_four_fourteen_sixteen_four _ hno
    exact actual_two_seven_eight_bad_fifth_impossible (t-1) K 2 4 e
      (by omega) (Or.inl ⟨rfl,rfl⟩) he hs
  · have hs := ng_four_fourteen_sixteen_nine _ hno
    exact actual_two_seven_eight_bad_fifth_impossible (t-1) K 4 14 e
      (by omega) (Or.inr ⟨rfl,rfl⟩) he hs

theorem actual_nine_nine_thirteen_special_fifths_impossible
    (t L C E : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hcase : (C = 0 ∧ E = 9) ∨ (C = 0 ∧ E = 18) ∨
      (C = 9 ∧ E = 18) ∨ (C = 18 ∧ E = 18))
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,9,13,C,E]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_five_relation t L 9 9 13 C E d (by omega) hd hp (by
      intro q K ha hK hip
      have hip3 := first_three_of_five (nextColumns q K) 9 9 13 C E hip
      exact Actual196FiveFamilyFinalFReuse.forward_nine_nine_large_nongrowing
        q K 13 ha (by omega) (by decide) hip3)
  have hs := nongrowing_nine_nine_thirteen_cases C E hcase _ hno
  rcases hs with ⟨A,B,hs⟩ | hs | hs
  · have ht := Actual196FiveFamilyFinalFReuse.actual_width_seven_time
      (t-1) K e (by omega) he
    have hs4 := first_four_of_five (columnSum e K) 4 9 16 A B hs
    exact Actual196FiveFamilyFinalFReuse.actual_four_nine_sixteen_impossible
      (t-1) K A e (by omega) (by omega) he hs4
  · exact actual_four_fourteen_sixteen_bad_fifth_impossible
      (t-1) K 4 9 e (by omega) (Or.inl ⟨rfl,rfl⟩) he hs
  · exact actual_four_fourteen_sixteen_bad_fifth_impossible
      (t-1) K 9 8 e (by omega) (Or.inr ⟨rfl,rfl⟩) he hs

theorem actual_five_four_eleven_eleven_high_fifth_impossible
    (t L E : Nat) (d : Nat → Nat) (hL : 6 ≤ L) (hE : 10 ≤ E)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,4,11,11,E]) : False := by
  obtain ⟨e,K,he,hKL,_hw,hmap,ho,_hno⟩ :=
    actual_nongrowing_five_relation t L 5 4 11 11 E d hL hd hp
      (fun q K ha hK hip =>
        short_forward_nongrowing 5 [4,11,11,E] (by decide) (by decide)
          (five_four_eleven_eleven_fifth_growing_impossible E hE) q K ha
          (by change 5 ≤ K; omega) hip)
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_five q K L d (by omega) hmap).trans hp
  have hip3 := first_three_of_five (nextColumns q K) 5 4 11 11 E hip
  have hno3 := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 3 [5,4,11] ha (by omega) ho hip3
  have hs := Actual196FiveFamilyFinalFReuse.five_four_eleven_nongrowing_source _ hno3
  exact Actual196FiveFamilyFinalFReuse.actual_two_twelve_five_impossible
    (t-1) K e (by omega) he hs

theorem actual_ten_nine_three_special_fifths_impossible
    (t L C E : Nat) (d : Nat → Nat) (hL : 8 ≤ L)
    (hcase : (C = 4 ∧ E = 9) ∨ (C = 4 ∧ E = 18) ∨ (C = 13 ∧ E = 18))
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,9,3,C,E]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 7 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hmap).trans hp
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKL : K = L := by simpa [nextWidth,ho] using hw
    have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 5 [10,9,3,C,E] ha (by omega) ho hip
    rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hs := ng_ten_nine_three_four 9 (Or.inl rfl) _ hno
      rcases hs with hs | hs
      · exact actual_five_four_eleven_eleven_high_fifth_impossible
          (t-1) K 14 e (by omega) (by decide) he hs
      · exact actual_five_four_eleven_eleven_high_fifth_impossible
          (t-1) K 18 e (by omega) (by decide) he hs
    · have hs := ng_ten_nine_three_four 18 (Or.inr rfl) _ hno
      rcases hs with hs | hs
      · exact actual_five_four_eleven_eleven_high_fifth_impossible
          (t-1) K 14 e (by omega) (by decide) he hs
      · exact actual_five_four_eleven_eleven_high_fifth_impossible
          (t-1) K 18 e (by omega) (by decide) he hs
    · have hs := ng_ten_nine_three_thirteen _ hno
      have hs4 := first_four_of_five q 5 4 11 16 8 hs
      exact Actual196FiveFamilyFinalFReuse.actual_five_four_eleven_large_impossible
        (t-1) K 16 e (by omega) (by decide) he hs4
  · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨hzero,htail⟩ := growing_five_frame 10 9 3 C E q K ha (by omega) ho1 hip
    change q 0 = 9 at hzero
    change OverflowTail [9,3,C,E] (segment q 1 4) 9 0 1 at htail
    have hs := growing_ten_nine_three_cases C E hcase _ htail
    rcases hs with hs | hs | hs | hs
    · have hpq := prefix_five_of_tail q 9 9 13 0 9 hzero hs
      exact actual_nine_nine_thirteen_special_fifths_impossible
        (t-1) K 0 9 e hK (Or.inl ⟨rfl,rfl⟩) he hpq
    · have hpq := prefix_five_of_tail q 9 9 13 0 18 hzero hs
      exact actual_nine_nine_thirteen_special_fifths_impossible
        (t-1) K 0 18 e hK (Or.inr (Or.inl ⟨rfl,rfl⟩)) he hpq
    · have hpq := prefix_five_of_tail q 9 9 13 9 18 hzero hs
      exact actual_nine_nine_thirteen_special_fifths_impossible
        (t-1) K 9 18 e hK (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))) he hpq
    · have hpq := prefix_five_of_tail q 9 9 13 18 18 hzero hs
      exact actual_nine_nine_thirteen_special_fifths_impossible
        (t-1) K 18 18 e hK (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))) he hpq

theorem actual_one_zero_thirteen_seven_thirteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 9 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,0,13,7,13]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  have hhead := congrArg (fun xs : List Nat => xs.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hw,hmap,ho⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  have hip := (image_five q K L d (by omega) hmap).trans hp
  obtain ⟨hzero,htail⟩ := growing_five_frame 1 0 13 7 13 q K ha (by omega) ho hip
  change q 0 = 10 at hzero
  change OverflowTail [0,13,7,13] (segment q 1 4) 10 1 1 at htail
  have hs := growing_one_zero_thirteen_seven_thirteen _ htail
  rcases hs with hs | hs | hs
  · have hpq := prefix_five_of_tail q 10 9 3 4 9 hzero hs
    exact actual_ten_nine_three_special_fifths_impossible
      (t-1) K 4 9 e (by omega) (Or.inl ⟨rfl,rfl⟩) he hpq
  · have hpq := prefix_five_of_tail q 10 9 3 4 18 hzero hs
    exact actual_ten_nine_three_special_fifths_impossible
      (t-1) K 4 18 e (by omega) (Or.inr (Or.inl ⟨rfl,rfl⟩)) he hpq
  · have hpq := prefix_five_of_tail q 10 9 3 13 18 hzero hs
    exact actual_ten_nine_three_special_fifths_impossible
      (t-1) K 13 18 e (by omega) (Or.inr (Or.inr ⟨rfl,rfl⟩)) he hpq

end Actual196FiveFamilyFinalF

#print axioms Actual196FiveFamilyFinalF.actual_two_seven_eight_bad_fifth_impossible
#print axioms Actual196FiveFamilyFinalF.actual_four_fourteen_sixteen_bad_fifth_impossible
#print axioms Actual196FiveFamilyFinalF.actual_nine_nine_thirteen_special_fifths_impossible
#print axioms Actual196FiveFamilyFinalF.actual_five_four_eleven_eleven_high_fifth_impossible
#print axioms Actual196FiveFamilyFinalF.actual_ten_nine_three_special_fifths_impossible
#print axioms Actual196FiveFamilyFinalF.actual_one_zero_thirteen_seven_thirteen_impossible
