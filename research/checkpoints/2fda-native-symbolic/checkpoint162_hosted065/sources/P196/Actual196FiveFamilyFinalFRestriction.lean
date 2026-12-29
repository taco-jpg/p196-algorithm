import P196.Actual196FiveFamilyFinalFObstruction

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


private theorem actual_two_one_six_sixteen_impossible
    (t L E : Nat) (d : Nat → Nat) (hL : 9 ≤ L)
    (hE : E = 6 ∨ E = 7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,1,6,16,E]) : False := by
  obtain ⟨e,K,he,hKL,_hw,hmap,ho,hno⟩ :=
    actual_nongrowing_five_relation t L 2 1 6 16 E d (by omega) hd hp (by
      intro q K ha hK hip
      have hip4 := first_four_of_five (nextColumns q K) 2 1 6 16 E hip
      exact short_forward_nongrowing 2 [1,6,16] (by decide) (by decide)
        (two_one_six_growing_impossible 16) q K ha
        (by change 4 ≤ K; omega) hip4)
  have hs := ng_two_one_six_sixteen E hE _ hno
  exact actual_one_zero_thirteen_seven_thirteen_impossible
    (t-1) K e (by omega) he hs

private theorem actual_four_two_thirteen_twelve_impossible
    (t L E : Nat) (d : Nat → Nat) (hL : 9 ≤ L)
    (hE : E = 14 ∨ E = 16)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [4,2,13,12,E]) : False := by
  have hdead : ∀ src, OverflowTail [2,13,12,E] src 13 1 1 → False := by
    intro src h
    obtain ⟨a,z,_s,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at hv
    omega
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_five_relation t L 4 2 13 12 E d (by omega) hd hp
      (fun q K ha hK hip =>
        short_forward_nongrowing 4 [2,13,12,E] (by decide) (by decide)
          hdead q K ha (by change 5 ≤ K; omega) hip)
  have hs := ng_four_two_thirteen_twelve E hE _ hno
  rcases hs with hs | hs
  · exact actual_two_one_six_sixteen_impossible
      (t-1) K 6 e (by omega) (Or.inl rfl) he hs
  · exact actual_two_one_six_sixteen_impossible
      (t-1) K 7 e (by omega) (Or.inr rfl) he hs

private theorem actual_eight_five_seven_six_impossible
    (t L E : Nat) (d : Nat → Nat) (hL : 9 ≤ L)
    (hE : E = 10 ∨ E = 9 ∨ E = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [8,5,7,6,E]) : False := by
  have hdead : ∀ src, OverflowTail [5,7,6,E] src 17 1 1 → False := by
    intro src h
    obtain ⟨a,z,_s,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at hv
    omega
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_five_relation t L 8 5 7 6 E d (by omega) hd hp
      (fun q K ha hK hip =>
        short_forward_nongrowing 8 [5,7,6,E] (by decide) (by decide)
          hdead q K ha (by change 5 ≤ K; omega) hip)
  have hs := ng_eight_five_seven_six E hE _ hno
  rcases hs with hs | hs
  · exact actual_four_two_thirteen_twelve_impossible
      (t-1) K 14 e (by omega) (Or.inl rfl) he hs
  · exact actual_four_two_thirteen_twelve_impossible
      (t-1) K 16 e (by omega) (Or.inr rfl) he hs

theorem actual_sixteen_ten_fourteen_thirteen_impossible
    (t L dBit : Nat) (d : Nat → Nat) (hL : 9 ≤ L) (hdBit : dBit < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [16,10,14,13,9*dBit]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_five_relation t L 16 10 14 13 (9*dBit) d (by omega) hd hp (by
      intro q K ha hK hip
      have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
      change nextColumns q K 0 = 16 at hhead
      exact Actual196FourteenSourceEighteenZeroReturn.forward_head_gt_ten_nongrowing
        q K ha (by omega))
  have hs := ng_sixteen_ten_fourteen_thirteen dBit hdBit _ hno
  rcases hs with hs | hs | hs
  · exact actual_eight_five_seven_six_impossible
      (t-1) K 10 e (by omega) (Or.inl rfl) he hs
  · exact actual_eight_five_seven_six_impossible
      (t-1) K 9 e (by omega) (Or.inr (Or.inl rfl)) he hs
  · exact actual_eight_five_seven_six_impossible
      (t-1) K 14 e (by omega) (Or.inr (Or.inr rfl)) he hs

theorem actual_final_f_bits_zero
    (t L c dBit : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hc : c < 2) (hdBit : dBit < 2) (hdc : dBit ≤ c)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [16,10,14,4+9*c,9*dBit]) :
    c = 0 ∧ dBit = 0 ∧ 9 ≤ L := by
  let q := columnSum d L
  have ha : Admissible L q := canonical_admissible _ _ _ hd
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  change q 1 = 10 at h1
  change q 2 = 14 at h2
  change q 3 = 4+9*c at h3
  change q 4 = 9*dBit at h4
  have hL9 : 9 ≤ L := by
    by_cases hlarge : 9 ≤ L
    · exact hlarge
    · exfalso
      have hcases : L = 6 ∨ L = 7 ∨ L = 8 := by omega
      rcases hcases with rfl | rfl | rfl
      · have hs := ha.2.2.2.1 1 (by decide)
        change q 1 = q 4 at hs
        omega
      · have hs := ha.2.2.2.1 2 (by decide)
        change q 2 = q 4 at hs
        omega
      · have hs := ha.2.2.2.1 3 (by decide)
        change q 3 = q 4 at hs
        omega
  have hc0 : c = 0 := by
    by_cases hc0 : c = 0
    · exact hc0
    · have hc1 : c = 1 := by omega
      have hp1 : wordPrefix (columnSum d L) 5 = [16,10,14,13,9*dBit] := by
        simpa only [hc1] using hp
      exact False.elim
        (actual_sixteen_ten_fourteen_thirteen_impossible t L dBit d hL9 hdBit hd hp1)
  exact ⟨hc0,by omega,hL9⟩

end Actual196FiveFamilyFinalF

#print axioms Actual196FiveFamilyFinalF.actual_sixteen_ten_fourteen_thirteen_impossible
#print axioms Actual196FiveFamilyFinalF.actual_final_f_bits_zero
