import P196.Actual196AZeroTagTwoFirstReturnActual
import P196.Actual196AZeroTagZeroFirstReturn
import P196.Actual196AZeroTagZeroSecondReturnActual
import P196.Actual196AZeroTagZeroGapThreeExclusion

set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
  OverflowCarryNormalization NormalizationBridge CarryHistory
  SevenColumnProjection Direct196Overflow

namespace Actual196AZeroPositiveGapExclusion

/-- All three positive gaps use the same joined canonical witnesses.
The coefficients following the return are unrestricted in each imported
exclusion. The upper bound is supplied by the retained actual history. -/
theorem joined_tag_zero_positive_gap_impossible (t L m : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 0
      d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (ht : 10 ≤ t) (hm : 1 ≤ m) (hm3 : m ≤ 3)
    (hwide : 2*m+7 ≤ L)
    (hhead : columnSum d L 0 = 16)
    (hnines : ∀ i, 1 ≤ i → i < m+3 → columnSum d L i = 9)
    (hreturn : columnSum d L (m+3) = 16) : False := by
  have hmCases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hmCases with rfl | rfl | rfl
  · exact Actual196AZeroTagZeroFirstReturn.joined_tag_zero_no_first_gap
      t L d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined ht (by omega) hhead
      (fun i hi hi4 => hnines i hi (by omega))
      (by simpa only [Nat.reduceAdd] using hreturn)
  · exact Actual196AZeroTagZeroSecondReturnActual.joined_tag_zero_no_second_gap
      t L d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined ht (by omega) hhead
      (fun i hi hi4 => hnines i hi (by omega))
      (by simpa only [Nat.reduceAdd] using hreturn)
  · exact Actual196AZeroTagZeroGapThreeExclusion.joined_tag_zero_gap_three_impossible
      t L d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined ht (by omega) hhead
      (fun i hi hi5 => hnines i hi (by omega))
      (by simpa only [Nat.reduceAdd] using hreturn)

/-- A late canonical row of the actual 196 orbit cannot have a positive
nonfull A0 gap with the retained width bound. This statement does not
address the zero-gap or full-width cases. -/
theorem actual_A0_positive_gap_impossible (t L m : Nat) (d : Nat → Nat)
    (ht : 129 ≤ t) (hm : 1 ≤ m) (hwide : 2*m+9 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+5) = ZeroGapA.target m 0) :
    False := by
  obtain ⟨_e,_f,_g,h,_he,_hf,_hg,_hh,_hce,_hcf,_hcg,_hch,
    _hsource,_hrow,hh0,hrun,hreturn,_hse,_hsf,_hsg,_hsh,
    e1,e2,e3,e4,e5,e6,e7,e8,e9,hjoined,hm3⟩ :=
    Actual196AZeroTagTwoFirstReturnActual.actual_A0_tag_zero t L m d
      ht hm hwide hcan hp
  exact joined_tag_zero_positive_gap_impossible (t-4) (L-2) m
    h e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined (by omega) hm hm3
    (by omega) hh0
    (fun i hi him => (hrun i hi him).1) hreturn

end Actual196AZeroPositiveGapExclusion

#print axioms Actual196AZeroPositiveGapExclusion.joined_tag_zero_positive_gap_impossible
#print axioms Actual196AZeroPositiveGapExclusion.actual_A0_positive_gap_impossible
