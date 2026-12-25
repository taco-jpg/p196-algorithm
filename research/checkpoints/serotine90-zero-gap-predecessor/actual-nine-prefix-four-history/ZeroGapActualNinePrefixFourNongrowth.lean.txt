import P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion
import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure

/-!
An actual late196 source whose successor has the9,9,10,nines,4 entry must
take the nongrowth branch. The accepted prefix theorem is reused unchanged.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion
open P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- A SAME canonical196 source at time at least50 cannot grow into the
9,9,10,9...9,4 prefix when the four entry occurs at an index at least4.
The conclusion determines the actual terminal carry; no growth premise is added. -/
theorem actual196_nine_prefix_four_output_is_nongrowth
    (k : Nat) (hk : 50 ≤ k) (d p : Nat → Nat) (L j : Nat)
    (hcan : Canonical (orbit 196 k) d L)
    (hrep : ∀ i, i < L → columnSum d L i = p i)
    (hj0 : 4 ≤ j) (hj : j+1 < L)
    (h0 : nextColumns p L 0 = 9)
    (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 10)
    (hpre : ∀ i, 3 ≤ i → i < j → nextColumns p L i = 9)
    (hfour : nextColumns p L j = 4) : carry p L = 0 := by
  have ha : Admissible L p :=
    NormalizationBridge.admissible_congr L (columnSum d L) p
      (NormalizationBridge.canonical_admissible (orbit 196 k) d L hcan) hrep
  by_cases hzero : carry p L = 0
  · exact hzero
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0, hp1, hp2, _, _, _, _, hall, _, _⟩ :=
      growth_predecessor_nine_prefix_four_entry p L j ha hg
        (by omega) hj h0 h1 h2 hpre hfour
    have hs4 := hall 4 (by decide) (by omega)
    have hp3 : p 3 = 9 := hs4.1
    exact False.elim (actual196_after_fifty_not_eighteen_zero_nine_nine
      k hk d L hcan
      ((hrep 0 (by omega)).trans hp0)
      ((hrep 1 (by omega)).trans hp1)
      ((hrep 2 (by omega)).trans hp2)
      ((hrep 3 (by omega)).trans hp3))

#print axioms actual196_nine_prefix_four_output_is_nongrowth

end P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth
