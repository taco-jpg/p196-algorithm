import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction
import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation

/-!
The actual 2777 entry supplies the inlet for the central-suffix obstruction.
All rows, widths, carry cuts and finite successor joins are the supplied ones.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation
open P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates
open P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem growth_two_nongrowth_minimum_gap_impossible
    (q r p : Nat → Nat) (L W V j : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ i, i < W → nextColumns q L i = r i)
    (hV : nextWidth r W = V)
    (hrp : ∀ i, i < V → nextColumns r W i = p i)
    (hrprofile : PrefixCarryProfile r W 2 7 7 7 0 0 0 0 0 0 0 0)
    (hpLow4 : carry p 4 = 1) (hpHigh4 : carry p (V-4) = 0)
    (hj : 5 ≤ j) (hwidth : W = 2*j+14)
    (hnine : ∀ i, 4 ≤ i → i < j → nextColumns p V i = 9)
    (hfour : nextColumns p V j = 4)
    (h1 : nextColumns p V (j+1) = 8 ∨ nextColumns p V (j+1) = 17)
    (h2 : nextColumns p V (j+2) = 7 ∨ nextColumns p V (j+2) = 16)
    (h3 : nextColumns p V (j+3) = 5)
    (h4 : nextColumns p V (j+4) = 9)
    (h5 : nextColumns p V (j+5) = 13)
    (h6 : nextColumns p V (j+6) = 2 ∨ nextColumns p V (j+6) = 11) : False := by
  have hWeq : W = L+1 := by
    simpa [nextWidth, hqG] using hW.symm
  have hL5 : 5 ≤ L := by
    clear hq hr hp hqG hrNG hpNG hW hqr hV hrp
      hrprofile hpLow4 hpHigh4 hnine hfour h1 h2 h3 h4 h5 h6
    omega
  have hout : nextColumns p V 4 = 9 :=
    hnine 4 (Nat.le_refl _) (Nat.lt_of_lt_of_le (by decide : 4 < 5) hj)
  obtain ⟨_, hq4, _, _, _, hqLow5, _, _, hqHigh5,
      hrLow5, hrHigh5, hpLow5, hpHigh5⟩ :=
    growth_two_nongrowth_nine_fifth_entry q r p L W V
      hq hr hp hL5 hqG hrNG hpNG hW hqr hV hrp
      hrprofile hpLow4 hpHigh4 hout
  have hstate :
      actualState q r p L W V 5 = (⟨9,1,0,0,1,1,0⟩ : StripState) := by
    change (⟨q 4, carry q 5, carry q (L-5),
      carry r 5, carry r (W-5), carry p 5, carry p (V-5)⟩ : StripState) =
      (⟨9,1,0,0,1,1,0⟩ : StripState)
    rw [hq4, hqLow5, hqHigh5, hrLow5, hrHigh5, hpLow5, hpHigh5]
  have hstart : actualState q r p L W V 5 ∈ stripStates := by
    rw [hstate]
    decide
  have hnine5 : ∀ i, 5 ≤ i → i < j → nextColumns p V i = 9 := by
    intro i hi hij
    exact hnine i (Nat.le_trans (by decide : 4 ≤ 5) hi) hij
  exact physical_nine_prefix_central_suffix_impossible
    q r p L W V hq hr hp hqG hrNG hpNG hW hqr hV hrp
    5 j (by decide) hj hwidth hstart hnine5 hfour h1 h2 h3 h4 h5 h6

#print axioms growth_two_nongrowth_minimum_gap_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion
