import Lean
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero

/-!
SOURCE_ONLY_NATIVE_PENDING.
All four earlier widths and growth clocks remain arbitrary. The new
central-zero growing-pair and four-layer physical obstructions exclude
the 8/7, 8/16 and 17/7 suffix choices. The 17/16 choice is outside this theorem.
All coefficient, clock and history hypotheses concern the SAME rows.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

/-- Ordinary aliases to the public helper interface exported by
ZeroGapNineFifteenUniformAncestryCentralOne. -/
private abbrev nongrowth_outer_info :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.nongrowth_outer_info
private abbrev growing_interior_emission :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.growing_interior_emission
private abbrev growing_two_four_seventeen_impossible :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.growing_two_four_seventeen_impossible
private abbrev nongrowth_outer_not_one :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.nongrowth_outer_not_one

/-- The three specified central-zero minimum-gap suffix choices have no four
supplied admissible predecessors. All earlier clocks and widths are inferred
from the SAME rows and complete finite joins. -/
theorem nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_has_no_four_predecessors
    (q a b p : Nat → Nat) (Q A B W j : Nat)
    (hq : Admissible Q q) (ha : Admissible A a)
    (hb : Admissible B b) (hp : Admissible W p)
    (hwQA : nextWidth q Q = A)
    (hwAB : nextWidth a A = B)
    (hwBP : nextWidth b B = W)
    (hqa : ∀ i, i < A → nextColumns q Q i = a i)
    (hab : ∀ i, i < B → nextColumns a A i = b i)
    (hbp : ∀ i, i < W → nextColumns b B i = p i)
    (hgeom : W = 2*j+14) (hj : 14 ≤ j)
    (hpNG : carry p W = 0) (hpNine : p 1 = 9)
    (hhead : nextColumns p W 0 = 9 ∧
      nextColumns p W 1 = 9 ∧ nextColumns p W 2 = 10)
    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)
    (hTail : nextColumns p W j = 4 ∧
      ((nextColumns p W (j+1) = 8 ∧
        (nextColumns p W (j+2) = 7 ∨
         nextColumns p W (j+2) = 16)) ∨
       (nextColumns p W (j+1) = 17 ∧
        nextColumns p W (j+2) = 7)) ∧
      nextColumns p W (j+3) = 5 ∧
      nextColumns p W (j+4) = 9 ∧
      nextColumns p W (j+5) = 13 ∧
      nextColumns p W (j+6) = 2) : False := by
  have hB4 : 4 ≤ B := by
    have hw := hwBP
    unfold nextWidth at hw
    split at hw <;> omega
  have hbClock : carry b B = 0 := by
    by_cases hzero : carry b B = 0
    · exact hzero
    · have hbit := carry_bounded b B hb.2.2.1 B (Nat.le_refl B)
      have hbG : carry b B = 1 := by omega
      exact False.elim
        (growing_nine_entry_other_tail_central_zero_impossible
          b p B W j hb hp hj hbG hpNG hwBP hbp hgeom hpNine
          hhead hNines hTail)
  have h3 : nextColumns p W 3 = 9 := hNines 3 (by decide) (by omega)
  obtain ⟨_, _, hsupport⟩ :=
    nine_nine_ten_nine_two_predecessor_structure b p B W
      hb hB4 hwBP hbp hpNG hhead.1 hhead.2.1 hhead.2.2 h3
  have hB : B = W := by
    simpa only [nextWidth, hbClock, if_true] using hwBP
  subst hB
  have hbHead : b 0 = 2 ∧ b 1 = 4 ∧ b 2 = 17 := by
    rcases hsupport with ⟨_, _, hcases⟩ | ⟨hcG, _⟩
    · rcases hcases with ⟨_, _, hlast⟩ | ⟨hpFourteen, _⟩
      · rcases hlast with ⟨_, hprofile⟩ | ⟨_, hprofile⟩
        · exact ⟨hprofile.1, hprofile.2.1, hprofile.2.2.1⟩
        · exact ⟨hprofile.1, hprofile.2.1, hprofile.2.2.1⟩
      · omega
    · omega
  have hA3 : 3 ≤ A := by
    have hw := hwAB
    unfold nextWidth at hw
    split at hw <;> omega
  have haClock : carry a A = 0 := by
    by_cases hzero : carry a A = 0
    · exact hzero
    · have hbit := carry_bounded a A ha.2.2.1 A (Nat.le_refl A)
      have haG : carry a A = 1 := by omega
      exact False.elim (growing_two_four_seventeen_impossible a A ha hA3 haG
        ((hab 0 (by omega)).trans hbHead.1)
        ((hab 1 (by omega)).trans hbHead.2.1)
        ((hab 2 (by omega)).trans hbHead.2.2))
  have hA : A = B := by
    simpa only [nextWidth, haClock, if_true] using hwAB
  subst hA
  have ha0 : a 0 = 1 := by
    obtain ⟨hx, hlB, hhB, hl, hh, he⟩ := nongrowth_outer_info a A ha haClock
    have hout : nextColumns a A 0 = 2 := (hab 0 (by omega)).trans hbHead.1
    omega
  have hqClock : carry q Q = 1 := by
    have hbit := carry_bounded q Q hq.2.2.1 Q (Nat.le_refl Q)
    by_cases hzero : carry q Q = 0
    · exact False.elim (nongrowth_outer_not_one q Q hq hzero
        ((hqa 0 (by omega)).trans ha0))
    · omega
  have hQW : A = Q+1 := by
    simpa only [nextWidth, hqClock, Nat.one_ne_zero, if_false] using hwQA.symm
  subst hQW
  exact four_predecessor_central_zero_other_than_seventeen_sixteen_impossible q a b p Q j
    hq ha hb hp hgeom hj hqClock haClock hbClock hpNG
    hqa hab hbp hpNine hhead hNines hTail

#print axioms nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_has_no_four_predecessors

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero
