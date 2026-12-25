import Lean
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne

/-!
SOURCE_ONLY_NATIVE_PENDING.
All four earlier widths and growth clocks remain arbitrary. The accepted
001 theorem covers the fixed8/7 tail. The new growing-pair and four-layer
physical obstructions cover the other central-one suffix choices.
All coefficient, clock and history hypotheses concern the SAME rows.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

open Lean Elab Term in
elab "accepted754% " n:ident : term => do
  let moduleName := `P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven
  Lean.Elab.Term.mkConst (Lean.mkPrivateNameCore moduleName (moduleName ++ n.getId))

private abbrev nongrowth_outer_info := accepted754% nongrowth_outer_info
private abbrev growing_interior_emission := accepted754% growing_interior_emission
private abbrev growing_two_four_seventeen_impossible :=
  accepted754% growing_two_four_seventeen_impossible
private abbrev nongrowth_outer_not_one := accepted754% nongrowth_outer_not_one

/-- The complete minimum-gap central-one nine branch has no four supplied
admissible predecessors. Both suffix alternatives retain their actual
shared-row correlations; all earlier clocks and widths are inferred. -/
theorem nine_branch_minimum_gap_central_one_has_no_four_predecessors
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
      (nextColumns p W (j+1) = 8 ∨ nextColumns p W (j+1) = 17) ∧
      (nextColumns p W (j+2) = 7 ∨ nextColumns p W (j+2) = 16) ∧
      nextColumns p W (j+3) = 5 ∧
      nextColumns p W (j+4) = 9 ∧
      nextColumns p W (j+5) = 13 ∧
      nextColumns p W (j+6) = 11) : False := by
  have hOther :
      (nextColumns p W (j+1) = 8 ∧ nextColumns p W (j+2) = 16) ∨
      (nextColumns p W (j+1) = 17 ∧
        (nextColumns p W (j+2) = 7 ∨ nextColumns p W (j+2) = 16)) := by
    rcases hTail.2.1 with hEight | hSeventeen
    · rcases hTail.2.2.1 with hSeven | hSixteen
      · exact False.elim
          (nine_branch_minimum_gap_eleven_has_no_four_predecessors
            q a b p Q A B W j hq ha hb hp hwQA hwAB hwBP hqa hab hbp
            hgeom hj hpNG hpNine hhead hNines
            ⟨hTail.1, hEight, hSeven, hTail.2.2.2⟩)
      · exact Or.inl ⟨hEight, hSixteen⟩
    · exact Or.inr ⟨hSeventeen, hTail.2.2.1⟩
  have hOtherTail :
      nextColumns p W j = 4 ∧
      ((nextColumns p W (j+1) = 8 ∧ nextColumns p W (j+2) = 16) ∨
        (nextColumns p W (j+1) = 17 ∧
          (nextColumns p W (j+2) = 7 ∨ nextColumns p W (j+2) = 16))) ∧
      nextColumns p W (j+3) = 5 ∧
      nextColumns p W (j+4) = 9 ∧
      nextColumns p W (j+5) = 13 ∧
      nextColumns p W (j+6) = 11 :=
    ⟨hTail.1, hOther, hTail.2.2.2⟩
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
        (growing_nine_entry_alternate_tail_central_one_impossible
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
  exact four_predecessor_other_central_one_impossible q a b p Q j
    hq ha hb hp hgeom hj hqClock haClock hbClock hpNG
    hqa hab hbp hpNine hhead hNines hOtherTail

#print axioms nine_branch_minimum_gap_central_one_has_no_four_predecessors

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne
