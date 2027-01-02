import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveSixNinthHistory
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
Projection of the unchanged full V8six history to its exact two SAME-Q
length-ten prefixes. No additional room, clock, return or carry premise.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveSixTenthPrefixes

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveSixNinthHistory

theorem supplied_fourteen_twelve_six_tenth_prefix
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveSixNinthHistory t L m J b j d e f g u v e6 e7 e8 e9) :
    FourteenTwelveSixNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    columnSum e9 J 7=17 ∧ (columnSum e9 J 9=2 ∨ columnSum e9 J 9=3) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,17,9,columnSum e9 J 9] := by
  have base := history.previous.1.1.1
  have earlier := base.2.1
  obtain ⟨_ee,_ff,_gg,_large,_jroom,_clock,_ggCanonical,_C,
    _wordSix,_cCases,_gPorts,_gWordSeven,_survivors,
    _cFour,_gOne,_qFive,_qLower,_qUpper,_vFive,prefixSeven,_qCases⟩ := base.2.2
  have terminal := earlier.previous.previous
  have low := terminal.previous.previous.previous.previous
  have rows := low.previous
  have wide : 25≤L := history.later_grammar.2.1
  have jWide : 22≤J := by
    have := rows.fourth.width_step
    omega
  let qq := columnSum e9 J
  let qa := columnSum e8 (L-2)
  have adQ : Admissible J qq := canonical_admissible _ _ _ rows.fourth.earlier
  have qFourteen : qq 6=14 := history.selection.1
  have aSeven : qa 8=7 := history.eighth.2.2.1
  have qNine : qq 8=9 := history.eighth.2.2.2.2.2.2
  obtain ⟨_el,_eh,_fl,_fh,_al,_ah,_ql,qHigh9,
    _vl,_ul,_uh,_gl,_gh⟩ := history.next_eighth
  have qReverse8 := (folded_carry_transition qq J 8
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-8=J-9 by omega,qNine,qHigh9] at qReverse8
  have qHigh8 : DecimalDigits.carry qq (J-8)=0 := by omega
  have qLow7 : DecimalDigits.carry qq 7=1 := by
    change (qq 6+DecimalDigits.carry qq 6)/10=1
    rw [qFourteen]
    have := carry_bounded qq J adQ.2.2.1 6 (by omega)
    omega
  have qLow8Formula : DecimalDigits.carry qq 8=(qq 7+1)/10 := by
    change (qq 7+DecimalDigits.carry qq 7)/10=(qq 7+1)/10
    rw [qLow7]
  have aGrow8 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 8 (by omega) (by omega)
  change qa 8=(qq 8+DecimalDigits.carry qq 8)%10+
    (qq 7+DecimalDigits.carry qq (J-8))%10 at aGrow8
  rw [aSeven,qNine,qHigh8] at aGrow8
  have qLow8Bit := carry_bounded qq J adQ.2.2.1 8 (by omega)
  have qLow8 : DecimalDigits.carry qq 8=1 := by
    have bit : DecimalDigits.carry qq 8=0 ∨ DecimalDigits.carry qq 8=1 := by
      omega
    rcases bit with zero | one
    · rw [zero] at aGrow8
      omega
    · exact one
  rw [qLow8] at aGrow8
  have qSevenBound := adQ.2.2.1 7 (by omega)
  have qSeventeen : qq 7=17 := by omega
  have qNinth : qq 9=2 ∨ qq 9=3 := by
    rcases history.ninth_cases with two | three
    · exact Or.inl two.2.2.2.2.1
    · exact Or.inr three.2.2.2.2.1
  change wordPrefix qq 7=[10,12,18,11,17,17,qq 6] at prefixSeven
  rw [qFourteen] at prefixSeven
  have extension : wordPrefix qq 10=wordPrefix qq 7++[qq 7,qq 8,qq 9] := by
    rfl
  refine ⟨history,qSeventeen,qNinth,?_⟩
  change wordPrefix qq 10=[10,12,18,11,17,17,14,17,9,qq 9]
  rw [extension,prefixSeven,qSeventeen,qNine] <;> rfl

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveSixTenthPrefixes.supplied_fourteen_twelve_six_tenth_prefix

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveSixTenthPrefixes
