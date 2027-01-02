import P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneHistory
import P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeTenExclusion
import P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeSixthRestriction

/-! SOURCE_ONLY_UNCOMPILED. The SAME actual upstream and supplied outgoing
return with fifth three force sixth one and seventh zero. -/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeForcedOneHistory

open DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeTenExclusion
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeSixthRestriction

set_option autoImplicit false
set_option Elab.async false

theorem supplied_zero_seventeen_three_forced_one_history
    (b s r W L : Nat) (Q B : Nat → Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17)
    (three : ActualColumns r 4=3) :
    ((FreshFourteenSmallFourthPortsData b s r W ∧
      6≤ActualWidth b ∧
      carry (ActualColumns (b+1)) (ActualWidth s-4)=1 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-4)=1 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-4)=1 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-4)=0 ∧
      ActualColumns (b+1) 4=9 ∧
      ActualColumns s 4=9 ∧
      (ActualColumns b 4=9 ∨ ActualColumns b 4=18) ∧
      (ActualColumns b 4=9 →
        carry (ActualColumns b) (ActualWidth b-4)=0 ∧
        carry (ActualColumns b) (ActualWidth b-5)=0) ∧
      (ActualColumns b 4=18 →
        carry (ActualColumns b) (ActualWidth b-4)=1) ∧
      (wordPrefix (ActualColumns b) 5=[14,3,11,0,9] ∨
        wordPrefix (ActualColumns b) 5=[14,3,11,0,18]) ∧
      ActualColumns (s+1) 4≤15 ∧
      ActualColumns (s+2) 4≤11 ∧
      ActualColumns (s+3) 4≤4 ∧
      ActualColumns r 4≤9) ∧
    (ActualColumns s 4=9 ∧ ActualColumns (s+1) 4=15 ∧
      ActualColumns (s+2) 4=10 ∧ ActualColumns (s+3) 4=1 ∧
      carry (ActualColumns s) (ActualWidth s-4)=1 ∧
      carry (ActualColumns s) (ActualWidth s-5)=1 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-5)=0 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-5)=0 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-5)=1 ∧
      ActualColumns s 5=11 ∧ ActualColumns (s+1) 5=1 ∧
      ActualColumns (s+2) 5=4 ∧ ActualColumns (s+3) 5=10 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-6)=1 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-6)=1 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-6)=1 ∧
      ActualColumns (s+1) 6=9 ∧ ActualColumns (s+2) 6=9 ∧
      ActualColumns (s+3) 6=9 ∧ ActualColumns r 6=0)) ∧
    (((ActualColumns r) 5=1 ∨ (ActualColumns r) 5=10) ∧
      (ActualColumns (r+1)) 4=11 ∧ (ActualColumns (r+2)) 4=2 ∧ Q 3=13 ∧ Q 4=5 ∧ B 4=9 ∧
      carry (ActualColumns (r+1)) (W-5)=0 ∧ carry (ActualColumns (r+2)) (W-5)=0 ∧
      (ActualColumns (r+1)) 5=4 ∧ (ActualColumns (r+2)) 5=9 ∧ Q 5=18 ∧ B 5=14 ∧
      carry (ActualColumns (r+1)) (W-6)=0 ∧ carry (ActualColumns (r+2)) (W-6)=0 ∧ carry Q (W-5)=1) ∧
    ActualColumns r 5=1 ∧ ActualColumns r 6=0 := by
  obtain ⟨_atTen,_sourceHigh,_sourceLowFour,_middleFourth,
    _middleLowFour,_middleHigh,_currentFourth,_vThird,_terminalThird,
    zeroPorts,_one,_two,_three,_four⟩ := ports.2 (by omega)
  obtain ⟨_uThird,_vThirdZero,_xThird,_xHigh,_yThird,_yHigh,
    nine,_rFourth⟩ := zeroPorts zero
  have outgoing := supplied_source_nine_seventeen_three_sixth
    (ActualWidth r) W L
    (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B
    rows event nine seventeen three
  have one : ActualColumns r 5=1 := by
    rcases outgoing.1 with one | ten
    · exact one
    · exact False.elim (supplied_zero_seventeen_three_ten_impossible
        b s r W ports zero seventeen three ten)
  have upstream := supplied_zero_seventeen_three_one_seventh
    b s r W ports zero seventeen three one
  have seventh : ActualColumns r 6=0 := by
    obtain ⟨_uFour,_vFour,_xFour,_yFour,_uHigh4,_uHigh5,_vHigh5,_xHigh5,_yHigh5,
      _uFive,_vFive,_xFive,_yFive,_vHigh6,_xHigh6,_yHigh6,
      _vSix,_xSix,_ySix,sourceSix⟩ := upstream.2
    exact sourceSix
  exact ⟨upstream,outgoing,one,seventh⟩

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeForcedOneHistory.supplied_zero_seventeen_three_forced_one_history

end P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeForcedOneHistory
