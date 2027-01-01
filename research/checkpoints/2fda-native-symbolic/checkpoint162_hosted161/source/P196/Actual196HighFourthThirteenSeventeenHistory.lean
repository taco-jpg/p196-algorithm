import P196.Actual196HighFourthThirteenSeventeenSharp

/-!
Attach the H=13/H=17 correlated result to the SAME complete selected-fifth
histories. Each new record retains the preceding record and its whole
witness tuple literally. Both nongrowing incoming alternatives and H=18
remain. No earlier GrowingLow or shifted FirstHitSegment is asserted.
-/
namespace Actual196HighFourthThirteenSeventeenHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FifteenZeroSevenHighFourthUpperFifthAncestry
open Actual196OneEightFourteenFourteenFifthBound
open Actual196HighFourthUpperFifthTailRestriction
open Actual196HighFourthUpperFifthGrowingTail
open Actual196FiveFourteenGrowingFifthPorts
open Actual196HighFourthUpperFifthGrowingFifthPorts
open Actual196HighFourthSelectedGenuineFifth
open Actual196HighFourthThirteenSeventeenSharp

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def SixteenTwelveLowerSixthAncestors
    (t L H : Nat) (d : Nat → Nat) : Prop :=
  SixteenTwelveSelectedFifthAncestors t L H d ∧
  SixteenTwelveHighSixthGrowingFifthPortAncestors t L H d ∧
  SixteenTwelveHighSixthGrowingTailAncestors t L H d ∧
  SixteenTwelveHighSixthActualAncestors t L H d ∧
  ∃ a b c e K f,
    SameNongrowingFourStep t L d a L [16,12,0,7] [8,6,0,3] ∧
    SameNongrowingFourStep (t-1) L a b L [8,6,0,3] [4,3,0,1] ∧
    SameNongrowingFourStep (t-1-1) L b c L [4,3,0,1] [2,1,10,0] ∧
    Canonical (orbit 196 (t-1-1-1-1)) e K ∧ 5≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum c L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 4=[11,9,0,0] ∧
    OverflowTail [1,10,0] (segment (columnSum e K) 1 3) 11 1 1 ∧
    SameNongrowingFourStep (t-1-1-1-1) K e f K [11,9,0,0] [5,14,9,9] ∧
    FiveFourteenIncomingHistory (t-1-1-1-1-1) K f ∧
    t-1<t ∧ t-1-1<t-1 ∧ t-1-1-1<t-1-1 ∧
    t-1-1-1-1<t-1-1-1 ∧ t-1-1-1-1-1<t-1-1-1-1 ∧
    7≤L ∧ 6≤K ∧ 13≤columnSum f K 4 ∧
    FiveFourteenUpperFifthTailIncomingHistory (t-1-1-1-1-1) K f ∧
    FiveFourteenGenuineGrowingTailHistory (t-1-1-1-1-1) K f ∧
    FiveFourteenGenuineGrowingFifthPortHistory (t-1-1-1-1-1) K f ∧
    (columnSum f K 4=13 ∨ columnSum f K 4=17 ∨ columnSum f K 4=18) ∧
    (∀ q J,
      Canonical (orbit 196 (t-1-1-1-1-1-1)) q J →
      nextWidth (columnSum q J) J=K →
      (∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i) →
      DecimalDigits.carry (columnSum q J) J=1 →
      5≤J ∧ J+1=K ∧ wordPrefix (columnSum q J) 4=[14,18,0,18] ∧
      DecimalDigits.carry (columnSum q J) 5=
        DecimalDigits.carry (columnSum q J) (J-4) ∧
      ((DecimalDigits.carry (columnSum q J) (J-4)=0 ∧
          (columnSum q J 4=4 ∨ columnSum q J 4=8) ∧
          columnSum f K 4=columnSum q J 4+9) ∨
       (DecimalDigits.carry (columnSum q J) (J-4)=1 ∧
          (columnSum q J 4=13 ∨ columnSum q J 4=17 ∨ columnSum q J 4=18) ∧
          columnSum f K 4=columnSum q J 4))) ∧
    ((H=13 ∨ H=17) →
      SelectedLowerSixthPairs H (columnSum f K 4) (columnSum f K 5) ∧
      (∀ q J,
        Canonical (orbit 196 (t-1-1-1-1-1-1)) q J →
        nextWidth (columnSum q J) J=K →
        (∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i) →
        DecimalDigits.carry (columnSum q J) J=1 →
        GenuineLowerSixthPorts H K J f q))

theorem refine_sixteen_twelve_lower_sixth
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveSelectedFifthAncestors t L H d) :
    SixteenTwelveLowerSixthAncestors t L H d := by
  have hcopy := old
  obtain ⟨previousPorts,previousGrowing,previous,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,
    hw,hmap,hgrow,hep,htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4,hL7,hK6,
    hfifth,hftail,hgenuine,hports,hselected,hcallback⟩ := hcopy
  have hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,H] := previous.2.2.1
  refine ⟨old,previousPorts,previousGrowing,previous,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,
    hw,hmap,hgrow,hep,htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4,hL7,hK6,
    hfifth,hftail,hgenuine,hports,hselected,hcallback,?_⟩
  intro hH
  have hsharp := same_chain_lower_sixth_pairs t L H K d a b c e f
    hL7 hH hp ha hb hc he hKL hmap hgrow hep hf
  refine ⟨hsharp,?_⟩
  intro q J hq hqw hqmap hqgrow
  exact same_actual_lower_sixth_growing (t-1-1-1-1-1) K J H f q
    hK6 hsharp hq hqw hqmap hqgrow hf.2.2.2.2.2.2.1

def HighFourthLowerSixthHistory
    (t L b p : Nat) (d : Nat → Nat) : Prop :=
  HighFourthSelectedFifthHistory t L b p d ∧
  HighFourthUpperFifthGrowingFifthPortHistory t L b p d ∧
  HighFourthUpperFifthGrowingTailHistory t L b p d ∧
  HighFourthUpperFifthTailHistory t L b p d ∧
  ∃ u K e J F,
    Canonical (orbit 196 (t-1)) u K ∧
    Canonical (orbit 196 ((t-1)-1)) e J ∧
    9≤L ∧ K=L ∧ J+1=K ∧ 8≤J ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum e J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum e J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧
    wordPrefix (columnSum u K) 6=[7,10,3,7,17,F] ∧
    wordPrefix (columnSum e J) 6=[16,12,0,7,9,F+10] ∧
    ((p=0 ∧ F=3) ∨ (p=1 ∧ b=0 ∧ F=7) ∨ (p=1 ∧ b=1 ∧ F=8)) ∧
    t-1<t ∧ (t-1)-1<t-1 ∧
    SixteenTwelveZeroSevenActualAncestors ((t-1)-1) J e ∧
    SixteenTwelveHighSixthActualAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveHighSixthGrowingTailAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveHighSixthGrowingFifthPortAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveSelectedFifthAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveLowerSixthAncestors ((t-1)-1) J (F+10) e

theorem refine_high_fourth_lower_sixth
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthSelectedFifthHistory t L b p d) :
    HighFourthLowerSixthHistory t L b p d := by
  have hcopy := old
  obtain ⟨previousPorts,previousGrowing,previous,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,
    huw,hew,hum,hem,hun,heg,hup,hep,hcases,hage0,hage1,hprevious,hpreviousTail,
    hgenuine,hports,hselected⟩ := hcopy
  have hnew := refine_sixteen_twelve_lower_sixth ((t-1)-1) J (F+10) e hselected
  exact ⟨old,previousPorts,previousGrowing,previous,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,
    huw,hew,hum,hem,hun,heg,hup,hep,hcases,hage0,hage1,hprevious,hpreviousTail,
    hgenuine,hports,hselected,hnew⟩

theorem actual_fifteen_zero_seven_high_fourth_lower_sixth
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthLowerSixthHistory t L b p d := by
  have old := actual_fifteen_zero_seven_high_fourth_selected_fifth
    t L b p d hL hb hpbit hd hp
  exact refine_high_fourth_lower_sixth t L b p d old

end Actual196HighFourthThirteenSeventeenHistory

#print axioms Actual196HighFourthThirteenSeventeenHistory.refine_sixteen_twelve_lower_sixth
#print axioms Actual196HighFourthThirteenSeventeenHistory.refine_high_fourth_lower_sixth
#print axioms Actual196HighFourthThirteenSeventeenHistory.actual_fifteen_zero_seven_high_fourth_lower_sixth
