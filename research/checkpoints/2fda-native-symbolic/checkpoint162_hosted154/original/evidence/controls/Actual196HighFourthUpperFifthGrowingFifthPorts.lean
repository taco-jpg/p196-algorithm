import P196.Actual196FiveFourteenGrowingFifthPorts
import P196.Actual196HighFourthUpperFifthGrowingTail

/-!
Append a matched fifth-port condition to the SAME existing tail witnesses.
The complete previous bodies, maps, widths, ages and nongrowing alternatives
are retained. This module composes exact existing actual histories.
-/
namespace Actual196HighFourthUpperFifthGrowingFifthPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FifteenZeroSevenHighFourthUpperFifthAncestry
open Actual196OneEightFourteenFourteenFifthBound
open Actual196HighFourthUpperFifthTailRestriction
open Actual196HighFourthUpperFifthGrowingTail
open Actual196FiveFourteenGrowingFifthPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FiveFourteenGenuineGrowingFifthPortHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  FiveFourteenGenuineGrowingTailHistory t L d ∧
  FiveFourteenUpperFifthTailIncomingHistory t L d ∧
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ 4≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    t-1<t ∧
    (DecimalDigits.carry (columnSum e K) K=1 ∨
     (DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      (wordPrefix (columnSum e K) 4=[2,17,4,4] ∨
       wordPrefix (columnSum e K) 4=[2,17,9,4] ∨
       wordPrefix (columnSum e K) 4=[2,17,9,9]) ∧
      ∃ r J,
        Canonical (orbit 196 ((t-1)-1)) r J ∧ J=K ∧
        nextWidth (columnSum r J) J=K ∧
        (∀ i, i<K → nextColumns (columnSum r J) J i=columnSum e K i) ∧
        DecimalDigits.carry (columnSum r J) J=0 ∧
        (wordPrefix (columnSum r J) 4=[1,8,9,9] ∨
         wordPrefix (columnSum r J) 4=[1,8,14,11] ∨
         wordPrefix (columnSum r J) 4=[1,8,14,14]) ∧
        (t-1)-1<t-1 ∧
        (wordPrefix (columnSum r J) 4=[1,8,9,9] ∨
         wordPrefix (columnSum r J) 4=[1,8,14,11]))) ∧
    (DecimalDigits.carry (columnSum e K) K=1 →
      5≤K ∧ K+1=L ∧ wordPrefix (columnSum e K) 4=[14,18,0,18]) ∧
    (DecimalDigits.carry (columnSum e K) K=1 →
      DecimalDigits.carry (columnSum e K) 5=
        DecimalDigits.carry (columnSum e K) (K-4) ∧
      ((DecimalDigits.carry (columnSum e K) (K-4)=0 ∧
         4≤columnSum e K 4 ∧ columnSum e K 4≤8 ∧
         columnSum d L 4=columnSum e K 4+9) ∨
       (DecimalDigits.carry (columnSum e K) (K-4)=1 ∧
         13≤columnSum e K 4 ∧ columnSum e K 4≤18 ∧
         columnSum d L 4=columnSum e K 4)) ∧
      (columnSum d L 4=18 →
        DecimalDigits.carry (columnSum e K) (K-4)=1))

theorem refine_five_fourteen_growing_fifth_ports
    (t L : Nat) (d : Nat → Nat)
    (old : FiveFourteenGenuineGrowingTailHistory t L d)
    (hL : 6≤L)
    (hp : wordPrefix (columnSum d L) 4=[5,14,9,9]) :
    FiveFourteenGenuineGrowingFifthPortHistory t L d := by
  have hB : 13≤columnSum d L 4 := old.1.2.1
  have hcopy := old
  obtain ⟨previous,e,K,he,hK,hw,hmap,hage,hmodes,hgrowing⟩ := hcopy
  refine ⟨old,previous,e,K,he,hK,hw,hmap,hage,hmodes,hgrowing,?_⟩
  intro hg
  have hnew := same_actual_five_fourteen_growing_fifth_ports
    t L K d e hL he hw hmap hg hp hB
  exact hnew.2.2.2

def SixteenTwelveHighSixthGrowingFifthPortAncestors
    (t L H : Nat) (d : Nat → Nat) : Prop :=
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
    FiveFourteenGenuineGrowingFifthPortHistory (t-1-1-1-1-1) K f

theorem refine_sixteen_twelve_high_sixth_growing_fifth_ports
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveHighSixthGrowingTailAncestors t L H d) :
    SixteenTwelveHighSixthGrowingFifthPortAncestors t L H d := by
  have hcopy := old
  obtain ⟨previous,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,
    htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,hftail,hgenuine⟩ := hcopy
  have hnew := refine_five_fourteen_growing_fifth_ports
    (t-1-1-1-1-1) K f hgenuine hK6 hf.2.2.2.2.2.2.1
  exact ⟨old,previous,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,
    htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,hftail,hgenuine,hnew⟩

def HighFourthUpperFifthGrowingFifthPortHistory
    (t L b p : Nat) (d : Nat → Nat) : Prop :=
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
    SixteenTwelveHighSixthGrowingFifthPortAncestors ((t-1)-1) J (F+10) e

theorem refine_high_fourth_upper_fifth_growing_fifth_ports
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthUpperFifthGrowingTailHistory t L b p d) :
    HighFourthUpperFifthGrowingFifthPortHistory t L b p d := by
  have hcopy := old
  obtain ⟨previous,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,
    hup,hep,hcases,hage0,hage1,hprevious,hpreviousTail,hgenuine⟩ := hcopy
  have hnew := refine_sixteen_twelve_high_sixth_growing_fifth_ports
    ((t-1)-1) J (F+10) e hgenuine
  exact ⟨old,previous,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,
    hup,hep,hcases,hage0,hage1,hprevious,hpreviousTail,hgenuine,hnew⟩

theorem actual_fifteen_zero_seven_high_fourth_growing_fifth_ports
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthUpperFifthGrowingFifthPortHistory t L b p d := by
  have old := actual_fifteen_zero_seven_high_fourth_growing_tail
    t L b p d hL hb hpbit hd hp
  exact refine_high_fourth_upper_fifth_growing_fifth_ports t L b p d old

end Actual196HighFourthUpperFifthGrowingFifthPorts

#print axioms Actual196HighFourthUpperFifthGrowingFifthPorts.refine_five_fourteen_growing_fifth_ports
#print axioms Actual196HighFourthUpperFifthGrowingFifthPorts.refine_sixteen_twelve_high_sixth_growing_fifth_ports
#print axioms Actual196HighFourthUpperFifthGrowingFifthPorts.refine_high_fourth_upper_fifth_growing_fifth_ports
#print axioms Actual196HighFourthUpperFifthGrowingFifthPorts.actual_fifteen_zero_seven_high_fourth_growing_fifth_ports
