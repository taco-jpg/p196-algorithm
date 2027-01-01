import P196.Actual196HighFourthThirteenSeventeenHistory
import P196.Actual196HighFourthEighteenNongrowingCut

/-!
The H=13/H=17 low-nine two-nongrowing incoming arm forces f4=18,
with f5=6 or f5=7 respectively. The SAME earlier rows are retained
as [2,17,9,9,8,13] and [1,8,9,9,14,6].
The head-one actual sixth bound and the two-map transport are reused
from the H18 nongrowing source with explicit credit; only the selected
H13/H17 tail implication is new. Both whole old records, the other
nongrowing arm, genuine growing mode and H=18 remain.
-/
namespace Actual196HighFourthLowerSixthNongrowingCut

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
open Actual196HighFourthThirteenSeventeenHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem low_nine_two_maps_lower_sixth
    (H C D E F R S A B : Nat)
    (hcases : (C=4 ∧ D=4) ∨ (C=9 ∧ D=4) ∨ (C=9 ∧ D=9))
    (h0 : NoOverflow [5,14,9,9,A,B] [2,17,C,D,E,F] 0 0)
    (h1 : NoOverflow [2,17,C,D,E,F] [1,8,9,9,R,S] 0 0)
    (hsharp : SelectedLowerSixthPairs H A B) :
    13≤R ∧ R≤14 ∧
    (R≤S+8 → C=9 ∧ D=9 ∧ E=8 ∧ F=13 ∧ R=14 ∧ S=6 ∧ A=18 ∧
      ((H=13 ∧ B=6) ∨ (H=17 ∧ B=7))) := by
  obtain ⟨z,hz,he,tail1⟩ :=
    (selectedFifthTailPrior% nongrowing_drop_four)
      2 17 C D 1 8 9 9 [E,F] [R,S] h1
  change D=9+SevenColumn.lowDigit 9 z at he
  simp only [SevenColumn.lowDigit] at he
  have hD9 : D=9 := by rcases hcases with h | h | h <;> omega
  have hC9 : C=9 := by rcases hcases with h | h | h <;> omega
  have hz1 : z=1 := by omega
  change NoOverflow [E,F] [R,S] 0 z at tail1
  rw [hz1] at tail1
  rw [hC9,hD9] at h0
  obtain ⟨w,hw,he0,tail0⟩ :=
    (selectedFifthTailPrior% nongrowing_drop_four)
      5 14 9 9 2 17 9 9 [A,B] [E,F] h0
  change 9=0+SevenColumn.lowDigit 9 w at he0
  simp only [SevenColumn.lowDigit,Nat.zero_add] at he0
  have hw0 : w=0 := by omega
  change NoOverflow [A,B] [E,F] 1 w at tail0
  rw [hw0] at tail0
  obtain ⟨p,n,hE,hF,hp,hn,hyE,heE,hyF,heF⟩ :=
    (selectedFifthTailPrior% nongrowing_two_cells) A B E F 1 0 tail0
  obtain ⟨u,v,hR,hS,hu,hv,hyR,heR,hyS,heS⟩ :=
    (selectedFifthTailPrior% nongrowing_two_cells) E F R S 0 1 tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at
    hyE heE hyF heF hyR heR hyS heS
  unfold SelectedLowerSixthPairs at hsharp
  have hbounds : 13≤R ∧ R≤14 := by
    constructor <;>
      (rcases hsharp with ⟨rfl,hpairs⟩ | ⟨rfl,hpairs⟩ <;>
       rcases hpairs with ⟨rfl,_hB⟩ | ⟨rfl,_hB⟩ | ⟨rfl,_hB⟩ <;> omega)
  refine ⟨hbounds.1,hbounds.2,?_⟩
  intro hbound
  refine ⟨hC9,hD9,?_⟩
  rcases hsharp with ⟨rfl,hpairs⟩ | ⟨rfl,hpairs⟩ <;>
    rcases hpairs with ⟨rfl,hB⟩ | ⟨rfl,hB⟩ | ⟨rfl,hB⟩
  all_goals exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem same_actual_low_nine_two_maps_lower_sixth
    (t L H C D : Nat) (f e r : Nat → Nat)
    (hL : 6≤L)
    (he : Canonical (orbit 196 (t-1)) e L)
    (hr : Canonical (orbit 196 ((t-1)-1)) r L)
    (hmapE : ∀ i, i<L → nextColumns (columnSum e L) L i=columnSum f L i)
    (hmapR : ∀ i, i<L → nextColumns (columnSum r L) L i=columnSum e L i)
    (hmodeE : DecimalDigits.carry (columnSum e L) L=0)
    (hmodeR : DecimalDigits.carry (columnSum r L) L=0)
    (hpf : wordPrefix (columnSum f L) 4=[5,14,9,9])
    (hpe : wordPrefix (columnSum e L) 4=[2,17,C,D])
    (hpr : wordPrefix (columnSum r L) 4=[1,8,9,9])
    (hcases : (C=4 ∧ D=4) ∨ (C=9 ∧ D=4) ∨ (C=9 ∧ D=9))
    (hsharp : SelectedLowerSixthPairs H (columnSum f L 4) (columnSum f L 5)) :
    wordPrefix (columnSum e L) 6=[2,17,9,9,8,13] ∧
    wordPrefix (columnSum r L) 6=[1,8,9,9,14,6] ∧
    columnSum f L 4=18 ∧
    ((H=13 ∧ columnSum f L 5=6) ∨ (H=17 ∧ columnSum f L 5=7)) := by
  have hpf6 := (selectedFifthTailPrior% prefix_six_of_four) (columnSum f L) 5 14 9 9 hpf
  have hpe6 := (selectedFifthTailPrior% prefix_six_of_four) (columnSum e L) 2 17 C D hpe
  have hpr6 := (selectedFifthTailPrior% prefix_six_of_four) (columnSum r L) 1 8 9 9 hpr
  have hae := canonical_admissible _ _ _ he
  have har := canonical_admissible _ _ _ hr
  have hie := ((upperThirdPrior% image_six)
    (columnSum e L) L L f hL hmapE).trans hpf6
  have hir := ((upperThirdPrior% image_six)
    (columnSum r L) L L e hL hmapR).trans hpe6
  have hnoe := nongrowing_prefix (columnSum e L) L 6 _ hae hL hmodeE hie
  have hnor := nongrowing_prefix (columnSum r L) L 6 _ har hL hmodeR hir
  rw [hpe6] at hnoe
  rw [hpr6] at hnor
  have hjoint := low_nine_two_maps_lower_sixth H C D
    (columnSum e L 4) (columnSum e L 5)
    (columnSum r L 4) (columnSum r L 5)
    (columnSum f L 4) (columnSum f L 5) hcases hnoe hnor hsharp
  have hbound := Actual196HighFourthEighteenNongrowingCut.actual_one_eight_nine_nine_sixth_bound ((t-1)-1) L
    (columnSum r L 4) (columnSum r L 5) r hL hjoint.1 (by omega) hr hpr6
  obtain ⟨hC,hD,hE,hF,hR,hS,hA,hB⟩ := hjoint.2.2 hbound
  rw [hC,hD,hE,hF] at hpe6
  rw [hR,hS] at hpr6
  exact ⟨hpe6,hpr6,hA,hB⟩

def LowNineIncomingLowerSixthRestriction (t L H : Nat) (f : Nat → Nat) : Prop :=
  ∀ e r C D,
    Canonical (orbit 196 (t-1)) e L →
    Canonical (orbit 196 ((t-1)-1)) r L →
    (∀ i, i<L → nextColumns (columnSum e L) L i=columnSum f L i) →
    (∀ i, i<L → nextColumns (columnSum r L) L i=columnSum e L i) →
    DecimalDigits.carry (columnSum e L) L=0 →
    DecimalDigits.carry (columnSum r L) L=0 →
    wordPrefix (columnSum e L) 4=[2,17,C,D] →
    wordPrefix (columnSum r L) 4=[1,8,9,9] →
    ((C=4 ∧ D=4) ∨ (C=9 ∧ D=4) ∨ (C=9 ∧ D=9)) →
    wordPrefix (columnSum e L) 6=[2,17,9,9,8,13] ∧
    wordPrefix (columnSum r L) 6=[1,8,9,9,14,6] ∧
    columnSum f L 4=18 ∧
    ((H=13 ∧ columnSum f L 5=6) ∨ (H=17 ∧ columnSum f L 5=7))

def SixteenTwelveLowerSixthNongrowingCutAncestors
    (t L H : Nat) (d : Nat → Nat) : Prop :=
  SixteenTwelveLowerSixthAncestors t L H d ∧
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
        GenuineLowerSixthPorts H K J f q)) ∧
    ((H=13 ∨ H=17) →
      LowNineIncomingLowerSixthRestriction (t-1-1-1-1-1) K H f)

theorem refine_sixteen_twelve_lower_sixth_nongrowing_cut
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveLowerSixthAncestors t L H d) :
    SixteenTwelveLowerSixthNongrowingCutAncestors t L H d := by
  have hcopy := old
  obtain ⟨previousSelected,previousPorts,previousGrowing,previous,a,b,c,e,K,f,
    ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,htail,hf,hprevious,
    hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,hftail,hgenuine,hports,
    hselected,hcallback,hlower⟩ := hcopy
  refine ⟨old,previousSelected,previousPorts,previousGrowing,previous,a,b,c,e,K,f,
    ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,htail,hf,hprevious,
    hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,hftail,hgenuine,hports,
    hselected,hcallback,hlower,?_⟩
  intro hH q r C D hq hr hmapQ hmapR hmodeQ hmodeR hpQ hpR hcases
  exact same_actual_low_nine_two_maps_lower_sixth (t-1-1-1-1-1) K H C D f q r
    hK6 hq hr hmapQ hmapR hmodeQ hmodeR hf.2.2.2.2.2.2.1
    hpQ hpR hcases (hlower hH).1

def HighFourthLowerSixthNongrowingCutHistory
    (t L b p : Nat) (d : Nat → Nat) : Prop :=
  HighFourthLowerSixthHistory t L b p d ∧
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
    SixteenTwelveLowerSixthAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveLowerSixthNongrowingCutAncestors ((t-1)-1) J (F+10) e

theorem refine_high_fourth_lower_sixth_nongrowing_cut
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthLowerSixthHistory t L b p d) :
    HighFourthLowerSixthNongrowingCutHistory t L b p d := by
  have hcopy := old
  obtain ⟨previousSelected,previousPorts,previousGrowing,previous,u,K,e,J,F,
    hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,hup,hep,hcases,
    hage0,hage1,hprevious,hpreviousTail,hgenuine,hports,hselected,hlower⟩ := hcopy
  have hnew := refine_sixteen_twelve_lower_sixth_nongrowing_cut
    ((t-1)-1) J (F+10) e hlower
  exact ⟨old,previousSelected,previousPorts,previousGrowing,previous,u,K,e,J,F,
    hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,hup,hep,hcases,
    hage0,hage1,hprevious,hpreviousTail,hgenuine,hports,hselected,hlower,hnew⟩

theorem actual_fifteen_zero_seven_high_fourth_lower_sixth_nongrowing_cut
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthLowerSixthNongrowingCutHistory t L b p d := by
  have old := actual_fifteen_zero_seven_high_fourth_lower_sixth
    t L b p d hL hb hpbit hd hp
  exact refine_high_fourth_lower_sixth_nongrowing_cut t L b p d old

end Actual196HighFourthLowerSixthNongrowingCut

#print axioms Actual196HighFourthLowerSixthNongrowingCut.same_actual_low_nine_two_maps_lower_sixth
#print axioms Actual196HighFourthLowerSixthNongrowingCut.refine_sixteen_twelve_lower_sixth_nongrowing_cut
#print axioms Actual196HighFourthLowerSixthNongrowingCut.refine_high_fourth_lower_sixth_nongrowing_cut
#print axioms Actual196HighFourthLowerSixthNongrowingCut.actual_fifteen_zero_seven_high_fourth_lower_sixth_nongrowing_cut
