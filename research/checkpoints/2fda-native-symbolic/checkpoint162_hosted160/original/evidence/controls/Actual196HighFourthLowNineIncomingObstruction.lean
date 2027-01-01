import P196.Actual196HighFourthLowerSixthNongrowingCut
import P196.Actual196HighFourthEighteenNongrowingCut
import P196.Actual196CommonLowNineAncestorObstruction

/-!
The SAME low-nine two-nongrowing incoming arm is impossible in the
retained H13, H17 and H18 histories. Each prior complete record and
its whole witness tuple is retained. The existing six-prefix conclusions
feed the exact actual [1,8,9,9,14,6] obstruction on the same earlier r.
The other nongrowing arm and every genuine growing alternative remain.
No scalar classification or inverse enumeration is added here.
-/
namespace Actual196HighFourthLowNineIncomingObstruction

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
open Actual196HighFourthEighteenSharp
open Actual196HighFourthEighteenNongrowingCut
open Actual196HighFourthLowerSixthNongrowingCut
open Actual196CommonLowNineAncestorObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def NoLowNineNongrowingIncoming (t L : Nat) (f : Nat → Nat) : Prop :=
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
    False

private theorem lower_restriction_excludes_low_nine
    (t L H : Nat) (f : Nat → Nat) (hL : 6≤L)
    (hcut : LowNineIncomingLowerSixthRestriction t L H f) :
    NoLowNineNongrowingIncoming t L f := by
  intro e r C D he hr hmapE hmapR hmodeE hmodeR hpe hpr hcases
  have h := hcut e r C D he hr hmapE hmapR hmodeE hmodeR hpe hpr hcases
  exact actual_one_eight_nine_nine_fourteen_six_impossible
    ((t-1)-1) L r hL hr h.2.1

private theorem eighteen_restriction_excludes_low_nine
    (t L : Nat) (f : Nat → Nat) (hL : 6≤L)
    (hcut : LowNineIncomingEighteenRestriction t L f) :
    NoLowNineNongrowingIncoming t L f := by
  intro e r C D he hr hmapE hmapR hmodeE hmodeR hpe hpr hcases
  have h := hcut e r C D he hr hmapE hmapR hmodeE hmodeR hpe hpr hcases
  exact actual_one_eight_nine_nine_fourteen_six_impossible
    ((t-1)-1) L r hL hr h.2.1

def SixteenTwelveLowerSixthNoLowNineAncestors
    (t L H : Nat) (d : Nat → Nat) : Prop :=
  SixteenTwelveLowerSixthNongrowingCutAncestors t L H d ∧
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
      LowNineIncomingLowerSixthRestriction (t-1-1-1-1-1) K H f) ∧
    ((H=13 ∨ H=17) → NoLowNineNongrowingIncoming (t-1-1-1-1-1) K f)

private theorem refine_sixteen_twelve_lower_sixth_no_low_nine
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveLowerSixthNongrowingCutAncestors t L H d) :
    SixteenTwelveLowerSixthNoLowNineAncestors t L H d := by
  have hcopy := old
  obtain ⟨previousLower,previousSelected,previousPorts,previousGrowing,previous,
    a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,htail,hf,hprevious,
    hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,hftail,hgenuine,hports,
    hselected,hcallback,hlower,hcut⟩ := hcopy
  refine ⟨old,previousLower,previousSelected,previousPorts,previousGrowing,previous,
    a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,htail,hf,hprevious,
    hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,hftail,hgenuine,hports,
    hselected,hcallback,hlower,hcut,?_⟩
  intro hH
  exact lower_restriction_excludes_low_nine
    (t-1-1-1-1-1) K H f hK6 (hcut hH)

def SixteenTwelveEighteenNoLowNineAncestors
    (t L H : Nat) (d : Nat → Nat) : Prop :=
  SixteenTwelveEighteenNongrowingCutAncestors t L H d ∧
  SixteenTwelveEighteenGuardedAncestors t L H d ∧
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
    (H=18 →
      (((columnSum f K 4=13 ∧ (columnSum f K 5=12 ∨ columnSum f K 5=17)) ∨
        (columnSum f K 4=18 ∧ (columnSum f K 5=2 ∨ columnSum f K 5=7))) ∧
       (∀ q J,
         Canonical (orbit 196 (t-1-1-1-1-1-1)) q J →
         nextWidth (columnSum q J) J=K →
         (∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i) →
         DecimalDigits.carry (columnSum q J) J=1 →
         5≤J ∧ J+1=K ∧ wordPrefix (columnSum q J) 4=[14,18,0,18] ∧
         DecimalDigits.carry (columnSum q J) 5=
           DecimalDigits.carry (columnSum q J) (J-4) ∧
         ((DecimalDigits.carry (columnSum q J) (J-4)=0 ∧
             columnSum q J 4=4 ∧ columnSum f K 4=13) ∨
          (DecimalDigits.carry (columnSum q J) (J-4)=1 ∧
             (columnSum q J 4=13 ∨ columnSum q J 4=18) ∧
             columnSum f K 4=columnSum q J 4))))) ∧
    (H=18 → LowNineIncomingEighteenRestriction (t-1-1-1-1-1) K f) ∧
    (H=18 → NoLowNineNongrowingIncoming (t-1-1-1-1-1) K f)

private theorem refine_sixteen_twelve_eighteen_no_low_nine
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveEighteenNongrowingCutAncestors t L H d) :
    SixteenTwelveEighteenNoLowNineAncestors t L H d := by
  have hcopy := old
  obtain ⟨previousGuard,previousPorts,previousGrowing,previous,a,b,c,e,K,f,
    ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,htail,hf,hprevious,
    hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,hftail,hgenuine,hports,
    hguard,hcut⟩ := hcopy
  refine ⟨old,previousGuard,previousPorts,previousGrowing,previous,a,b,c,e,K,f,
    ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,htail,hf,hprevious,
    hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,hftail,hgenuine,hports,
    hguard,hcut,?_⟩
  intro hH
  exact eighteen_restriction_excludes_low_nine
    (t-1-1-1-1-1) K f hK6 (hcut hH)

def HighFourthLowerSixthNoLowNineHistory
    (t L b p : Nat) (d : Nat → Nat) : Prop :=
  HighFourthLowerSixthNongrowingCutHistory t L b p d ∧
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
    SixteenTwelveLowerSixthNongrowingCutAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveLowerSixthNoLowNineAncestors ((t-1)-1) J (F+10) e

private theorem refine_high_fourth_lower_sixth_no_low_nine
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthLowerSixthNongrowingCutHistory t L b p d) :
    HighFourthLowerSixthNoLowNineHistory t L b p d := by
  have hcopy := old
  obtain ⟨previousLower,previousSelected,previousPorts,previousGrowing,previous,u,K,e,J,F,
    hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,hup,hep,hcases,
    hage0,hage1,hprevious,hpreviousTail,hgenuine,hports,hselected,hlower,hcut⟩ := hcopy
  have hnew := refine_sixteen_twelve_lower_sixth_no_low_nine
    ((t-1)-1) J (F+10) e hcut
  exact ⟨old,previousLower,previousSelected,previousPorts,previousGrowing,previous,u,K,e,J,F,
    hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,hup,hep,hcases,
    hage0,hage1,hprevious,hpreviousTail,hgenuine,hports,hselected,hlower,hcut,hnew⟩

def HighFourthEighteenNoLowNineHistory
    (t L b p : Nat) (d : Nat → Nat) : Prop :=
  HighFourthEighteenNongrowingCutHistory t L b p d ∧
  HighFourthEighteenGuardedHistory t L b p d ∧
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
    SixteenTwelveEighteenGuardedAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveEighteenNongrowingCutAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveEighteenNoLowNineAncestors ((t-1)-1) J (F+10) e

private theorem refine_high_fourth_eighteen_no_low_nine
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthEighteenNongrowingCutHistory t L b p d) :
    HighFourthEighteenNoLowNineHistory t L b p d := by
  have hcopy := old
  obtain ⟨previousGuard,previousPorts,previousGrowing,previous,u,K,e,J,F,
    hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,hup,hep,hcases,
    hage0,hage1,hprevious,hpreviousTail,hgenuine,hports,hguard,hcut⟩ := hcopy
  have hnew := refine_sixteen_twelve_eighteen_no_low_nine
    ((t-1)-1) J (F+10) e hcut
  exact ⟨old,previousGuard,previousPorts,previousGrowing,previous,u,K,e,J,F,
    hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,hup,hep,hcases,
    hage0,hage1,hprevious,hpreviousTail,hgenuine,hports,hguard,hcut,hnew⟩

def HighFourthNoLowNineHistory (t L b p : Nat) (d : Nat → Nat) : Prop :=
  HighFourthLowerSixthNoLowNineHistory t L b p d ∧
  HighFourthEighteenNoLowNineHistory t L b p d

theorem refine_high_fourth_no_low_nine
    (t L b p : Nat) (d : Nat → Nat)
    (oldLower : HighFourthLowerSixthNongrowingCutHistory t L b p d)
    (oldEighteen : HighFourthEighteenNongrowingCutHistory t L b p d) :
    HighFourthNoLowNineHistory t L b p d := by
  exact ⟨refine_high_fourth_lower_sixth_no_low_nine t L b p d oldLower,
    refine_high_fourth_eighteen_no_low_nine t L b p d oldEighteen⟩

theorem actual_fifteen_zero_seven_high_fourth_no_low_nine
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthNoLowNineHistory t L b p d := by
  have oldLower := actual_fifteen_zero_seven_high_fourth_lower_sixth_nongrowing_cut
    t L b p d hL hb hpbit hd hp
  have oldEighteen := actual_fifteen_zero_seven_high_fourth_eighteen_nongrowing_cut
    t L b p d hL hb hpbit hd hp
  exact refine_high_fourth_no_low_nine t L b p d oldLower oldEighteen

end Actual196HighFourthLowNineIncomingObstruction

#print axioms Actual196HighFourthLowNineIncomingObstruction.refine_high_fourth_no_low_nine
#print axioms Actual196HighFourthLowNineIncomingObstruction.actual_fifteen_zero_seven_high_fourth_no_low_nine
