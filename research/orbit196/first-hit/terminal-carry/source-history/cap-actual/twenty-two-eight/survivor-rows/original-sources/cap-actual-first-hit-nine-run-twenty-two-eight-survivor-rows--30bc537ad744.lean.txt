import Lean
import P196.CapActualFirstHitNineRunTwentyTwoEightTwelveExclusion

/-!
The same original selected k22/E22eight history has three remaining exact
row23 alternatives. The E23nine/F23nine alternative is excluded by the
unchanged incoming growing lower bound I24>=8 and the same I/H/G maps.
The full prior history and selected witness remain; E23one/nine/ten survive.
The earlier switch and lower-bound proofs are reused without new credit.
Uncompiled Lean source; source/API review and original native gates remain.
-/
namespace CapActualFirstHitNineRunTwentyTwoEightSurvivorRows
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneGrowingHighReturnOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
open CapActualFirstHitFirstFamilyZeroSixthLink
open CapActualFirstHitNineRunLengthBound CapActualFirstHitNineRunWidthBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Actual196C2BOneJZeroPositiveBoundaryCoupling Actual196C2BOneSameCOriginalSuccessor
open CapActualFirstHitNineRunTopExitObstruction

open CapActualFirstHitNineRunFortyExitObstruction

open CapActualFirstHitNineRunThirtyEightExitObstruction

open CapActualFirstHitNineRunThirtyFourExitObstruction

open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open CapActualFirstHitNineRunTwentyFourContactObstruction


open CapActualFirstHitNineRunTwentyFourExitObstruction
open Actual196OneGrowthFirstHitPreimage

open CapActualFirstHitNineRunTwentyTwoContactMode

open CapActualFirstHitNineRunTwentyTwoContactObstruction


open CapActualFirstHitNineRunTwentyTwoG12Exclusion

open CapActualFirstHitNineRunTwentyTwoEightContactRestriction
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenEThreeSevenCoupling

open CapActualFirstHitNineRunTwentyTwoEightNextRestriction

open CapActualFirstHitNineRunTwentyTwoEightFourteenExclusion

open CapActualFirstHitNineRunTwentyTwoEightWeightPruning

open CapActualFirstHitNineRunTwentyTwoEightZeroExclusion

open CapActualFirstHitNineRunTwentyTwoEightThreeExclusion
open CapActualOriginalSeventeenNineNonhighBufferObstruction

open CapActualFirstHitNineRunTwentyTwoEightTwelveExclusion

private theorem thirteen_surviving_rows
    (h g f e a b c d : Nat)
    (ha : a<2) (hb : b<2) (hc : c<2) (hd : d<2)
    (rf : SevenColumn.carry f d=1)
    (ih : h=SevenColumn.lowDigit 13 1+SevenColumn.lowDigit 13 a)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g c)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f d)
    (hweight : digitWeight e≤3 ∨ 8≤digitWeight e)
    (hn2 : digitWeight e≠2) (hn8 : digitWeight e≠8)
    (hn0 : e≠0) (hn3 : e≠3) (hn12 : e≠12) :
    (e=1 ∧ h=7 ∧ g=14 ∧ f=10 ∧ a=0 ∧ b=0 ∧ c=1 ∧ d=1) ∨
    (e=9 ∧ h=7 ∧ g=14 ∧ f=9 ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=1) ∨
    (e=9 ∧ h=8 ∧ g=16 ∧ f=14 ∧ a=1 ∧ b=0 ∧ c=1 ∧ d=1) ∨
    (e=10 ∧ h=8 ∧ g=17 ∧ f=15 ∧ a=1 ∧ b=1 ∧ c=0 ∧ d=0) := by
  have ha' : a=0 ∨ a=1 := by omega
  have hb' : b=0 ∨ b=1 := by omega
  have hc' : c=0 ∨ c=1 := by omega
  have hd' : d=0 ∨ d=1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
  all_goals simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at ih
  all_goals subst h
  all_goals simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hg
  all_goals subst g
  all_goals simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at gf
  all_goals subst f
  all_goals simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at fe
  all_goals subst e
  all_goals simp only [SevenColumn.carry,digitWeight,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at *
  all_goals omega

private theorem next_three_reverse_zero_impossible
    (i h g a b c : Nat) (hi : 8≤i)
    (ri : SevenColumn.carry i a=0)
    (rh : SevenColumn.carry h b=0)
    (rg : SevenColumn.carry g c=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i a)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h b) : False := by
  have hir : i+a<10 := by
    unfold SevenColumn.carry at ri
    omega
  have hhr : h+b<10 := by
    unfold SevenColumn.carry at rh
    omega
  have hgr : g+c<10 := by
    unfold SevenColumn.carry at rg
    omega
  have hiCases : i=8 ∨ i=9 := by omega
  rcases hiCases with rfl | rfl
  · have haCases : a=0 ∨ a=1 := by omega
    rcases haCases with rfl | rfl
    · simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at ih
      omega
    · simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at ih
      omega
  · have ha0 : a=0 := by omega
    subst a
    have hh9 : h=9 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using ih
    subst h
    have hb0 : b=0 := by omega
    subst b
    have hg18 : g=18 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hg
    omega

private theorem eight_survivor_same_maps
    (S L N M V v : Nat) (J I H G F E A P C : Nat → Nat)
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (haJ : Admissible S J) (hSL : S+1=L)
    (hgrow : DecimalDigits.carry J S=1)
    (hmap : ∀ m, m<L → nextColumns J S m=I m)
    (_hinside : 23<L)
    (hi9 : I 9=7) (hi12 : I 12=14) (hi13 : I 13=10)
    (hi14 : I 14=5) (hi15 : I 15=9) (hj14 : J 14=10)
    (run : ∀ m, 16≤m → m<22 → I m=9)
    (hi22 : I 22=12) (hi23 : I 23=13)
    (hil23 : DecimalDigits.carry I 23=1)
    (hhl23 : DecimalDigits.carry H 23=0)
    (hgl23 : DecimalDigits.carry G 23=1)
    (hfl23 : DecimalDigits.carry F 23=0)
    (hfr23 : DecimalDigits.carry F (L-23)=1)
    (hweight : digitWeight (E 23)≤3 ∨ 8≤digitWeight (E 23))
    (hn2 : digitWeight (E 23)≠2) (hn8 : digitWeight (E 23)≠8)
    (hn0 : E 23≠0) (hn3 : E 23≠3) (hn12 : E 23≠12) :
    26<L ∧ 8≤I 24 ∧
      ((E 23=1 ∧ H 23=7 ∧ G 23=14 ∧ F 23=10 ∧
        DecimalDigits.carry I (L-24)=0 ∧ DecimalDigits.carry H (L-24)=0 ∧
        DecimalDigits.carry G (L-24)=1 ∧ DecimalDigits.carry F (L-24)=1) ∨
      (E 23=9 ∧ H 23=8 ∧ G 23=16 ∧ F 23=14 ∧
        DecimalDigits.carry I (L-24)=1 ∧ DecimalDigits.carry H (L-24)=0 ∧
        DecimalDigits.carry G (L-24)=1 ∧ DecimalDigits.carry F (L-24)=1) ∨
      (E 23=10 ∧ H 23=8 ∧ G 23=17 ∧ F 23=15 ∧
        DecimalDigits.carry I (L-24)=1 ∧ DecimalDigits.carry H (L-24)=1 ∧
        DecimalDigits.carry G (L-24)=0 ∧ DecimalDigits.carry F (L-24)=0)) := by
  have _hL : 26<L := by
    by_cases h24 : L=24
    · have hs := base.admissible_I.2.2.2.1 9 (by omega)
      rw [show L-1-9=14 by omega] at hs
      rw [hi9,hi14] at hs
      omega
    by_cases h25 : L=25
    · have hs := base.admissible_I.2.2.2.1 9 (by omega)
      rw [show L-1-9=15 by omega] at hs
      rw [hi9,hi15] at hs
      omega
    by_cases h26 : L=26
    · have hs := base.admissible_I.2.2.2.1 12 (by omega)
      rw [show L-1-12=13 by omega] at hs
      rw [hi12,hi13] at hs
      omega
    omega
  have hjl15 : DecimalDigits.carry J 15=1 := by
    have _hb := DecimalDigits.carry_bounded J S haJ.2.2.1 14 (by omega)
    change (J 14+DecimalDigits.carry J 14)/10=1
    rw [hj14]
    omega
  have hprev : J (15-1)=1+9*DecimalDigits.carry J 15 := by
    simpa only [Nat.reduceSub,hjl15,Nat.reduceMul,Nat.reduceAdd] using hj14
  have hj15 := (nineParityPrior% switch_on_nine) S L J I haJ hgrow hSL hmap
    1 15 (by decide) (by decide) (by decide) (by omega) hprev hi15
  simp only [Nat.reduceSub,Nat.reduceAdd] at hj15
  have hj16 := (nineParityPrior% switch_on_nine) S L J I haJ hgrow hSL hmap
    8 16 (by decide) (by decide) (by decide) (by omega) (by simpa only [Nat.reduceSub] using hj15) (run 16 (by decide) (by decide))
  simp only [Nat.reduceSub,Nat.reduceAdd] at hj16
  have hj17 := (nineParityPrior% switch_on_nine) S L J I haJ hgrow hSL hmap
    1 17 (by decide) (by decide) (by decide) (by omega) (by simpa only [Nat.reduceSub] using hj16) (run 17 (by decide) (by decide))
  simp only [Nat.reduceSub,Nat.reduceAdd] at hj17
  have hj18 := (nineParityPrior% switch_on_nine) S L J I haJ hgrow hSL hmap
    8 18 (by decide) (by decide) (by decide) (by omega) (by simpa only [Nat.reduceSub] using hj17) (run 18 (by decide) (by decide))
  simp only [Nat.reduceSub,Nat.reduceAdd] at hj18
  have hj19 := (nineParityPrior% switch_on_nine) S L J I haJ hgrow hSL hmap
    1 19 (by decide) (by decide) (by decide) (by omega) (by simpa only [Nat.reduceSub] using hj18) (run 19 (by decide) (by decide))
  simp only [Nat.reduceSub,Nat.reduceAdd] at hj19
  have hj20 := (nineParityPrior% switch_on_nine) S L J I haJ hgrow hSL hmap
    8 20 (by decide) (by decide) (by decide) (by omega) (by simpa only [Nat.reduceSub] using hj19) (run 20 (by decide) (by decide))
  simp only [Nat.reduceSub,Nat.reduceAdd] at hj20
  have hj21 := (nineParityPrior% switch_on_nine) S L J I haJ hgrow hSL hmap
    1 21 (by decide) (by decide) (by decide) (by omega) (by simpa only [Nat.reduceSub] using hj20) (run 21 (by decide) (by decide))
  simp only [Nat.reduceSub,Nat.reduceAdd] at hj21
  have hi24 := (eightZeroPrior% growing_twelve_thirteen_next_lower) S L J I haJ (by omega)
    hSL hgrow hmap hj21 hi22 hi23
  have hrF23 := (eThreeSevenFolded% reverse_frame) F L 23 base.admissible_F (by omega)
  simp only [Nat.reduceAdd] at hrF23
  rw [hfr23] at hrF23
  have hIH23 := (eThreeSevenFolded% nongrowing_emission) I L 23
    base.admissible_I (by omega) base.mode_I
  have hHG23 := (eThreeSevenFolded% nongrowing_emission) H L 23
    base.admissible_H (by omega) base.mode_H
  have hGF23 := (eThreeSevenFolded% nongrowing_emission) G L 23
    base.admissible_G (by omega) base.mode_G
  have hFE23 := (eThreeSevenFolded% nongrowing_emission) F L 23
    base.admissible_F (by omega) base.mode_F
  simp only [Nat.reduceAdd] at hIH23 hHG23 hGF23 hFE23
  rw [base.map_IH 23 (by omega),hil23,hi23] at hIH23
  rw [base.map_HG 23 (by omega),hhl23] at hHG23
  rw [base.map_GF 23 (by omega),hgl23] at hGF23
  rw [base.map_FE 23 (by omega),hfl23] at hFE23
  have rows := thirteen_surviving_rows (H 23) (G 23) (F 23) (E 23)
    (DecimalDigits.carry I (L-24)) (DecimalDigits.carry H (L-24))
    (DecimalDigits.carry G (L-24)) (DecimalDigits.carry F (L-24))
    ((eThreeSevenFolded% port_bit) I L 24 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 24 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 24 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 24 base.admissible_F)
    hrF23 hIH23 hHG23 hGF23 hFE23 hweight hn2 hn8 hn0 hn3 hn12
  refine ⟨_hL,hi24,?_⟩
  rcases rows with row1 | row2 | row3 | row4
  · exact Or.inl row1
  · exfalso
    obtain ⟨_he9,hh7,_hg14,_hf9,hiBack,hhBack,hgBack,_hfBack⟩ := row2
    have hil24 : DecimalDigits.carry I 24=1 := by
      change SevenColumn.carry (I 23) (DecimalDigits.carry I 23)=1
      simpa only [hi23,hil23] using (show SevenColumn.carry 13 1=1 from rfl)
    have hhl24 : DecimalDigits.carry H 24=0 := by
      change SevenColumn.carry (H 23) (DecimalDigits.carry H 23)=0
      simpa only [hh7,hhl23] using (show SevenColumn.carry 7 0=0 from rfl)
    have hrI24 := (eThreeSevenFolded% reverse_frame) I L 24 base.admissible_I (by omega)
    have hrH24 := (eThreeSevenFolded% reverse_frame) H L 24 base.admissible_H (by omega)
    have hrG24 := (eThreeSevenFolded% reverse_frame) G L 24 base.admissible_G (by omega)
    simp only [Nat.reduceAdd] at hrI24 hrH24 hrG24
    rw [hiBack] at hrI24
    rw [hhBack] at hrH24
    rw [hgBack] at hrG24
    have hIH24 := (eThreeSevenFolded% nongrowing_emission) I L 24
      base.admissible_I (by omega) base.mode_I
    have hHG24 := (eThreeSevenFolded% nongrowing_emission) H L 24
      base.admissible_H (by omega) base.mode_H
    simp only [Nat.reduceAdd] at hIH24 hHG24
    rw [base.map_IH 24 (by omega),hil24] at hIH24
    rw [base.map_HG 24 (by omega),hhl24] at hHG24
    exact next_three_reverse_zero_impossible (I 24) (H 24) (G 24)
      (DecimalDigits.carry I (L-25)) (DecimalDigits.carry H (L-25))
      (DecimalDigits.carry G (L-25)) hi24 hrI24 hrH24 hrG24 hIH24 hHG24
  · exact Or.inr (Or.inl row3)
  · exact Or.inr (Or.inr row4)

def OriginalNineRunTwentyTwoEightSurvivorHistory
    (tau W t tI L N M V K0 W0 v : Nat)
    (gFinal i h g f e a p c s : Nat → Nat) : Prop :=
  OriginalNineRunTwentyTwoEightNontwelveHistory
    tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s ∧
  ∃ k, ((
(
(
(
(
(
(
(
( (((16≤k ∧ k+1<L ∧ ((columnSum i L) k=12 ∨ (columnSum i L) k=13 ∨ (columnSum i L) k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧ DecimalDigits.carry (columnSum h L) k=1 ∧ DecimalDigits.carry (columnSum g L) k=0 ∧ DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧ DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=1 ∧ DecimalDigits.carry (columnSum f L) (L-k)=0 ∧ DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 16≤m → m<k → (columnSum i L) m=9 ∧ (columnSum h L) m=9 ∧ (columnSum g L) m=9 ∧ (columnSum f L) m=9 ∧ (columnSum e L) m=9) ∧ k%2=0 ∧
    ((columnSum i L) k=13 → (columnSum h L) k=6 ∧ (columnSum g L) k=14 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧
      DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∧
    ((columnSum i L) k=14 → (columnSum h L) k=9 ∧ (columnSum g L) k=9 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧
      DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∧
    ((columnSum i L) k=12 →
    ((columnSum h L) k=4 ∧ (columnSum g L) k=9 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∨
    ((columnSum h L) k=4 ∧ (columnSum g L) k=10 ∧ DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧
      (columnSum f L) k=DecimalDigits.carry (columnSum g L) (L-(k+1)) ∧ (columnSum e L) k=2*(columnSum f L) k+1+DecimalDigits.carry (columnSum f L) (L-(k+1))) ∨
    ((columnSum h L) k=5 ∧ (columnSum g L) k=11 ∧ DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧
      (columnSum f L) k=2+DecimalDigits.carry (columnSum g L) (L-(k+1)) ∧ (columnSum e L) k=2*(columnSum f L) k+1+DecimalDigits.carry (columnSum f L) (L-(k+1))) ∨
    ((columnSum h L) k=5 ∧ (columnSum g L) k=12 ∧ (columnSum f L) k=4 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum g L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0))) ∧ k≤24 ∧
    (k=24 → columnSum i L k=12 ∧
      (columnSum g L k=10 ∨ columnSum g L k=11 ∨ columnSum g L k=12))) ∧ k≤22) ∧
    (k=22 → (columnSum i L k=13 ∨ columnSum i L k=14 ∨ columnSum g L k=9) →
      ∃ previous K,
        Canonical (orbit 196 (tau-2)) previous K ∧ K+1=W ∧
        (∀ j, j<W → nextColumns (columnSum previous K) K j=columnSum gFinal W j) ∧
        GrowingEarlier W K previous gFinal ∧
        17≤columnSum previous K 18 ∧ 17≤columnSum previous K 19)) ∧
    (k=22 → columnSum i L k=12 ∧
      (columnSum g L k=10 ∨ columnSum g L k=11 ∨ columnSum g L k=12))
    ) ∧
    (k=22 → columnSum i L k=12 ∧
      (columnSum g L k=10 ∨ columnSum g L k=11))
    ) ∧
    (k=22 → columnSum e L 22=8 →
      digitWeight (columnSum e L 23)≤3 ∨ 8≤digitWeight (columnSum e L 23))
    ) ∧
    (k=22 → columnSum e L 22=8 →
      (columnSum i L 23=13 ∨
        (columnSum i L 23=14 ∧ columnSum h L 23=9 ∧
          columnSum g L 23=18 ∧ columnSum f L 23=18 ∧ columnSum e L 23=17 ∧
          DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
          DecimalDigits.carry (columnSum h L) (L-24)=0 ∧
          DecimalDigits.carry (columnSum g L) (L-24)=1 ∧
          DecimalDigits.carry (columnSum f L) (L-24)=1)))
    ) ∧
    (k=22 → columnSum e L 22=8 → columnSum i L 23=13)
    ) ∧
    (k=22 → columnSum e L 22=8 →
      digitWeight (columnSum e L 23)≠2 ∧ digitWeight (columnSum e L 23)≠8)
    ) ∧
    (k=22 → columnSum e L 22=8 → columnSum e L 23≠0)
    ) ∧
    (k=22 → columnSum e L 22=8 → columnSum e L 23≠3)
    ) ∧
    (k=22 → columnSum e L 22=8 → columnSum e L 23≠12)) ∧
    (k=22 → columnSum e L 22=8 →
      26<L ∧ 8≤columnSum i L 24 ∧
      (((columnSum e L) 23=1 ∧ (columnSum h L) 23=7 ∧ (columnSum g L) 23=14 ∧ (columnSum f L) 23=10 ∧
        DecimalDigits.carry (columnSum i L) (L-24)=0 ∧ DecimalDigits.carry (columnSum h L) (L-24)=0 ∧
        DecimalDigits.carry (columnSum g L) (L-24)=1 ∧ DecimalDigits.carry (columnSum f L) (L-24)=1) ∨
      ((columnSum e L) 23=9 ∧ (columnSum h L) 23=8 ∧ (columnSum g L) 23=16 ∧ (columnSum f L) 23=14 ∧
        DecimalDigits.carry (columnSum i L) (L-24)=1 ∧ DecimalDigits.carry (columnSum h L) (L-24)=0 ∧
        DecimalDigits.carry (columnSum g L) (L-24)=1 ∧ DecimalDigits.carry (columnSum f L) (L-24)=1) ∨
      ((columnSum e L) 23=10 ∧ (columnSum h L) 23=8 ∧ (columnSum g L) 23=17 ∧ (columnSum f L) 23=15 ∧
        DecimalDigits.carry (columnSum i L) (L-24)=1 ∧ DecimalDigits.carry (columnSum h L) (L-24)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-24)=0 ∧ DecimalDigits.carry (columnSum f L) (L-24)=0)))

theorem original_nine_run_twenty_two_eight_survivors
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) :
    OriginalNineRunTwentyTwoEightSurvivorHistory tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s := by
  have old := original_nine_run_twenty_two_eight_nontwelve
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13
  obtain ⟨k,saved⟩ := old.2
  have retained := saved
  have selected := saved.1.1.1.1.1.1.1.1.1.1.1.1
  rcases selected with ⟨_hk16,hkL,hexit,hIL,hHL,hGL,hFL,
    _hIR,_hHR,_hGR,_hFR,_hER,run,_even,contact13,contact14,contact12⟩
  refine ⟨old,k,retained,?_⟩
  intro hk he8
  rcases hk with rfl
  have hi22 : columnSum i L 22=12 := by
    rcases hexit with h12 | h13 | h14
    · exact h12
    · have he9 := (contact13 h13).2.2.2.1
      omega
    · have he9 := (contact14 h14).2.2.2.1
      omega
  have hi23 : columnSum i L 23=13 := retained.1.1.1.1.2 rfl he8
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,_hq,_hS,_hK,_hagej,_hageq,hSL,_hKS,_hnextj,_hnextq,
    hmapj,_hmapq,hgrowj,_hgrowq,_incoming,_extension,ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incomingNine,_tenth,eleven⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
  have parity := refine_fourteen_ten_nine_run_parity R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
  obtain ⟨_kept,hi14,hj14,_hh14,_hg14,_hf14,_he14,hi15,_rest⟩ := parity
  have gBit := (eThreeSevenFolded% port_bit) (columnSum g L) L 23 base.admissible_G
  have fBit := (eThreeSevenFolded% port_bit) (columnSum f L) L 23 base.admissible_F
  rcases contact12 hi22 with h9 | h10 | h11 | h12
  · have he9 := h9.2.2.2.1
    omega
  · obtain ⟨_hh,_hg,_hiBack,_hhBack,hf,he⟩ := h10
    simp only [Nat.reduceAdd] at hf he
    omega
  · obtain ⟨hh5,hg11,_hiBack,_hhBack,hf,he⟩ := h11
    simp only [Nat.reduceAdd] at hf he
    have hf3 : columnSum f L 22=3 := by omega
    have _hgBack : DecimalDigits.carry (columnSum g L) (L-23)=1 := by omega
    have hfBack : DecimalDigits.carry (columnSum f L) (L-23)=1 := by omega
    have hil23 : DecimalDigits.carry (columnSum i L) 23=1 := by
      change SevenColumn.carry (columnSum i L 22) (DecimalDigits.carry (columnSum i L) 22)=1
      rw [hi22,hIL]
      all_goals decide +kernel
    have hhl23 : DecimalDigits.carry (columnSum h L) 23=0 := by
      change SevenColumn.carry (columnSum h L 22) (DecimalDigits.carry (columnSum h L) 22)=0
      rw [hh5,hHL]
      all_goals decide +kernel
    have hgl23 : DecimalDigits.carry (columnSum g L) 23=1 := by
      change SevenColumn.carry (columnSum g L 22) (DecimalDigits.carry (columnSum g L) 22)=1
      rw [hg11,hGL]
      all_goals decide +kernel
    have hfl23 : DecimalDigits.carry (columnSum f L) 23=0 := by
      change SevenColumn.carry (columnSum f L 22) (DecimalDigits.carry (columnSum f L) 22)=0
      rw [hf3,hFL]
      all_goals decide +kernel
    have hweight := retained.1.1.1.1.1.1.2 rfl he8
    have hweightNe := retained.1.1.1.2 rfl he8
    have hn0 := retained.1.1.2 rfl he8
    have hn3 := retained.1.2 rfl he8
    have hn12 := retained.2 rfl he8
    exact eight_survivor_same_maps S L N M V v
      (columnSum j S) (columnSum i L) (columnSum h L) (columnSum g L)
      (columnSum f L) (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      base (canonical_admissible _ _ _ hj) hSL hgrowj hmapj hkL
      hi9 hi12 hi13 hi14 hi15 hj14
      (fun m hm16 hm22 => (run m hm16 hm22).1)
      hi22 hi23 hil23 hhl23 hgl23 hfl23 hfBack
      hweight hweightNe.1 hweightNe.2 hn0 hn3 hn12
  · have he9 := h12.2.2.2.1
    omega

#print axioms CapActualFirstHitNineRunTwentyTwoEightSurvivorRows.original_nine_run_twenty_two_eight_survivors

end CapActualFirstHitNineRunTwentyTwoEightSurvivorRows
