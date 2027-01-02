import Lean
import P196.CapActualFirstHitNineRunTwentyTwoEightWeightPruning

/-!
The SAME original k22/E22=8 branch cannot have E23=0.
The earlier actual J-to-I growing map and the accepted alternating-nine
switch force I24>=8. The four retained nongrowing maps instead force
the incompatible reverse-zero F24 bound. All source-nine alternatives
and the reflected widths24/25/26 are explicit.
The previous complete record, selected k and original FirstP witnesses
remain unchanged. This excludes only the zero next cell; all other
next values and all smaller original contact arms remain.
The accepted nine-switch proof and all earlier original-time transport
retain their prior credit. No shifted FirstHitSegment is introduced.
-/
namespace CapActualFirstHitNineRunTwentyTwoEightZeroExclusion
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

macro "nineParityPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
    (`Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity ++ n.getId)))

private theorem thirteen_zero_ports
    (h g f a b c d : Nat)
    (_hh : h<19) (_hg : g<19) (_hf : f<19)
    (_ha : a<2) (_hb : b<2) (_hc : c<2) (_hd : d<2)
    (rh : SevenColumn.carry h b=0)
    (rg : SevenColumn.carry g c=1)
    (rf : SevenColumn.carry f d=1)
    (ih : h=SevenColumn.lowDigit 13 1+SevenColumn.lowDigit 13 a)
    (heG : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g c)
    (fe : 0=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f d) :
    h=7 ∧ g=14 ∧ f=10 ∧ a=0 ∧ b=0 ∧ c=1 ∧ d=0 := by
  have hf10 : f=10 ∧ d=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at rf fe
    omega
  obtain ⟨rfl,rfl⟩ := hf10
  have hg14 : g=14 ∧ c=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at rg gf
    omega
  obtain ⟨rfl,rfl⟩ := hg14
  have hh7 : h=7 ∧ b=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at rh heG
    omega
  obtain ⟨rfl,rfl⟩ := hh7
  have ha0 : a=0 := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at ih
    omega
  exact ⟨rfl,rfl,rfl,ha0,rfl,rfl,rfl⟩

private theorem zero_next_row_impossible
    (i h g f a b c d : Nat)
    (_hi : i<19) (_hh : h<19) (_hg : g<19) (_hf : f<19)
    (_ha : a<2) (_hb : b<2) (_hc : c<2) (_hd : d<2)
    (_hi8 : 8≤i)
    (ri : SevenColumn.carry i a=0)
    (rh : SevenColumn.carry h b=0)
    (_rg : SevenColumn.carry g c=1)
    (rf : SevenColumn.carry f d=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i a)
    (heG : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g c) : False := by
  have hi9 : i=9 ∧ a=0 ∧ h=9 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at ri rh ih
    omega
  obtain ⟨rfl,rfl,rfl⟩ := hi9
  have hb0 : b=0 := by
    simp only [SevenColumn.carry] at rh
    omega
  obtain rfl := hb0
  have hg18 : g=18 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using heG
  obtain rfl := hg18
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at rf gf
  omega

private theorem growing_twelve_thirteen_next_lower
    (S L : Nat) (J I : Nat → Nat)
    (ha : Admissible S J) (hS : 24<S)
    (_hwidth : S+1=L) (hmode : DecimalDigits.carry J S=1)
    (hmap : ∀ j, j<L → nextColumns J S j=I j)
    (hprevious : J 21=8+9*DecimalDigits.carry J 22)
    (hI22 : I 22=12) (hI23 : I 23=13) : 8≤I 24 := by
  have _hlow22 : DecimalDigits.carry J 22<2 :=
    Nat.lt_succ_of_le (DecimalDigits.carry_bounded J S ha.2.2.1 22 (by omega))
  have _hlow23 : DecimalDigits.carry J 23<2 :=
    Nat.lt_succ_of_le (DecimalDigits.carry_bounded J S ha.2.2.1 23 (by omega))
  have _hlow24 : DecimalDigits.carry J 24<2 :=
    Nat.lt_succ_of_le (DecimalDigits.carry_bounded J S ha.2.2.1 24 (by omega))
  have _hback22 := (eThreeSevenFolded% port_bit) J S 22 ha
  have _hback23 := (eThreeSevenFolded% port_bit) J S 23 ha
  have _hback24 := (eThreeSevenFolded% port_bit) J S 24 ha
  have _hbound22 := ha.2.2.1 22 (by omega)
  have _hbound23 := ha.2.2.1 23 (by omega)
  have he22 := (eThreeSevenFolded% growing_emission) J S 22 ha (by omega) (by decide) hmode
  simp only [Nat.reduceSub] at he22
  rw [hmap 22 (by omega),hI22,hprevious] at he22
  have hr22 := (eThreeSevenFolded% reverse_frame) J S 22 ha (by omega)
  simp only [Nat.reduceAdd] at hr22
  have hf23 : SevenColumn.carry (J 22) (DecimalDigits.carry J 22)=
      DecimalDigits.carry J 23 := by rfl
  have hJ22 : J 22=4+9*DecimalDigits.carry J 23 := by
    have hquot22 :
        (8+9*DecimalDigits.carry J 22+DecimalDigits.carry J (S-22))/10=
          DecimalDigits.carry J 22 := by
      have hp : DecimalDigits.carry J 22=0 ∨ DecimalDigits.carry J 22=1 := by omega
      rcases hp with hp0 | hp1
      · rw [hp0]
        omega
      · rw [hp1]
        omega
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he22 hr22 hf23
    omega
  have he23 := (eThreeSevenFolded% growing_emission) J S 23 ha (by omega) (by decide) hmode
  simp only [Nat.reduceSub] at he23
  rw [hmap 23 (by omega),hI23,hJ22] at he23
  have hr23 := (eThreeSevenFolded% reverse_frame) J S 23 ha (by omega)
  simp only [Nat.reduceAdd] at hr23
  have hf24 : SevenColumn.carry (J 23) (DecimalDigits.carry J 23)=
      DecimalDigits.carry J 24 := by rfl
  have hJ23 : J 23=9+9*DecimalDigits.carry J 24 ∧
      DecimalDigits.carry J (S-23)=DecimalDigits.carry J 24 := by
    have hquot23 :
        (4+9*DecimalDigits.carry J 23+DecimalDigits.carry J (S-23))/10=
          DecimalDigits.carry J 23 := by
      have hp : DecimalDigits.carry J 23=0 ∨ DecimalDigits.carry J 23=1 := by omega
      rcases hp with hp0 | hp1
      · rw [hp0]
        omega
      · rw [hp1]
        omega
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he23 hr23 hf24
    omega
  have he24 := (eThreeSevenFolded% growing_emission) J S 24 ha hS (by decide) hmode
  simp only [Nat.reduceSub] at he24
  rw [hmap 24 (by omega),hJ23.1] at he24
  rw [hJ23.1,hJ23.2] at hr23
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at he24 hr23
  omega

private theorem eight_zero_same_maps_impossible
    (S L N M V v : Nat) (J I H G F E A P C : Nat → Nat)
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (haJ : Admissible S J) (hSL : S+1=L)
    (hgrow : DecimalDigits.carry J S=1)
    (hmap : ∀ m, m<L → nextColumns J S m=I m)
    (_hinside : 23<L)
    (hi9 : I 9=7) (hi12 : I 12=14) (hi13 : I 13=10)
    (hi14 : I 14=5) (hi15 : I 15=9) (hj14 : J 14=10)
    (run : ∀ m, 16≤m → m<22 → I m=9)
    (hi22 : I 22=12) (hi23 : I 23=13) (he23 : E 23=0)
    (hil23 : DecimalDigits.carry I 23=1)
    (hhl23 : DecimalDigits.carry H 23=0)
    (hgl23 : DecimalDigits.carry G 23=1)
    (hfl23 : DecimalDigits.carry F 23=0)
    (hhr23 : DecimalDigits.carry H (L-23)=0)
    (hgr23 : DecimalDigits.carry G (L-23)=1)
    (hfr23 : DecimalDigits.carry F (L-23)=1) : False := by
  have _hL : 26<L := by
    by_cases h24 : L=24
    · have hs := base.admissible_I.2.2.2.1 9 (by omega)
      rw [h24] at hs
      simp only [Nat.reduceSub] at hs
      rw [hi9,hi14] at hs
      omega
    by_cases h25 : L=25
    · have hs := base.admissible_I.2.2.2.1 9 (by omega)
      rw [h25] at hs
      simp only [Nat.reduceSub] at hs
      rw [hi9,hi15] at hs
      omega
    by_cases h26 : L=26
    · have hs := base.admissible_I.2.2.2.1 12 (by omega)
      rw [h26] at hs
      simp only [Nat.reduceSub] at hs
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
  have hi24 := growing_twelve_thirteen_next_lower S L J I haJ (by omega)
    hSL hgrow hmap hj21 hi22 hi23
  have hrH23 := (eThreeSevenFolded% reverse_frame) H L 23 base.admissible_H (by omega)
  have hrG23 := (eThreeSevenFolded% reverse_frame) G L 23 base.admissible_G (by omega)
  have hrF23 := (eThreeSevenFolded% reverse_frame) F L 23 base.admissible_F (by omega)
  simp only [Nat.reduceAdd] at hrH23 hrG23 hrF23
  rw [hhr23] at hrH23
  rw [hgr23] at hrG23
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
  rw [base.map_FE 23 (by omega),hfl23,he23] at hFE23
  obtain ⟨hh7,hg14,_hf10,hiBack,hhBack,hgBack,hfBack⟩ := thirteen_zero_ports
    (H 23) (G 23) (F 23)
    (DecimalDigits.carry I (L-24)) (DecimalDigits.carry H (L-24))
    (DecimalDigits.carry G (L-24)) (DecimalDigits.carry F (L-24))
    (Nat.lt_succ_of_le (base.admissible_H.2.2.1 23 (by omega)))
    (Nat.lt_succ_of_le (base.admissible_G.2.2.1 23 (by omega)))
    (Nat.lt_succ_of_le (base.admissible_F.2.2.1 23 (by omega)))
    ((eThreeSevenFolded% port_bit) I L 24 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 24 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 24 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 24 base.admissible_F)
    hrH23 hrG23 hrF23 hIH23 hHG23 hGF23 hFE23
  have hil24 : DecimalDigits.carry I 24=1 := by
    change SevenColumn.carry (I 23) (DecimalDigits.carry I 23)=1
    rw [hi23,hil23]
    all_goals decide +kernel
  have hhl24 : DecimalDigits.carry H 24=0 := by
    change SevenColumn.carry (H 23) (DecimalDigits.carry H 23)=0
    rw [hh7,hhl23]
    all_goals decide +kernel
  have hgl24 : DecimalDigits.carry G 24=1 := by
    change SevenColumn.carry (G 23) (DecimalDigits.carry G 23)=1
    rw [hg14,hgl23]
    all_goals decide +kernel
  have hrI24 := (eThreeSevenFolded% reverse_frame) I L 24 base.admissible_I (by omega)
  have hrH24 := (eThreeSevenFolded% reverse_frame) H L 24 base.admissible_H (by omega)
  have hrG24 := (eThreeSevenFolded% reverse_frame) G L 24 base.admissible_G (by omega)
  have hrF24 := (eThreeSevenFolded% reverse_frame) F L 24 base.admissible_F (by omega)
  simp only [Nat.reduceAdd] at hrI24 hrH24 hrG24 hrF24
  rw [hiBack] at hrI24
  rw [hhBack] at hrH24
  rw [hgBack] at hrG24
  rw [hfBack] at hrF24
  have hIH24 := (eThreeSevenFolded% nongrowing_emission) I L 24
    base.admissible_I (by omega) base.mode_I
  have hHG24 := (eThreeSevenFolded% nongrowing_emission) H L 24
    base.admissible_H (by omega) base.mode_H
  have hGF24 := (eThreeSevenFolded% nongrowing_emission) G L 24
    base.admissible_G (by omega) base.mode_G
  simp only [Nat.reduceAdd] at hIH24 hHG24 hGF24
  rw [base.map_IH 24 (by omega),hil24] at hIH24
  rw [base.map_HG 24 (by omega),hhl24] at hHG24
  rw [base.map_GF 24 (by omega),hgl24] at hGF24
  exact zero_next_row_impossible (I 24) (H 24) (G 24) (F 24)
    (DecimalDigits.carry I (L-25)) (DecimalDigits.carry H (L-25))
    (DecimalDigits.carry G (L-25)) (DecimalDigits.carry F (L-25))
    (Nat.lt_succ_of_le (base.admissible_I.2.2.1 24 (by omega)))
    (Nat.lt_succ_of_le (base.admissible_H.2.2.1 24 (by omega)))
    (Nat.lt_succ_of_le (base.admissible_G.2.2.1 24 (by omega)))
    (Nat.lt_succ_of_le (base.admissible_F.2.2.1 24 (by omega)))
    ((eThreeSevenFolded% port_bit) I L 25 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 25 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 25 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 25 base.admissible_F)
    hi24 hrI24 hrH24 hrG24 hrF24 hIH24 hHG24 hGF24

def OriginalNineRunTwentyTwoEightNonzeroHistory
    (tau W t tI L N M V K0 W0 v : Nat)
    (gFinal i h g f e a p c s : Nat → Nat) : Prop :=
  OriginalNineRunTwentyTwoEightWeightPrunedHistory
    tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s ∧
  ∃ k, (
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

theorem original_nine_run_twenty_two_eight_nonzero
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
    OriginalNineRunTwentyTwoEightNonzeroHistory tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s := by
  have old := original_nine_run_twenty_two_eight_weight_pruned
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13
  obtain ⟨k,saved⟩ := old.2
  have retained := saved
  have selected := saved.1.1.1.1.1.1.1.1.1
  rcases selected with ⟨_hk16,hkL,hexit,hIL,hHL,hGL,hFL,
    _hIR,_hHR,_hGR,_hFR,_hER,run,_even,contact13,contact14,contact12⟩
  refine ⟨old,k,retained,?_⟩
  intro hk he8 he0
  rcases hk with rfl
  have hi22 : columnSum i L 22=12 := by
    rcases hexit with h12 | h13 | h14
    · exact h12
    · have he9 := (contact13 h13).2.2.2.1
      omega
    · have he9 := (contact14 h14).2.2.2.1
      omega
  have hi23 : columnSum i L 23=13 := retained.1.2 rfl he8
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
  · obtain ⟨hh5,hg11,_hiBack,hhBack,hf,he⟩ := h11
    simp only [Nat.reduceAdd] at hf he
    have hf3 : columnSum f L 22=3 := by omega
    have hgBack : DecimalDigits.carry (columnSum g L) (L-23)=1 := by omega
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
    exact eight_zero_same_maps_impossible S L N M V v
      (columnSum j S) (columnSum i L) (columnSum h L) (columnSum g L)
      (columnSum f L) (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      base (canonical_admissible _ _ _ hj) hSL hgrowj hmapj hkL
      hi9 hi12 hi13 hi14 hi15 hj14
      (fun m hm16 hm22 => (run m hm16 hm22).1)
      hi22 hi23 he0 hil23 hhl23 hgl23 hfl23 hhBack hgBack hfBack
  · have he9 := h12.2.2.2.1
    omega

theorem original_firstp_nine_run_twenty_two_eight_nonzero
    (tau W F P V R S v : Nat) (g final p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : FirstPHighReturnOriginalSuccessorHistory (tau-19) P V R S v p c s) :
    OriginalFirstHitFirstFamilyLink tau W F P V R S v g final p c s ∧
    ∃ e a U N, (
(
(
(
(
(
(
      ((
      (2≤tau-19 ∧ (tau-19)-2<tau-19 ∧ ((tau-19)-2)+7=(tau-19)+5 ∧
        FirstGrowingActualFrame ((tau-19)-2) U N P V v e a p c ∧
        FirstGrowingActualEighthHistory ((tau-19)-2) U N P V v e a p c ∧
        OriginalFifthActualSuccessorHistory ((tau-19)-2) R S s) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyFourContactHistory W
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s)) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunBelowTwentyFourHistory W
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s)) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoModeHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s)) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoLowContactHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s)
    ) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoTwoLowContactsHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s)
    ) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoEightContactHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s)
    ) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoEightNextHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s)
    ) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoEightThirteenHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s)
    ) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoEightWeightPrunedHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s)
    ) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoEightNonzeroHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s) := by
  have previous := original_firstp_nine_run_twenty_two_eight_weight_pruned
    tau W F P V R S v g final p c s segment0 old
  obtain ⟨linked,e,a,U,N,saved⟩ := previous
  have retained := saved
  have earlier := saved.1.1.1.1.1
  rcases earlier with ⟨⟨⟨⟨⟨ht,_hage,_htime,frame,_eighth,_successor⟩,_prior⟩,_below⟩,_mode⟩,_low⟩
  refine ⟨linked,e,a,U,N,retained,?_⟩
  intro tI i h q f history hi7 hi8 hi9 hi12 hi13
  exact original_nine_run_twenty_two_eight_nonzero
    tau W F ((tau-19)-2) tI U N P V R S v g final i h q f e a p c s
    segment0 frame (by omega) history hi7 hi8 hi9 hi12 hi13

end CapActualFirstHitNineRunTwentyTwoEightZeroExclusion

#print axioms CapActualFirstHitNineRunTwentyTwoEightZeroExclusion.original_nine_run_twenty_two_eight_nonzero
#print axioms CapActualFirstHitNineRunTwentyTwoEightZeroExclusion.original_firstp_nine_run_twenty_two_eight_nonzero
