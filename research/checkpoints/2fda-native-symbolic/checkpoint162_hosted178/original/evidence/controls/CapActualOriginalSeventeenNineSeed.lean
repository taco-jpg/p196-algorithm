import Lean
import P196.CapActualFirstHitNineRunTwentyTwoEightThreeExclusion

/-! Unchanged SAME-frame seed proof isolated from the long future proof.
The theorem body is byte-identical to the consumed source; only its helper namespace and visibility change. -/
namespace CapActualOriginalSeventeenNineSeed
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

theorem seventeen_nine_nonhigh_same_successor
    (V W : Nat) (C B D R S : Nat → Nat)
    (frame : OriginalJZeroSuccessorFrame V W C B D R S)
    (hV : 25<V) (h10 : C 10=0) (h11 : C 11=10)
    (hblock : ∀ i, 12≤i → i<22 → C i=18)
    (h22 : C 22=17) (h23 : C 23=9) (h24 : C 24≤9) :
    S 0=10 ∧ S 4=11 ∧ S 12=13 ∧ S 13=15 ∧
    (∀ i, 14≤i → i≤21 → S i=18) ∧
    ((S 22=14 ∧ 6≤S 23 ∧ S 23≤7) ∨
      (S 22=12 ∧ 12≤S 23 ∧ S 23≤13) ∨
      (S 22=13 ∧ S 23=4) ∨ (S 22=16 ∧ 10≤S 23 ∧ S 23≤11)) := by
  have hB : ∀ i, 12≤i → i≤21 → B i=18 := by
    intro i hi hitop
    rw [← frame.map_CB i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) C V i frame.admissible_C
      frame.mode_C (by omega) (by omega)
    · by_cases hi12 : i=12
      · subst i
        simpa only [Nat.reduceSub,h11] using (show (10:Nat)≤10 by decide)
      · rw [hblock (i-1) (by omega) (by omega)]
        decide
    · exact hblock i hi (by omega)
    · by_cases hi21 : i=21
      · subst i
        simpa only [Nat.reduceAdd,h22] using (show (10:Nat)≤17 by decide)
      · rw [hblock (i+1) (by omega) (by omega)]
        decide
  have hB10 : B 10≤2 := by
    have hl := carry_bounded C V frame.admissible_C.2.2.1 10 (by omega)
    have hr := carry_bounded C V frame.admissible_C.2.2.1 (V-1-10) (by omega)
    have he := folded_emission_no_overflow C V 10 (by omega)
      frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 10 (by omega),h10] at he
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hB11 : B 11=1 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) C V 11 frame.admissible_C
      frame.mode_C (by decide) (by omega)
      (by simpa only [Nat.reduceSub,h10] using (show (0:Nat)≤8 by decide))
      (by rw [hblock 12 (by decide) (by decide)]; decide)
    rw [frame.map_CB 11 (by omega),h11] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hCl22 : carry C 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) C V 21 frame.admissible_C
      (by omega) (by rw [hblock 21 (by decide) (by decide)]; decide)
    simpa only [Nat.reduceAdd] using h
  have cBack24 := carry_bounded C V frame.admissible_C.2.2.1 (V-24) (by omega)
  have cBack25 := carry_bounded C V frame.admissible_C.2.2.1 (V-25) (by omega)
  have cReverse23 := (folded_carry_transition C V 23 (by omega) frame.admissible_C.2.2.2.1).2
  rw [show V-1-23=V-24 by omega,h23] at cReverse23
  have cReverse24 := (folded_carry_transition C V 24 (by omega) frame.admissible_C.2.2.2.1).2
  rw [show V-1-24=V-25 by omega] at cReverse24
  have hCr23 : carry C (V-23)=carry C (V-24) := by omega
  have hCl23 : carry C 23=1 := by
    have h := (fortyExitPrior% high_forward_carry) C V 22 frame.admissible_C
      (by omega) (by rw [h22]; decide)
    simpa only [Nat.reduceAdd] using h
  have hCl24 : carry C 24=1 := by
    change (C 23+carry C 23)/10=1
    rw [h23,hCl23]
    all_goals decide +kernel
  have c22 := folded_emission_no_overflow C V 22 (by omega)
    frame.admissible_C.2.2.2.1 frame.mode_C
  rw [frame.map_CB 22 (by omega),h22,hCl22,
    show V-1-22=V-23 by omega,hCr23] at c22
  have hB22 : 15≤B 22 ∧ B 22≤16 := by omega
  have c23 := folded_emission_no_overflow C V 23 (by omega)
    frame.admissible_C.2.2.2.1 frame.mode_C
  rw [frame.map_CB 23 (by omega),h23,hCl23,
    show V-1-23=V-24 by omega] at c23
  have c24 := folded_emission_no_overflow C V 24 (by omega)
    frame.admissible_C.2.2.2.1 frame.mode_C
  rw [frame.map_CB 24 (by omega),hCl24,
    show V-1-24=V-25 by omega] at c24
  have bBack23 := carry_bounded B V frame.admissible_B.2.2.1 (V-23) (by omega)
  have bBack24 := carry_bounded B V frame.admissible_B.2.2.1 (V-24) (by omega)
  have bBack25 := carry_bounded B V frame.admissible_B.2.2.1 (V-25) (by omega)
  have bReverse23 := (folded_carry_transition B V 23 (by omega) frame.admissible_B.2.2.2.1).2
  rw [show V-1-23=V-24 by omega] at bReverse23
  have bReverse24 := (folded_carry_transition B V 24 (by omega) frame.admissible_B.2.2.2.1).2
  rw [show V-1-24=V-25 by omega] at bReverse24
  have hBl22 : carry B 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) B V 21 frame.admissible_B
      (by omega) (by rw [hB 21 (by decide) (by decide)]; decide)
    simpa only [Nat.reduceAdd] using h
  have hBl23 : carry B 23=1 := by
    have h := (fortyExitPrior% high_forward_carry) B V 22 frame.admissible_B
      (by omega) (by omega)
    simpa only [Nat.reduceAdd] using h
  have b22 := folded_emission_no_overflow B V 22 (by omega)
    frame.admissible_B.2.2.2.1 frame.mode_B
  rw [frame.map_BD 22 (by omega),hBl22,show V-1-22=V-23 by omega] at b22
  have hD22 : 11≤D 22 ∧ D 22≤14 := by omega
  have b23 := folded_emission_no_overflow B V 23 (by omega)
    frame.admissible_B.2.2.2.1 frame.mode_B
  rw [frame.map_BD 23 (by omega),hBl23,show V-1-23=V-24 by omega] at b23
  have hD : ∀ i, 13≤i → i≤21 → D i=18 := by
    intro i hi hitop
    rw [← frame.map_BD i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) B V i frame.admissible_B
      frame.mode_B (by omega) (by omega)
    · rw [hB (i-1) (by omega) (by omega)]
      decide
    · exact hB i (by omega) (by omega)
    · by_cases hi21 : i=21
      · subst i
        simpa only [Nat.reduceAdd] using (show (10:Nat)≤B 22 by omega)
      · rw [hB (i+1) (by omega) (by omega)]
        decide
  have hD10 : D 10≤6 := by
    have hl := carry_bounded B V frame.admissible_B.2.2.1 10 (by omega)
    have hr := carry_bounded B V frame.admissible_B.2.2.1 (V-1-10) (by omega)
    have he := folded_emission_no_overflow B V 10 (by omega)
      frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 10 (by omega)] at he
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hD11 : D 11=3 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) B V 11 frame.admissible_B
      frame.mode_B (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show B 10≤8 by omega))
      (by rw [hB 12 (by decide) (by decide)]; decide)
    rw [frame.map_BD 11 (by omega),hB11] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hD12 : D 12=17 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) B V 12 frame.admissible_B
      frame.mode_B (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show B 11≤8 by omega))
      (by rw [hB 13 (by decide) (by decide)]; decide)
    rw [frame.map_BD 12 (by omega),hB 12 (by decide) (by decide)] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hR11 : R 11=7 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) D V 11 frame.admissible_D
      frame.mode_D (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show D 10≤8 by omega))
      (by simpa only [Nat.reduceAdd,hD12] using (show (10:Nat)≤17 by decide))
    rw [frame.map_DR 11 (by omega),hD11] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hR12 : R 12=15 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) D V 12 frame.admissible_D
      frame.mode_D (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show D 11≤8 by omega))
      (by rw [hD 13 (by decide) (by decide)]; decide)
    rw [frame.map_DR 12 (by omega),hD12] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hR : ∀ i, 13≤i → i≤21 → R i=18 := by
    intro i hi hi36
    rw [← frame.map_DR i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) D V i frame.admissible_D
      frame.mode_D (by omega) (by omega)
    · by_cases hi13 : i=13
      · subst i
        simpa only [Nat.reduceSub,hD12] using (show (10:Nat)≤17 by decide)
      · rw [hD (i-1) (by omega) (by omega)]
        decide
    · exact hD i hi (by omega)
    · by_cases hi22 : i=21
      · subst i
        simpa only [Nat.reduceAdd] using (show 10≤D 22 by omega)
      · rw [hD (i+1) (by omega) (by omega)]
        decide
  have dBack24 := carry_bounded D V frame.admissible_D.2.2.1 (V-24) (by omega)
  have dReverse23 := (folded_carry_transition D V 23 (by omega) frame.admissible_D.2.2.2.1).2
  rw [show V-1-23=V-24 by omega] at dReverse23
  have hDl22 : carry D 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) D V 21 frame.admissible_D
      (by omega) (by rw [hD 21 (by decide) (by decide)]; decide)
    simpa only [Nat.reduceAdd] using h
  have hDl23 : carry D 23=1 := by
    have h := (fortyExitPrior% high_forward_carry) D V 22 frame.admissible_D
      (by omega) (by omega)
    simpa only [Nat.reduceAdd] using h
  have d22 := folded_emission_no_overflow D V 22 (by omega)
    frame.admissible_D.2.2.2.1 frame.mode_D
  rw [frame.map_DR 22 (by omega),hDl22,show V-1-22=V-23 by omega] at d22
  have d23 := folded_emission_no_overflow D V 23 (by omega)
    frame.admissible_D.2.2.2.1 frame.mode_D
  rw [frame.map_DR 23 (by omega),hDl23,show V-1-23=V-24 by omega] at d23
  have rBack23 := carry_bounded R V frame.admissible_R.2.2.1 (V-23) (by omega)
  have rBack24 := carry_bounded R V frame.admissible_R.2.2.1 (V-24) (by omega)
  have rReverse22 := (folded_carry_transition R V 22 (by omega) frame.admissible_R.2.2.2.1).2
  rw [show V-1-22=V-23 by omega] at rReverse22
  have rReverse23 := (folded_carry_transition R V 23 (by omega) frame.admissible_R.2.2.2.1).2
  rw [show V-1-23=V-24 by omega] at rReverse23
  have hRl22 : carry R 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) R V 21 frame.admissible_R
      (by omega) (by rw [hR 21 (by decide) (by decide)]; decide)
    simpa only [Nat.reduceAdd] using h
  have rForward23 : carry R 23=(R 22+carry R 22)/10 := rfl
  have r22 := (eThreeSevenFolded% growing_emission) R V 22 frame.admissible_R
    (by omega) (by decide) frame.mode_R
  rw [frame.map_RS 22 (by have hw := frame.width_RS; omega),hRl22] at r22
  simp only [Nat.reduceSub,hR 21 (by decide) (by decide),SevenColumn.lowDigit] at r22
  have r23 := (eThreeSevenFolded% growing_emission) R V 23 frame.admissible_R
    (by omega) (by decide) frame.mode_R
  rw [frame.map_RS 23 (by have hw := frame.width_RS; omega)] at r23
  simp only [Nat.reduceSub,SevenColumn.lowDigit] at r23
  have toS : ∀ x, R 22=x → 3≤x → x≤7 → R 23≤9 →
      S 22=x+9 ∧ S 23=R 23+x+carry R (V-23) := by
    intro x hx hxlo hxhi hy
    have hrr22 : carry R (V-22)=0 := by rw [hx] at rReverse22; omega
    have hrl23 : carry R 23=0 := by rw [hx,hRl22] at rForward23; omega
    have he22 := r22
    have he23 := r23
    rw [hx,hrr22] at he22
    rw [hx,hrl23] at he23
    constructor <;> omega
  have rightRows :
      (S 22=14 ∧ 6≤S 23 ∧ S 23≤7) ∨
      (S 22=12 ∧ 12≤S 23 ∧ S 23≤13) ∨
      (S 22=13 ∧ S 23=4) ∨ (S 22=16 ∧ 10≤S 23 ∧ S 23≤11) := by
    by_cases hc0 : carry C (V-24)=0
    · have hb22 : B 22=15 := by omega
      have hb23 : B 23=9 := by omega
      by_cases hb0 : carry B (V-24)=0
      · have hbr23 : carry B (V-23)=0 := by omega
        have hd22 : D 22=11 := by omega
        have hd23 : D 23=9 := by omega
        by_cases hd0 : carry D (V-24)=0
        · have hdr23 : carry D (V-23)=0 := by omega
          have hr22 : R 22=3 := by omega
          have hr23 : R 23=9 := by omega
          have hs := toS 3 hr22 (by decide) (by decide) (by omega)
          exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
        have hd1 : carry D (V-24)=1 := by omega
        have hdr23 : carry D (V-23)=1 := by omega
        have hr22 : R 22=4 := by omega
        have hr23 : R 23=0 := by omega
        have hrr23 : carry R (V-23)=0 := by omega
        have hs := toS 4 hr22 (by decide) (by decide) (by omega)
        exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
      have hb1 : carry B (V-24)=1 := by omega
      have hbr23 : carry B (V-23)=1 := by omega
      have hd22 : D 22=12 := by omega
      have hd23 : D 23=0 := by omega
      have hdr23 : carry D (V-23)=0 := by omega
      have hr22 : R 22=5 := by omega
      have hr23 : 1≤R 23 ∧ R 23≤2 := by omega
      have hrr23 : carry R (V-23)=0 := by omega
      have hs := toS 5 hr22 (by decide) (by decide) (by omega)
      exact Or.inl ⟨by omega,by omega,by omega⟩
    have hc1 : carry C (V-24)=1 := by omega
    have hc24 : C 24=9 := by omega
    have hc25 : carry C (V-25)=1 := by omega
    have hb22 : B 22=16 := by omega
    have hb23 : B 23=0 := by omega
    have hb24 : B 24=0 := by omega
    have hbr24 : carry B (V-24)=0 := by omega
    have hbr23 : carry B (V-23)=0 := by omega
    have hd22 : D 22=13 := by omega
    have hd23 : D 23=1 := by omega
    have hdr23 : carry D (V-23)=0 := by omega
    have hr22 : R 22=7 := by omega
    have hr23 : 3≤R 23 ∧ R 23≤4 := by omega
    have hrr23 : carry R (V-23)=0 := by omega
    have hs := toS 7 hr22 (by decide) (by decide) (by omega)
    exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega⟩))
  have hR0 : R 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) frame.prefix_R
  have hR1 : carry R 1=0 := by
    change (R 0+0)/10=0
    rw [hR0]
    all_goals decide +kernel
  have hS0 : S 0=10 := by
    have he := next_column_overflow_outer R V frame.admissible_R.1 frame.mode_R
    rw [frame.map_RS 0 (by have hw := frame.width_RS; omega),hR1,hR0] at he
    omega
  refine ⟨hS0,?_,?_,?_,?_,rightRows⟩
  · have hR3 : R 3=16 := congrArg (fun xs : List Nat => xs.getD 3 0) frame.prefix_R
    have hR4 : R 4=4 := congrArg (fun xs : List Nat => xs.getD 4 0) frame.prefix_R
    have he := ordinary_adjacent_emission R V 3 frame.admissible_R frame.mode_R
      (by omega) (by rw [hR3]; decide)
      (by simpa only [Nat.reduceAdd,hR4] using (show (4:Nat)≠9 by decide))
    rw [frame.map_RS (3+1) (by have hw := frame.width_RS; omega)] at he
    simpa only [Nat.reduceAdd,hR3,hR4,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  · have he := ordinary_adjacent_emission R V 11 frame.admissible_R frame.mode_R
      (by omega) (by rw [hR11]; decide)
      (by simpa only [Nat.reduceAdd,hR12] using (show (15:Nat)≠9 by decide))
    rw [frame.map_RS (11+1) (by have hw := frame.width_RS; omega)] at he
    simpa only [Nat.reduceAdd,hR11,hR12,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  · have hright : R (12+1)≠9 := by
      simpa only [Nat.reduceAdd,hR 13 (by decide) (by decide)]
        using (show (18:Nat)≠9 by decide)
    have he := ordinary_adjacent_emission R V 12 frame.admissible_R frame.mode_R
      (by omega) (by rw [hR12]; decide) hright
    rw [frame.map_RS (12+1) (by have hw := frame.width_RS; omega)] at he
    simpa only [Nat.reduceAdd,hR12,hR 13 (by decide) (by decide),
      digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  · intro i hi hi36
    have hindex : (i-1)+1=i := by omega
    have hprev : R (i-1)=18 := hR (i-1) (by omega) (by omega)
    have hhere : R i=18 := hR i (by omega) hi36
    have he := ordinary_adjacent_emission R V (i-1) frame.admissible_R frame.mode_R
      (by omega) (by rw [hprev]; decide)
      (by rw [hindex,hhere]; decide)
    rw [hindex,frame.map_RS i (by have hw := frame.width_RS; omega),
      hprev,hhere] at he
    simpa only [digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] using he

#print axioms CapActualOriginalSeventeenNineSeed.seventeen_nine_nonhigh_same_successor

end CapActualOriginalSeventeenNineSeed
