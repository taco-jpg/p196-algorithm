import Lean
import P196.CapActualFirstHitNineRunTwentyTwoEightZeroExclusion

/-!
Connected exclusion of the SAME original k22/E22=8/E23=3 arm.
The scalar rows and the right buffer at 14 followed by a high cell are new.
The retained twelve-step mode profile and symbolic pair joins reuse the
accepted original-contact proof's exact construction; no new generic
transport or scalar credit is claimed for those unchanged portions.
The complete prior original and FirstP records remain literal first conjuncts.
Only the same selected E23=3 case is removed. No other contact is excluded.
No source invocation, native evaluation, or acceptance is claimed.
-/
namespace CapActualFirstHitNineRunTwentyTwoEightThreeExclusion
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

macro "eightZeroPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyTwoEightZeroExclusion
    (`CapActualFirstHitNineRunTwentyTwoEightZeroExclusion ++ n.getId)))

private theorem thirteen_three_ports
    (h g f a b c d : Nat)
    (_hh : h<19) (_hg : g<19) (_hf : f<19)
    (_ha : a<2) (_hb : b<2) (_hc : c<2) (_hd : d<2)
    (rh : SevenColumn.carry h b=0)
    (rg : SevenColumn.carry g c=1)
    (rf : SevenColumn.carry f d=1)
    (ih : h=SevenColumn.lowDigit 13 1+SevenColumn.lowDigit 13 a)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g c)
    (fe : 3=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f d) :
    h=7 ∧ g=15 ∧ f=11 ∧ a=0 ∧ b=1 ∧ c=0 ∧ d=1 := by
  have hf11 : f=11 ∧ d=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at rf fe
    omega
  obtain ⟨rfl,rfl⟩ := hf11
  have hg15 : g=15 ∧ c=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at rg gf
    omega
  obtain ⟨rfl,rfl⟩ := hg15
  have hh7 : h=7 ∧ b=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at rh hg
    omega
  obtain ⟨rfl,rfl⟩ := hh7
  have ha0 : a=0 := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at ih
    omega
  exact ⟨rfl,rfl,rfl,ha0,rfl,rfl,rfl⟩

private theorem three_next_row
    (i h g f e a b c d : Nat)
    (hi : 8≤i) (_hi : i<19) (_hh : h<19) (_hg : g<19) (_hf : f<19)
    (_ha : a<2) (_hb : b<2) (_hc : c<2) (_hd : d<2)
    (ri : SevenColumn.carry i a=0)
    (rh : SevenColumn.carry h b=1)
    (rg : SevenColumn.carry g c=0)
    (rf : SevenColumn.carry f d=1)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i a)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g c)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f d) :
    i=9 ∧ h=9 ∧ g=9 ∧ f=9 ∧ e=0 ∧ a=0 ∧ b=1 ∧ c=0 ∧ d=1 := by
  have hh14 : h≤14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at rh rg hg
    omega
  have hi9 : i=9 ∧ a=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at ri ih
    omega
  obtain ⟨rfl,rfl⟩ := hi9
  have hh9 : h=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using ih
  obtain rfl := hh9
  have hb1 : b=1 := by
    simp only [SevenColumn.carry] at rh
    omega
  obtain rfl := hb1
  have hg9 : g=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hg
  obtain rfl := hg9
  have hc0 : c=0 := by
    simp only [SevenColumn.carry] at rg
    omega
  obtain rfl := hc0
  have hf9 : f=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using gf
  obtain rfl := hf9
  have hd1 : d=1 := by
    simp only [SevenColumn.carry] at rf
    omega
  obtain rfl := hd1
  have he0 : e=0 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using fe
  exact ⟨rfl,rfl,rfl,rfl,he0,rfl,rfl,rfl,rfl⟩

private theorem fourteen_next_buffer_three_steps
    (q : Nat → Nat) (L b : Nat) (ha : Admissible L q)
    (hb : 3≤b) (hL : b+2<L) (hhead : q 0=1)
    (hleft : 10≤q (b-2)) (hbefore : q (b-1)=18) (hhere : q b=18)
    (hright : q (b+1)=14) (hrightnext : 10≤q (b+2)) :
    (iterPairs q L 3).1=L ∧ 17≤(iterPairs q L 3).2 b := by
  have hmode0 : carry q L=0 := outer_small_no_overflow q L ha (by omega)
  have hw0 : nextWidth q L=L := by simp only [nextWidth,hmode0,if_pos]
  let q1 := nextColumns q L
  have ha1 : Admissible L q1 := by
    have h := admissible_next q L ha
    rw [hw0] at h
    exact h
  have hhead1 : q1 0≤3 :=
    (fortyExitPrior% nongrowing_small_head) q L 1 ha hmode0 (by omega) (by decide)
  have hmode1 : carry q1 L=0 := outer_small_no_overflow q1 L ha1 (by omega)
  have hw1 : nextWidth q1 L=L := by simp only [nextWidth,hmode1,if_pos]
  let q2 := nextColumns q1 L
  have ha2 : Admissible L q2 := by
    have h := admissible_next q1 L ha1
    rw [hw1] at h
    exact h
  have hhead2 : q2 0≤7 :=
    (fortyExitPrior% nongrowing_small_head) q1 L 3 ha1 hmode1 hhead1 (by decide)
  have hmode2 : carry q2 L=0 := outer_small_no_overflow q2 L ha2 (by omega)
  have hw2 : nextWidth q2 L=L := by simp only [nextWidth,hmode2,if_pos]
  let q3 := nextColumns q2 L
  have hbefore1 : q1 (b-1)=18 := by
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L (b-1) ha hmode0
      (by omega) (by omega)
    · simpa only [Nat.sub_sub,Nat.reduceAdd] using hleft
    · exact hbefore
    · simpa only [show b-1+1=b by omega] using (show 10≤q b by omega)
  have hhere1 : q1 b=18 := by
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L b ha hmode0
      (by omega) (by omega)
    · rw [hbefore]
      decide
    · exact hhere
    · omega
  have hright1 : q1 (b+1)=10 := by
    have hl := (fortyExitPrior% high_forward_carry) q L b ha
      (by omega) (by omega)
    have hr := (thirtyFourPrior% reverse_high_cell) q L (b+2) ha
      (by omega) hrightnext
    have he := folded_emission_no_overflow q L (b+1) (by omega)
      ha.2.2.2.1 hmode0
    change q1 (b+1)=(q (b+1)+carry q (b+1))%10+
      (q (b+1)+carry q (L-1-(b+1)))%10 at he
    rw [show L-1-(b+1)=L-(b+2) by omega,hright,hl,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hhere2 : q2 b=18 := by
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L b ha1 hmode1
      (by omega) (by omega)
    · rw [hbefore1]
      decide
    · exact hhere1
    · omega
  have hbefore2 : 17≤q2 (b-1) := by
    have hl := carry_bounded q1 L ha1.2.2.1 (b-1) (by omega)
    have hr : carry q1 (L-b)=1 :=
      (thirtyFourPrior% reverse_high_cell) q1 L b ha1 (by omega) (by omega)
    have he := folded_emission_no_overflow q1 L (b-1) (by omega)
      ha1.2.2.2.1 hmode1
    have hind : L-1-(b-1)=L-b := by omega
    change q2 (b-1)=(q1 (b-1)+carry q1 (b-1))%10+
      (q1 (b-1)+carry q1 (L-1-(b-1)))%10 at he
    rw [hind,hbefore1,hr] at he
    have hm : (18+carry q1 (b-1))%10=8+carry q1 (b-1) := by omega
    rw [hm] at he
    simp only [Nat.reduceAdd,Nat.reduceMod] at he
    omega
  have hhere3 : 17≤q3 b := by
    have h := (twentyFourPrior% nongrowing_high_lower) q2 L b ha2 hmode2
      (by omega) (by omega) (by omega) (by omega)
    change 2*q2 b≤q3 b+19 at h
    rw [hhere2] at h
    omega
  have hi1 : iterPairs q L 1=(L,q1) := by
    change (nextWidth q L,nextColumns q L)=(L,q1)
    rw [hw0]
  have hi2 : iterPairs q L 2=(L,q2) := by
    change (nextWidth (iterPairs q L 1).2 (iterPairs q L 1).1,
      nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1)=(L,q2)
    rw [hi1]
    change (nextWidth q1 L,q2)=(L,q2)
    rw [hw1]
  have hi3 : iterPairs q L 3=(L,q3) := by
    change (nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1,
      nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)=(L,q3)
    rw [hi2]
    change (nextWidth q2 L,q3)=(L,q3)
    rw [hw2]
  rw [hi3]
  exact ⟨rfl,hhere3⟩

private theorem twelve_step_fourteen_six_buffer
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 26<L)
    (h0 : q 0=10) (h1 : q 1=4) (h2 : q 2=14) (h3 : q 3=16)
    (h4 : q 4=11) (h12 : q 12=13) (h13 : q 13=15)
    (hblock : ∀ j, 14≤j → j≤21 → q j=18)
    (h22 : q 22=14) (h23lo : 6≤q 23) (h23hi : q 23≤7) :
    (iterPairs q L 12).1=L+3 ∧
    17≤(iterPairs q L 12).2 18 ∧
    (iterPairs q L 12).2 19=18 ∧
    11≤(iterPairs q L 12).2 20 := by
  have iterAdd : ∀ (u : Nat → Nat) (N a b : Nat),
      iterPairs (iterPairs u N a).2 (iterPairs u N a).1 b =
        iterPairs u N (a+b) := by
    intro u N a b
    induction b with
    | zero => simp [iterPairs]
    | succ b ih =>
        have h := congrArg
          (fun p : Nat × (Nat → Nat) => (nextWidth p.2 p.1, nextColumns p.2 p.1)) ih
        simpa only [iterPairs, Nat.add_assoc] using h
  let K := L+1
  let F := nextColumns q L
  have hmode : carry q L=1 :=
    OverflowNormalizationNine.outer_large_overflow q L ha (by omega)
  have hw : nextWidth q L=K := by
    simp only [nextWidth,hmode,if_neg (show (1:Nat)≠0 by decide),K]
  have hfa : Admissible K F := by
    have h := admissible_next q L ha
    rw [hw] at h
    exact h
  have hc1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [h0]
    all_goals decide +kernel
  have hF0 : F 0=1 := by
    have h := next_column_overflow_outer q L ha.1 hmode
    rw [hc1,h0] at h
    change F 0+10*1=10+1 at h
    omega
  have hF1 : F 1=5 := by
    have h := ordinary_adjacent_emission q L 0 ha hmode
      (by omega) (by rw [h0]; decide)
      (by simpa only [Nat.reduceAdd,h1] using (show (4:Nat)≠9 by decide))
    simpa only [F,Nat.reduceAdd,h0,h1,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hF2 : F 2=9 := by
    have h := ordinary_adjacent_emission q L 1 ha hmode
      (by omega) (by rw [h1]; decide)
      (by simpa only [Nat.reduceAdd,h2] using (show (14:Nat)≠9 by decide))
    simpa only [F,Nat.reduceAdd,h1,h2,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hF3 : F 3=12 := by
    have h := ordinary_adjacent_emission q L 2 ha hmode
      (by omega) (by rw [h2]; decide)
      (by simpa only [Nat.reduceAdd,h3] using (show (16:Nat)≠9 by decide))
    simpa only [F,Nat.reduceAdd,h2,h3,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hF4 : F 4=9 := by
    have h := ordinary_adjacent_emission q L 3 ha hmode
      (by omega) (by rw [h3]; decide)
      (by simpa only [Nat.reduceAdd,h4] using (show (11:Nat)≠9 by decide))
    simpa only [F,Nat.reduceAdd,h3,h4,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hF13 : F 13=10 := by
    have h := ordinary_adjacent_emission q L 12 ha hmode
      (by omega) (by rw [h12]; decide)
      (by simpa only [Nat.reduceAdd,h13] using (show (15:Nat)≠9 by decide))
    simpa only [F,Nat.reduceAdd,h12,h13,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hF14 : F 14=15 := by
    have h14 : q 14=18 := hblock 14 (by decide) (by decide)
    have h := ordinary_adjacent_emission q L 13 ha hmode
      (by omega) (by rw [h13]; decide)
      (by simpa only [Nat.reduceAdd,h14] using (show (18:Nat)≠9 by decide))
    simpa only [F,Nat.reduceAdd,h13,h14,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hFblock : ∀ j, 15≤j → j≤21 → F j=18 := by
    have h := (topExitWidthPrior% eighteen_iter_width_interval) q L 14 21 1 ha
      (by omega) hblock
    simp only [iterPairs,hw] at h
    intro j hj hitop
    exact h.2 j (by omega) (by dsimp [K]; omega)
  have hF22 : F 22=14 := by
    have h21 : q 21=18 := hblock 21 (by decide) (by decide)
    have he := ordinary_adjacent_emission q L 21 ha hmode
      (by omega) (by rw [h21]; decide)
      (by simpa only [Nat.reduceAdd,h22] using (show (14:Nat)≠9 by decide))
    change F 22=digitWeight (q 21)+digitWeight (q 22) at he
    rw [h21,h22] at he
    simpa only [digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] using he
  have hF23 : 11≤F 23 := by
    have he := ordinary_adjacent_emission q L 22 ha hmode
      (by omega) (by rw [h22]; decide)
      (by simpa only [Nat.reduceAdd] using (show q 23≠9 by omega))
    change F 23=digitWeight (q 22)+digitWeight (q 23) at he
    rw [h22] at he
    simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] at he
    omega
  let Z := (iterPairs F K 3).2
  obtain ⟨hZW,hZ14,hZ15,hZblock,_hZweak⟩ :=
    (twentyTwoModePrior% first_short_boundary) F K hfa (by dsimp [K]; omega)
      hF0 hF13 hF14 hFblock
  have hza : Admissible K Z := by
    have h := iterPairs_admissible F K 3 hfa
    rw [hZW] at h
    exact h
  have hZ0 : Z 0=10 :=
    ((thirtyFourPrior% three_nongrowing_front) F K hfa (by dsimp [K]; omega)
      hF0 hF1 hF2 hF3).2
  have hZ1 : Z 1=5 :=
    ((twentySixPrior% three_nongrowing_second) F K hfa (by dsimp [K]; omega)
      hF0 hF1 hF2 hF3 hF4).2
  have hZ21 : 17≤Z 21 := by
    have he := fourteen_next_buffer_three_steps F K 21 hfa (by decide)
      (by dsimp [K]; omega) hF0
      (by simp only [Nat.reduceSub]; rw [hFblock 19 (by decide) (by decide)]; decide)
      (by simpa only [Nat.reduceSub] using hFblock 20 (by decide) (by decide))
      (hFblock 21 (by decide) (by decide))
      (by simpa only [Nat.reduceAdd] using hF22)
      (by simpa only [Nat.reduceAdd] using (show 10≤F 23 by omega))
    exact he.2
  have hFiter : iterPairs q L 1=(K,F) := by
    change (nextWidth q L,F)=(K,F)
    rw [hw]
  have hZiter : iterPairs F K 3=(K,Z) := by
    apply Prod.ext
    · exact hZW
    · rfl
  have hfour : iterPairs q L 4=(K,Z) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hFiter
    exact (iterAdd q L 1 3).symm.trans (h.trans hZiter)
  change Z 14=11 at hZ14
  change Z 15=17 at hZ15
  change (∀ j, 16≤j → j≤20 → Z j=18) at hZblock
  let J := K+1
  let Y := nextColumns Z K
  have hmodeZ : carry Z K=1 :=
    OverflowNormalizationNine.outer_large_overflow Z K hza (by omega)
  have hwZ : nextWidth Z K=J := by
    simp only [nextWidth,hmodeZ,if_neg (show (1:Nat)≠0 by decide),J]
  have hya : Admissible J Y := by
    have h := admissible_next Z K hza
    rw [hwZ] at h
    exact h
  have hcZ1 : carry Z 1=1 := by
    change (Z 0+0)/10=1
    rw [hZ0]
    all_goals decide +kernel
  have hY0 : Y 0=1 := by
    have h := next_column_overflow_outer Z K hza.1 hmodeZ
    rw [hcZ1,hZ0] at h
    change Y 0+10*1=10+1 at h
    omega
  have hY1 : Y 1=6 := by
    have h := ordinary_adjacent_emission Z K 0 hza hmodeZ
      (by dsimp [K]; omega) (by rw [hZ0]; decide)
      (by simpa only [Nat.reduceAdd,hZ1] using (show (5:Nat)≠9 by decide))
    simpa only [Y,Nat.reduceAdd,hZ0,hZ1,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hY15 : Y 15=10 := by
    have h := ordinary_adjacent_emission Z K 14 hza hmodeZ
      (by dsimp [K]; omega) (by rw [hZ14]; decide)
      (by simpa only [Nat.reduceAdd,hZ15] using (show (17:Nat)≠9 by decide))
    simpa only [Y,Nat.reduceAdd,hZ14,hZ15,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hY16 : Y 16=17 := by
    have hZ16 : Z 16=18 := hZblock 16 (by decide) (by decide)
    have h := ordinary_adjacent_emission Z K 15 hza hmodeZ
      (by dsimp [K]; omega) (by rw [hZ15]; decide)
      (by simpa only [Nat.reduceAdd,hZ16] using (show (18:Nat)≠9 by decide))
    simpa only [Y,Nat.reduceAdd,hZ15,hZ16,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hYblock : ∀ j, 17≤j → j≤20 → Y j=18 := by
    have h := (topExitWidthPrior% eighteen_iter_width_interval) Z K 16 20 1 hza
      (by dsimp [K]; omega) hZblock
    simp only [iterPairs,hwZ] at h
    intro j hj hitop
    exact h.2 j (by omega) (by dsimp [J]; omega)
  have hY21 : 17≤Y 21 := by
    have hZ20 : Z 20=18 := hZblock 20 (by decide) (by decide)
    have h := ordinary_adjacent_emission Z K 20 hza hmodeZ
      (by dsimp [K]; omega) (by rw [hZ20]; decide)
      (by simpa only [Nat.reduceAdd] using (show Z 21≠9 by omega))
    have hb := hza.2.2.1 21 (by dsimp [K]; omega)
    change Y 21=digitWeight (Z 20)+digitWeight (Z 21) at h
    rw [hZ20] at h
    simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at h
    omega
  let X := (iterPairs Y J 3).2
  obtain ⟨hXW,hX16,hXblock,_hXweak⟩ :=
    (twentyTwoModePrior% second_short_boundary) Y J hya
      (by dsimp [J,K]; omega) hY0 hY15 hY16 hYblock (by omega)
  change X 16=7 at hX16
  change (∀ j, 17≤j → j≤19 → X j=18) at hXblock
  have hxa : Admissible J X := by
    have h := iterPairs_admissible Y J 3 hya
    rw [hXW] at h
    exact h
  have hX0 : X 0=10 :=
    ((twentySixPrior% one_six_three_head) Y J hya
      (by dsimp [J,K]; omega) hY0 hY1).2
  have hX20 : X 20=18 := by
    have h := (twentyTwoLowPrior% three_nongrowing_right_edge) Y J 20 hya (by decide)
      (by dsimp [J,K]; omega) hY0
      (by simp only [Nat.reduceSub]; rw [hYblock 18 (by decide) (by decide)]; decide)
      (by simpa only [Nat.reduceSub] using hYblock 19 (by decide) (by decide))
      (hYblock 20 (by decide) (by decide)) (by simpa only [Nat.reduceAdd] using (show 15≤Y 21 by omega))
    exact h.2.2.1 (by simpa only [Nat.reduceAdd] using hY21)
  have hYiter : iterPairs Z K 1=(J,Y) := by
    change (nextWidth Z K,Y)=(J,Y)
    rw [hwZ]
  have hfive : iterPairs q L 5=(J,Y) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 1) hfour
    exact (iterAdd q L 4 1).symm.trans (h.trans hYiter)
  have hXiter : iterPairs Y J 3=(J,X) := by
    apply Prod.ext
    · exact hXW
    · rfl
  have height : iterPairs q L 8=(J,X) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hfive
    exact (iterAdd q L 5 3).symm.trans (h.trans hXiter)
  let O := J+1
  let T := nextColumns X J
  have hmodeX : carry X J=1 :=
    OverflowNormalizationNine.outer_large_overflow X J hxa (by omega)
  have hwX : nextWidth X J=O := by
    simp only [nextWidth,hmodeX,if_neg (show (1:Nat)≠0 by decide),O]
  have hta : Admissible O T := by
    have h := admissible_next X J hxa
    rw [hwX] at h
    exact h
  have hcX1 : carry X 1=1 := by
    change (X 0+0)/10=1
    rw [hX0]
    all_goals decide +kernel
  have hT0 : T 0=1 := by
    have h := next_column_overflow_outer X J hxa.1 hmodeX
    rw [hcX1,hX0] at h
    change T 0+10*1=10+1 at h
    omega
  have hT17 : T 17=16 := by
    have hX17 : X 17=18 := hXblock 17 (by decide) (by decide)
    have h := ordinary_adjacent_emission X J 16 hxa hmodeX
      (by dsimp [J,K]; omega) (by rw [hX16]; decide)
      (by simpa only [Nat.reduceAdd,hX17] using (show (18:Nat)≠9 by decide))
    simpa only [T,Nat.reduceAdd,hX16,hX17,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hXlong : ∀ j, 17≤j → j≤20 → X j=18 := by
    intro j hj hitop
    by_cases heq : j=20
    · simpa only [heq] using hX20
    · exact hXblock j hj (by omega)
  have hTblock : ∀ j, 18≤j → j≤20 → T j=18 := by
    have h := (topExitWidthPrior% eighteen_iter_width_interval) X J 17 20 1 hxa
      (by dsimp [J,K]; omega) hXlong
    simp only [iterPairs,hwX] at h
    intro j hj hitop
    exact h.2 j (by omega) (by dsimp [O]; omega)
  let U := (iterPairs T O 3).2
  obtain ⟨hUW,hU18,_hU19weak⟩ :=
    (twentyTwoModePrior% last_short_boundary) T O hta
      (by dsimp [O,J,K]; omega) hT0 hT17
      (fun j hj hitop => hTblock j hj (by omega))
      (by rw [hTblock 20 (by decide) (by decide)]; decide)
  have hstrong := (twentyTwoLowPrior% three_nongrowing_right_edge) T O 19 hta (by decide)
    (by dsimp [O,J,K]; omega) hT0
    (by simpa only [Nat.reduceSub,hT17] using (show (10:Nat)≤16 by decide))
    (by simpa only [Nat.reduceSub] using hTblock 18 (by decide) (by decide))
    (hTblock 19 (by decide) (by decide))
    (by simpa only [Nat.reduceAdd] using (show 15≤T 20 by rw [hTblock 20 (by decide) (by decide)]; decide))
  have hU19 : U 19=18 :=
    hstrong.2.2.1 (by simpa only [Nat.reduceAdd] using (show 17≤T 20 by rw [hTblock 20 (by decide) (by decide)]; decide))
  have hU20 : 11≤U 20 :=
    hstrong.2.2.2 (by simpa only [Nat.reduceAdd] using hTblock 20 (by decide) (by decide))
  have hTiter : iterPairs X J 1=(O,T) := by
    change (nextWidth X J,T)=(O,T)
    rw [hwX]
  have hnine : iterPairs q L 9=(O,T) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 1) height
    exact (iterAdd q L 8 1).symm.trans (h.trans hTiter)
  have hUiter : iterPairs T O 3=(O,U) := by
    apply Prod.ext
    · exact hUW
    · rfl
  have htwelve : iterPairs q L 12=(O,U) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hnine
    exact (iterAdd q L 9 3).symm.trans (h.trans hUiter)
  rw [htwelve]
  exact ⟨by dsimp [O,J,K],hU18,hU19,hU20⟩
private theorem eight_three_contact_buffer
    (E A P C : Nat → Nat) (L N M V : Nat)
    (haE : Admissible L E) (haA : Admissible N A) (haP : Admissible M P)
    (hEA : L+1=N) (hAP : N+1=M) (hPC : M+1=V)
    (hmE : carry E L=1) (hmA : carry A N=1) (hmP : carry P M=1)
    (mapEA : ∀ j, j<N → nextColumns E L j=A j)
    (mapAP : ∀ j, j<M → nextColumns A N j=P j)
    (mapPC : ∀ j, j<V → nextColumns P M j=C j)
    (hL : 24<L) (hA12 : A 12=18) (hP12 : P 12=18) (hC12 : C 12=18)
    (hback : carry E (L-22)=0)
    (h9 : ∀ j, 12≤j → j<22 → E j=9)
    (hE22 : E 22=8) (hE23 : E 23=3) (hE24 : E 24=0) :
    (∀ j, 12≤j → j<22 → C j=18) ∧ C 22=17 ∧ C 23=9 ∧ C 24=6 := by
  have hA := (topExitLengthPrior% nine_interval_to_eighteen) E A L N 22
    haE hEA hmE mapEA (by decide) (by omega) hA12 hback h9
  have hP := (topExitLengthPrior% growing_eighteen_interval) A P N M 22
    haA hAP hmA mapAP (by omega) hP12 hA
  have hC := (topExitLengthPrior% growing_eighteen_interval) P C M V 22
    haP hPC hmP mapPC (by omega) hC12 hP
  have hl21 : carry E 21=0 := by
    have hb := carry_bounded E L haE.2.2.1 21 (by omega)
    have he := folded_emission_overflow E L 21 (by omega) hmE
    rw [mapEA 21 (by omega),hA 21 (by decide) (by decide),
      h9 21 (by decide) (by decide)] at he
    have hdigit : extended E L (L-21)≤9 := by
      rw [extended,if_pos (by omega),output]
      have hm := Nat.mod_lt (E (L-21)+carry E (L-21)) (by decide : 0<10)
      omega
    by_cases hz : carry E 21=0
    · exact hz
    have hone : carry E 21=1 := by omega
    rw [hone] at he
    simp only [Nat.reduceAdd,Nat.reduceMod] at he
    omega
  have hl22 : carry E 22=0 := by
    change (E 21+carry E 21)/10=0
    rw [h9 21 (by decide) (by decide),hl21]
    all_goals decide +kernel
  have hmirror := haE.2.2.2.1 21 (by omega)
  rw [show L-1-21=L-22 by omega] at hmirror
  have hA22 : A 22=17 := by
    have he := folded_emission_overflow E L 22 (by omega) hmE
    rw [mapEA 22 (by omega),hl22,hE22,extended,if_pos (by omega),output,
      hback,← hmirror,h9 21 (by decide) (by decide)] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hP22 : P 22=17 := by
    have he := ordinary_adjacent_emission A N 21 haA hmA
      (by omega) (by rw [hA 21 (by decide) (by decide)]; decide)
      (by simpa only [Nat.reduceAdd,hA22] using (show (17:Nat)≠9 by decide))
    rw [mapAP (21+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hA 21 (by decide) (by decide),hA22,
      digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hC22 : C 22=17 := by
    have he := ordinary_adjacent_emission P M 21 haP hmP
      (by omega) (by rw [hP 21 (by decide) (by decide)]; decide)
      (by simpa only [Nat.reduceAdd,hP22] using (show (17:Nat)≠9 by decide))
    rw [mapPC (21+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hP 21 (by decide) (by decide),hP22,
      digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hA23 : A 23=11 := by
    have he := ordinary_adjacent_emission E L 22 haE hmE
      (by omega) (by rw [hE22]; decide)
      (by simpa only [Nat.reduceAdd,hE23] using (show (3:Nat)≠9 by decide))
    rw [mapEA (22+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hE22,hE23,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hA24 : A 24=3 := by
    have he := ordinary_adjacent_emission E L 23 haE hmE
      hL (by rw [hE23]; decide)
      (by simpa only [Nat.reduceAdd,hE24] using (show (0:Nat)≠9 by decide))
    rw [mapEA (23+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hE23,hE24,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hP23 : P 23=10 := by
    have he := ordinary_adjacent_emission A N 22 haA hmA
      (by omega) (by rw [hA22]; decide)
      (by simpa only [Nat.reduceAdd,hA23] using (show (11:Nat)≠9 by decide))
    rw [mapAP (22+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hA22,hA23,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hP24 : P 24=5 := by
    have he := ordinary_adjacent_emission A N 23 haA hmA
      (by omega) (by rw [hA23]; decide)
      (by simpa only [Nat.reduceAdd,hA24] using (show (3:Nat)≠9 by decide))
    rw [mapAP (23+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hA23,hA24,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hC23 : C 23=9 := by
    have he := ordinary_adjacent_emission P M 22 haP hmP
      (by omega) (by rw [hP22]; decide)
      (by simpa only [Nat.reduceAdd,hP23] using (show (10:Nat)≠9 by decide))
    rw [mapPC (22+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hP22,hP23,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hC24 : C 24=6 := by
    have he := ordinary_adjacent_emission P M 23 haP hmP
      (by omega) (by rw [hP23]; decide)
      (by simpa only [Nat.reduceAdd,hP24] using (show (5:Nat)≠9 by decide))
    rw [mapPC (23+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hP23,hP24,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  exact ⟨hC,hC22,hC23,hC24⟩

private theorem seventeen_nine_six_same_successor
    (V W : Nat) (C B D R S : Nat → Nat)
    (frame : OriginalJZeroSuccessorFrame V W C B D R S)
    (hV : 25<V) (h10 : C 10=0) (h11 : C 11=10)
    (hblock : ∀ i, 12≤i → i<22 → C i=18)
    (h22 : C 22=17) (h23 : C 23=9) (h24 : C 24=6) :
    S 0=10 ∧ S 4=11 ∧ S 12=13 ∧ S 13=15 ∧
    (∀ i, 14≤i → i≤21 → S i=18) ∧ S 22=14 ∧ 6≤S 23 ∧ S 23≤7 := by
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
  have hCr24 : carry C (V-24)=0 := by
    have he := (folded_carry_transition C V 24 (by omega) frame.admissible_C.2.2.2.1).2
    have hb := carry_bounded C V frame.admissible_C.2.2.1 (V-1-24) (by omega)
    rw [h24] at he
    omega
  have hCr23 : carry C (V-23)=0 := by
    have he := (folded_carry_transition C V 23 (by omega) frame.admissible_C.2.2.2.1).2
    rw [show V-1-23=V-24 by omega,h23,hCr24] at he
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using he
  have hB22 : B 22=15 := by
    have he := folded_emission_no_overflow C V 22 (by omega)
      frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 22 (by omega),h22,hCl22,
      show V-1-22=V-23 by omega,hCr23] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hCl23 : carry C 23=1 := by
    have hl := (fortyExitPrior% high_forward_carry) C V 22 frame.admissible_C
      (by omega) (by rw [h22]; decide)
    simpa only [Nat.reduceAdd] using hl
  have hB23 : B 23=9 := by
    have he := folded_emission_no_overflow C V 23 (by omega)
      frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 23 (by omega),h23,hCl23,
      show V-1-23=V-24 by omega,hCr24] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hCl24 : carry C 24=1 := by
    change (C 23+carry C 23)/10=1
    rw [h23,hCl23]
    all_goals decide +kernel
  have hB24 : 13≤B 24 ∧ B 24≤14 := by
    have hr := carry_bounded C V frame.admissible_C.2.2.1 (V-1-24) (by omega)
    have he := folded_emission_no_overflow C V 24 (by omega)
      frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 24 (by omega),h24,hCl24] at he
    constructor <;> omega
  have hBr24 : carry B (V-24)=1 :=
    (thirtyFourPrior% reverse_high_cell) B V 24 frame.admissible_B
      (by omega) (by omega)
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
        simpa only [Nat.reduceAdd,hB22] using (show (10:Nat)≤15 by decide)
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
  have hD22 : D 22=12 := by
    have hl := (fortyExitPrior% high_forward_carry) B V 21 frame.admissible_B
      (by omega) (by rw [hB 21 (by decide) (by decide)]; decide)
    have hr := (folded_carry_transition B V 23 (by omega) frame.admissible_B.2.2.2.1).2
    rw [show V-1-23=V-24 by omega,hB23,hBr24] at hr
    have hr1 : carry B (V-23)=1 := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hr
    have he := folded_emission_no_overflow B V 22 (by omega)
      frame.admissible_B.2.2.2.1 frame.mode_B
    simp only [Nat.reduceAdd] at hl
    rw [frame.map_BD 22 (by omega),hB22,hl,
      show V-1-22=V-23 by omega,hr1] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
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
  have hD23 : D 23=0 := by
    have hl := (fortyExitPrior% high_forward_carry) B V 22 frame.admissible_B
      (by omega) (by rw [hB22]; decide)
    have he := folded_emission_no_overflow B V 23 (by omega)
      frame.admissible_B.2.2.2.1 frame.mode_B
    simp only [Nat.reduceAdd] at hl
    rw [frame.map_BD 23 (by omega),hB23,hl,
      show V-1-23=V-24 by omega,hBr24] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hR22 : R 22=5 := by
    have hl := (fortyExitPrior% high_forward_carry) D V 21 frame.admissible_D
      (by omega) (by rw [hD 21 (by decide) (by decide)]; decide)
    have hr := (folded_carry_transition D V 23 (by omega) frame.admissible_D.2.2.2.1).2
    have hb := carry_bounded D V frame.admissible_D.2.2.1 (V-1-23) (by omega)
    have hr0 : carry D (V-23)=0 := by
      rw [hD23] at hr
      omega
    have he := folded_emission_no_overflow D V 22 (by omega)
      frame.admissible_D.2.2.2.1 frame.mode_D
    simp only [Nat.reduceAdd] at hl
    rw [frame.map_DR 22 (by omega),hD22,hl,
      show V-1-22=V-23 by omega,hr0] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hR23 : 1≤R 23 ∧ R 23≤2 := by
    have hl := (fortyExitPrior% high_forward_carry) D V 22 frame.admissible_D
      (by omega) (by rw [hD22]; decide)
    have hr := carry_bounded D V frame.admissible_D.2.2.1 (V-1-23) (by omega)
    have he := folded_emission_no_overflow D V 23 (by omega)
      frame.admissible_D.2.2.2.1 frame.mode_D
    simp only [Nat.reduceAdd] at hl
    rw [frame.map_DR 23 (by omega),hD23,hl] at he
    constructor <;> omega
  have hS23 : 6≤S 23 ∧ S 23≤7 := by
    have he := ordinary_adjacent_emission R V 22 frame.admissible_R frame.mode_R
      (by omega) (by rw [hR22]; decide)
      (by change R 23≠9; omega)
    rw [frame.map_RS (22+1) (by have hw := frame.width_RS; omega)] at he
    simp only [Nat.reduceAdd,hR22,digitWeight,Nat.reduceMod,Nat.reduceDiv] at he
    constructor <;> omega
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
  refine ⟨hS0,?_,?_,?_,?_,?_,hS23.1,hS23.2⟩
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
  · have he := ordinary_adjacent_emission R V 21 frame.admissible_R frame.mode_R
      (by omega) (by rw [hR 21 (by decide) (by decide)]; decide)
      (by simpa only [Nat.reduceAdd,hR22] using (show (5:Nat)≠9 by decide))
    rw [frame.map_RS (21+1) (by have hw := frame.width_RS; omega)] at he
    simpa only [Nat.reduceAdd,hR 21 (by decide) (by decide),hR22,
      digitWeight,Nat.reduceMod,Nat.reduceDiv] using he


private theorem eight_three_same_maps_next_zero
    (S L N M V v : Nat) (J I H G F E A P C : Nat → Nat)
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (haJ : Admissible S J) (hSL : S+1=L)
    (hgrow : DecimalDigits.carry J S=1)
    (hmap : ∀ m, m<L → nextColumns J S m=I m)
    (_hinside : 23<L)
    (hi9 : I 9=7) (hi12 : I 12=14) (hi13 : I 13=10)
    (hi14 : I 14=5) (hi15 : I 15=9) (hj14 : J 14=10)
    (run : ∀ m, 16≤m → m<22 → I m=9)
    (hi22 : I 22=12) (hi23 : I 23=13) (he23 : E 23=3)
    (hil23 : DecimalDigits.carry I 23=1)
    (hhl23 : DecimalDigits.carry H 23=0)
    (hgl23 : DecimalDigits.carry G 23=1)
    (hfl23 : DecimalDigits.carry F 23=0)
    (hhr23 : DecimalDigits.carry H (L-23)=0)
    (hgr23 : DecimalDigits.carry G (L-23)=1)
    (hfr23 : DecimalDigits.carry F (L-23)=1) : 26<L ∧ E 24=0 := by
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
  have hi24 := (eightZeroPrior% growing_twelve_thirteen_next_lower) S L J I haJ (by omega)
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
  obtain ⟨hh7,hg15,hf11,hiBack,hhBack,hgBack,hfBack⟩ := thirteen_three_ports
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
    rw [hg15,hgl23]
    all_goals decide +kernel
  have hfl24 : DecimalDigits.carry F 24=1 := by
    change SevenColumn.carry (F 23) (DecimalDigits.carry F 23)=1
    rw [hf11,hfl23]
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
  have hFE24 := (eThreeSevenFolded% nongrowing_emission) F L 24
    base.admissible_F (by omega) base.mode_F
  simp only [Nat.reduceAdd] at hIH24 hHG24 hGF24 hFE24
  rw [base.map_IH 24 (by omega),hil24] at hIH24
  rw [base.map_HG 24 (by omega),hhl24] at hHG24
  rw [base.map_GF 24 (by omega),hgl24] at hGF24
  rw [base.map_FE 24 (by omega),hfl24] at hFE24
  have row := three_next_row (I 24) (H 24) (G 24) (F 24) (E 24)
    (DecimalDigits.carry I (L-25)) (DecimalDigits.carry H (L-25))
    (DecimalDigits.carry G (L-25)) (DecimalDigits.carry F (L-25))
    hi24
    (Nat.lt_succ_of_le (base.admissible_I.2.2.1 24 (by omega)))
    (Nat.lt_succ_of_le (base.admissible_H.2.2.1 24 (by omega)))
    (Nat.lt_succ_of_le (base.admissible_G.2.2.1 24 (by omega)))
    (Nat.lt_succ_of_le (base.admissible_F.2.2.1 24 (by omega)))
    ((eThreeSevenFolded% port_bit) I L 25 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 25 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 25 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 25 base.admissible_F)
    hrI24 hrH24 hrG24 hrF24 hIH24 hHG24 hGF24 hFE24
  exact ⟨_hL,row.2.2.2.2.1⟩

private theorem original_seventeen_nine_six_impossible
    (tau W F t V W0 : Nat) (g final c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (same : SameCOriginalSuccessorFrame t V W0 c s)
    (htime : t+21=tau) (hV : 25<V)
    (h10 : columnSum c V 10=0) (h11 : columnSum c V 11=10)
    (hblock : ∀ j, 12≤j → j<22 → columnSum c V j=18)
    (h22 : columnSum c V 22=17)
    (h23 : columnSum c V 23=9) (h24 : columnSum c V 24=6) : False := by
  obtain ⟨hs,terminal,b,d,r,_hterminal,_hb,_hd,_hr,hrep,frame⟩ := same
  have hterminal10 : columnSum terminal V 10=0 :=
    (hrep 10 (by omega)).trans h10
  have hterminal11 : columnSum terminal V 11=10 :=
    (hrep 11 (by omega)).trans h11
  have hterminalBlock : ∀ j, 12≤j → j<22 → columnSum terminal V j=18 := by
    intro j hj hitop
    rw [hrep j (by omega)]
    exact hblock j hj hitop
  have hterminal22 : columnSum terminal V 22=17 :=
    (hrep 22 (by omega)).trans h22
  have hterminal23 : columnSum terminal V 23=9 :=
    (hrep 23 (by omega)).trans h23
  have hterminal24 : columnSum terminal V 24=6 :=
    (hrep 24 (by omega)).trans h24
  obtain ⟨hS0,hS4,hS12,hS13,hSblock,hS22,hS23lo,hS23hi⟩ :=
    seventeen_nine_six_same_successor V W0
      (columnSum terminal V) (columnSum b V) (columnSum d V)
      (columnSum r V) (columnSum s W0) frame hV
      hterminal10 hterminal11 hterminalBlock hterminal22 hterminal23 hterminal24
  obtain ⟨hS1,hS2,hS3⟩ := (thirtyFourPrior% same_successor_front) V W0
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W0) frame
  have edge := twelve_step_fourteen_six_buffer
    (columnSum s W0) W0 frame.admissible_S
    (by have hw := frame.width_RS; omega)
    hS0 hS1 hS2 hS3 hS4 hS12 hS13 hSblock hS22 hS23lo hS23hi
  have hscan : Canonical (value s W0) s W0 :=
    ⟨hs.1,hs.2.1,hs.2.2.1,rfl⟩
  obtain ⟨out,hout,houtmap⟩ := iterPairs_representation
    (value s W0) s (columnSum s W0) W0 12 hscan (fun _ _ => rfl)
  rw [edge.1] at hout houtmap
  have hactual : Canonical (orbit 196 (t+19)) out (W0+3) := by
    have h := hout
    rw [hs.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have ha := canonical_admissible _ _ _ hactual
  have h18 : 17≤columnSum out (W0+3) 18 := by
    rw [houtmap 18 (by have hw := frame.width_RS; omega)]
    exact edge.2.1
  have h19 : columnSum out (W0+3) 19=18 := by
    rw [houtmap 19 (by have hw := frame.width_RS; omega)]
    exact edge.2.2.1
  have h20 : 11≤columnSum out (W0+3) 20 := by
    rw [houtmap 20 (by have hw := frame.width_RS; omega)]
    exact edge.2.2.2
  have incoming := segment0.incoming
  have htime' : tau-1=(t+19)+1 := by omega
  rw [htime',LychrelCertificates.orbit_add,← hactual.2.2.2] at incoming
  have hocan : Canonical (value out (W0+3)) out (W0+3) :=
    ⟨hactual.1,hactual.2.1,hactual.2.2.1,rfl⟩
  obtain ⟨out1,hout1,hfuture⟩ := iterPairs_representation
    (value out (W0+3)) out (columnSum out (W0+3)) (W0+3) 1
    hocan (fun _ _ => rfl)
  obtain ⟨hwidth,hdigits⟩ := canonical_unique hout1 incoming
  have hfutureW := hfuture
  have hdigitsW := hdigits
  rw [hwidth] at hfutureW hdigitsW
  have hw : nextWidth (columnSum out (W0+3)) (W0+3)=W := by
    simpa only [iterPairs] using hwidth
  have hOW : W0+3≤W := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hlarge : 20<W0+3 := by
    have hw0 := frame.width_RS
    omega
  have hcolumns : ∀ j, j<W →
      nextColumns (columnSum out (W0+3)) (W0+3) j=columnSum g W j := by
    intro j hj
    change (iterPairs (columnSum out (W0+3)) (W0+3) 1).2 j=columnSum g W j
    rw [← hfutureW j hj]
    simp only [columnSum,reflected]
    rw [hdigitsW j hj,hdigitsW (W-1-j) (by omega)]
  have hga := canonical_admissible _ _ _ segment0.incoming
  have hlow := (first_hit_k1_entry_restrictions tau W F g final segment0).low_output
  by_cases hmode : carry (columnSum out (W0+3)) (W0+3)=0
  · have high : ∀ j, j=18 ∨ j=19 → 14≤columnSum g W j := by
      intro j hj
      have hjK : j<W0+3 := by rcases hj with rfl | rfl <;> omega
      have hq : 17≤columnSum out (W0+3) j := by
        rcases hj with rfl | rfl
        · exact h18
        · rw [h19]
          decide
      have hb := ha.2.2.1 j hjK
      have hl := carry_bounded (columnSum out (W0+3)) (W0+3) ha.2.2.1 j (by omega)
      have hr := carry_bounded (columnSum out (W0+3)) (W0+3) ha.2.2.1
        (W0+3-1-j) (by omega)
      have he := folded_emission_no_overflow (columnSum out (W0+3)) (W0+3) j hjK
        ha.2.2.2.1 hmode
      change nextColumns (columnSum out (W0+3)) (W0+3) j=
        (columnSum out (W0+3) j+carry (columnSum out (W0+3)) j)%10+
        (columnSum out (W0+3) j+carry (columnSum out (W0+3)) (W0+3-1-j))%10 at he
      rw [hcolumns j (by omega)] at he
      omega
    have hg18 := high 18 (Or.inl rfl)
    have hg19 := high 19 (Or.inr rfl)
    have hb18 := hga.2.2.1 18 (by omega)
    have hb19 := hga.2.2.1 19 (by omega)
    have weight := growing_low_ordinary_weight_bound (columnSum g W) W 18
      hga hlow (by omega) (by omega) (by change columnSum g W 19≠9; omega)
    simp only [Nat.reduceAdd] at weight
    unfold digitWeight at weight
    omega
  have hmode1 : carry (columnSum out (W0+3)) (W0+3)=1 := by
    have hb := carry_bounded (columnSum out (W0+3)) (W0+3) ha.2.2.1 (W0+3) (by omega)
    omega
  have hg19 : 17≤columnSum g W 19 := by
    have he := ordinary_adjacent_emission (columnSum out (W0+3)) (W0+3) 18
      ha hmode1 (by omega) (by omega)
      (by simpa only [Nat.reduceAdd,h19] using (show (18:Nat)≠9 by decide))
    have hb := ha.2.2.1 18 (by omega)
    simp only [Nat.reduceAdd] at he
    rw [hcolumns 19 (by omega),h19] at he
    simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at he
    omega
  have hg20 : 11≤columnSum g W 20 := by
    have he := ordinary_adjacent_emission (columnSum out (W0+3)) (W0+3) 19
      ha hmode1 (by omega) (by rw [h19]; decide)
      (by change columnSum out (W0+3) 20≠9; omega)
    have hb := ha.2.2.1 20 (by omega)
    simp only [Nat.reduceAdd] at he
    rw [hcolumns 20 (by omega),h19] at he
    simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at he
    omega
  have hb19 := hga.2.2.1 19 (by omega)
  have hb20 := hga.2.2.1 20 (by omega)
  have weight := growing_low_ordinary_weight_bound (columnSum g W) W 19
    hga hlow (by omega) (by omega) (by change columnSum g W 20≠9; omega)
  simp only [Nat.reduceAdd] at weight
  unfold digitWeight at weight
  omega


private theorem original_eight_three_impossible
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hinside : 24<L)
    (run : ∀ m, 16≤m → m<22 → columnSum e L m=9)
    (hE22 : columnSum e L 22=8)
    (hEback : carry (columnSum e L) (L-22)=0)
    (hE23 : columnSum e L 23=3) (hE24 : columnSum e L 24=0) : False := by
  have same : SameCOriginalSuccessorFrame t V W0 c s :=
    history.1.1.1.1.1.1.2.2.1
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have hC10 : columnSum c V 10=0 :=
    (eleven hi7 hi8 hi9).previous.terminal_tenth.2.2.1
  have hC11 : columnSum c V 11=10 :=
    (eleven hi7 hi8 hi9).terminal_eleventh.2.2.1
  have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
  have base := twelve.previous.previous.previous.previous.previous_ninth.previous_ports.previous_remaining.previous.previous.1
  have fourteen := refine_fourteen_arm R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12
  obtain ⟨_oldFourteen,_incomingFourteen,_hH12,_hG12,_hF12,hE12,hA12,hP12,hC12,hnext13⟩ := fourteen
  have hE13 : columnSum e L 13=9 := by
    rcases hnext13 with h9 | h10 | h11 | h14
    · have hv := h9.1
      omega
    · exact h10.2.2.2.2
    · have hv := h11.1
      omega
    · have hv := h14.1
      omega
  have parity := refine_fourteen_ten_nine_run_parity R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
  obtain ⟨_kept,_hI14,_hJ14,_hH14,_hG14,_hF14,hE14,_hI15,
    _hH15,_hG15,_hF15,hE15,_hIR16,_hHR16,_hGR16,_hFR16,_hER16,
    _h16L,_hcases,_exit⟩ := parity
  have hErun : ∀ m, 12≤m → m<22 → columnSum e L m=9 := by
    intro m hm hmk
    by_cases h12 : m=12
    · simpa only [h12] using hE12
    by_cases h13 : m=13
    · simpa only [h13] using hE13
    by_cases h14 : m=14
    · simpa only [h14] using hE14
    by_cases h15 : m=15
    · simpa only [h15] using hE15
    exact run m (by omega) (by omega)
  obtain ⟨hCblock,hC22,hC23,hC24⟩ := eight_three_contact_buffer
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    L N M V base.admissible_E base.admissible_A base.admissible_P
    frame.width_EA frame.width_AP frame.width_PC
    frame.mode_E frame.mode_A frame.mode_P frame.map_EA frame.map_AP frame.map_PC
    hinside hA12 hP12 hC12 hEback hErun hE22 hE23 hE24
  have hV : 25<V := by
    have hw1 := frame.width_EA
    have hw2 := frame.width_AP
    have hw3 := frame.width_PC
    omega
  exact original_seventeen_nine_six_impossible tau W F t V W0
    gFinal final c s segment0 same time0 hV
    hC10 hC11 hCblock hC22 hC23 hC24


def OriginalNineRunTwentyTwoEightNonthreeHistory
    (tau W t tI L N M V K0 W0 v : Nat)
    (gFinal i h g f e a p c s : Nat → Nat) : Prop :=
  OriginalNineRunTwentyTwoEightNonzeroHistory
    tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s ∧
  ∃ k, (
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

theorem original_nine_run_twenty_two_eight_nonthree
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
    OriginalNineRunTwentyTwoEightNonthreeHistory tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s := by
  have old := original_nine_run_twenty_two_eight_nonzero
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13
  obtain ⟨k,saved⟩ := old.2
  have retained := saved
  have selected := saved.1.1.1.1.1.1.1.1.1.1
  rcases selected with ⟨_hk16,hkL,hexit,hIL,hHL,hGL,hFL,
    _hIR,_hHR,_hGR,_hFR,hER,run,_even,contact13,contact14,contact12⟩
  refine ⟨old,k,retained,?_⟩
  intro hk he8 he3
  rcases hk with rfl
  have hi22 : columnSum i L 22=12 := by
    rcases hexit with h12 | h13 | h14
    · exact h12
    · have he9 := (contact13 h13).2.2.2.1
      omega
    · have he9 := (contact14 h14).2.2.2.1
      omega
  have hi23 : columnSum i L 23=13 := retained.1.1.2 rfl he8
  have historyKept := history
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
    obtain ⟨hwide,he24⟩ := eight_three_same_maps_next_zero S L N M V v
      (columnSum j S) (columnSum i L) (columnSum h L) (columnSum g L)
      (columnSum f L) (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      base (canonical_admissible _ _ _ hj) hSL hgrowj hmapj hkL
      hi9 hi12 hi13 hi14 hi15 hj14
      (fun m hm16 hm22 => (run m hm16 hm22).1)
      hi22 hi23 he3 hil23 hhl23 hgl23 hfl23 hhBack hgBack hfBack
    exact original_eight_three_impossible tau W F t tI L N M V K0 W0 v
      gFinal final i h g f e a p c s segment0 frame time0 historyKept
      hi7 hi8 hi9 hi12 hi13 (by omega)
      (fun m hm16 hm22 => (run m hm16 hm22).2.2.2.2)
      he8 hER he3 he24
  · have he9 := h12.2.2.2.1
    omega

theorem original_firstp_nine_run_twenty_two_eight_nonthree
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
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s)
    ) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoEightNonthreeHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s) := by
  have previous := original_firstp_nine_run_twenty_two_eight_nonzero
    tau W F P V R S v g final p c s segment0 old
  obtain ⟨linked,e,a,U,N,saved⟩ := previous
  have retained := saved
  have earlier := saved.1.1.1.1.1.1
  rcases earlier with ⟨⟨⟨⟨⟨ht,_hage,_htime,frame,_eighth,_successor⟩,_prior⟩,_below⟩,_mode⟩,_low⟩
  refine ⟨linked,e,a,U,N,retained,?_⟩
  intro tI i h q f history hi7 hi8 hi9 hi12 hi13
  exact original_nine_run_twenty_two_eight_nonthree
    tau W F ((tau-19)-2) tI U N P V R S v g final i h q f e a p c s
    segment0 frame (by omega) history hi7 hi8 hi9 hi12 hi13

end CapActualFirstHitNineRunTwentyTwoEightThreeExclusion

#print axioms CapActualFirstHitNineRunTwentyTwoEightThreeExclusion.original_nine_run_twenty_two_eight_nonthree
#print axioms CapActualFirstHitNineRunTwentyTwoEightThreeExclusion.original_firstp_nine_run_twenty_two_eight_nonthree
