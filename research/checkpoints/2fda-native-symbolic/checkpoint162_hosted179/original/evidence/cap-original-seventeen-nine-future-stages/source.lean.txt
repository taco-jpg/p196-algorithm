import Lean
import P196.CapActualOriginalSeventeenNineEdgeStages

/-! The existing twelve-step continuation is elaborated in three four-step proofs.
Each next block receives only an opaque map, its actual finite-step equality and the retained boundary data.
The original four cases and exact twelve-step result are unchanged. -/
namespace CapActualOriginalSeventeenNineFutureStages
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

macro "nonhighFuturePrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyTwoEightThreeExclusion
    (`CapActualFirstHitNineRunTwentyTwoEightThreeExclusion ++ n.getId)))

private theorem iterPairs_add (u : Nat → Nat) (N a b : Nat) :
    iterPairs (iterPairs u N a).2 (iterPairs u N a).1 b =
      iterPairs u N (a+b) := by
  induction b with
  | zero => simp [iterPairs]
  | succ b ih =>
      have h := congrArg
        (fun p : Nat × (Nat → Nat) => (nextWidth p.2 p.1, nextColumns p.2 p.1)) ih
      simpa only [iterPairs, Nat.add_assoc] using h

private theorem first_four_steps
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 26<L)
    (h0 : q 0=10) (h1 : q 1=4) (h2 : q 2=14) (h3 : q 3=16)
    (h4 : q 4=11) (h12 : q 12=13) (h13 : q 13=15)
    (hblock : ∀ j, 14≤j → j≤21 → q j=18)
    (hother : (q 22=12 ∧ 12≤q 23 ∧ q 23≤13) ∨
      (q 22=13 ∧ q 23=4) ∨ (q 22=16 ∧ 10≤q 23 ∧ q 23≤11)) :
    ∃ Z : Nat → Nat, iterPairs q L 4=(L+1,Z) ∧ Admissible (L+1) Z ∧
      Z 0=10 ∧ Z 1=5 ∧ Z 14=11 ∧ Z 15=17 ∧
      (∀ j, 16≤j → j≤20 → Z j=18) ∧
      (17≤Z 21 ∨ (Z 21=16 ∧ ((5≤Z 22 ∧ Z 22≤6) ∨ Z 22=14))) := by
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
  have hFcases : (F 22=12 ∧ 6≤F 23 ∧ F 23≤7) ∨
      (F 22=13 ∧ F 23=8) ∨ F 22=16 := by
    have h21 : q 21=18 := hblock 21 (by decide) (by decide)
    have hq22 : q 22≠9 := by rcases hother with h | h | h <;> omega
    have hq23 : q 23≠9 := by rcases hother with h | h | h <;> omega
    have he22 := ordinary_adjacent_emission q L 21 ha hmode
      (by omega) (by rw [h21]; decide)
      (by simpa only [Nat.reduceAdd] using hq22)
    have he23 := ordinary_adjacent_emission q L 22 ha hmode
      (by omega) hq22 (by simpa only [Nat.reduceAdd] using hq23)
    change F 22=digitWeight (q 21)+digitWeight (q 22) at he22
    change F 23=digitWeight (q 22)+digitWeight (q 23) at he23
    rw [h21] at he22
    rcases hother with h | h | h
    · have hq : q 22=12 := h.1
      have hdiv : q 23/10=1 := by omega
      simp only [hq,digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] at he22 he23
      apply Or.inl
      exact ⟨by omega,by omega,by omega⟩
    · have hq : q 22=13 := h.1
      have hr : q 23=4 := h.2
      simp only [hq,hr,digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] at he22 he23
      exact Or.inr (Or.inl ⟨he22,he23⟩)
    · have hq : q 22=16 := h.1
      simp only [hq,digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] at he22
      exact Or.inr (Or.inr he22)
  obtain ⟨hZW,hZ14,hZ15,hZblock,_hZweak⟩ :=
    (twentyTwoModePrior% first_short_boundary) F K hfa (by dsimp [K]; omega)
      hF0 hF13 hF14 hFblock
  obtain ⟨Z,hZiter⟩ : ∃ Z : Nat → Nat, iterPairs F K 3=(K,Z) := by
    refine ⟨(iterPairs F K 3).2,?_⟩
    apply Prod.ext
    · exact hZW
    · rfl
  rw [hZiter] at hZ14 hZ15 hZblock _hZweak
  clear hZW
  have hza : Admissible K Z := by
    have h := iterPairs_admissible F K 3 hfa
    rw [hZiter] at h
    exact h
  have hZ0 : Z 0=10 := by
    have h := ((thirtyFourPrior% three_nongrowing_front) F K hfa
      (by dsimp [K]; omega) hF0 hF1 hF2 hF3).2
    simpa only [hZiter] using h
  have hZ1 : Z 1=5 := by
    have h := ((twentySixPrior% three_nongrowing_second) F K hfa
      (by dsimp [K]; omega) hF0 hF1 hF2 hF3 hF4).2
    simpa only [hZiter] using h
  have hZedge : 17≤Z 21 ∨
      (Z 21=16 ∧ ((5≤Z 22 ∧ Z 22≤6) ∨ Z 22=14)) := by
    rcases hFcases with h | h | h
    · have hz := CapActualOriginalSeventeenNineEdgeStages.small_pair_three_step_edge F K hfa (by dsimp [K]; omega)
        hF0 (fun j hj hitop => hFblock j (by omega) hitop) (Or.inl h)
      rw [hZiter] at hz
      exact Or.inr ⟨hz.2.1,hz.2.2⟩
    · have hz := CapActualOriginalSeventeenNineEdgeStages.small_pair_three_step_edge F K hfa (by dsimp [K]; omega)
        hF0 (fun j hj hitop => hFblock j (by omega) hitop) (Or.inr h)
      rw [hZiter] at hz
      exact Or.inr ⟨hz.2.1,hz.2.2⟩
    · have hz := (twentyTwoLowPrior% three_nongrowing_right_edge)
        F K 21 hfa (by decide) (by dsimp [K]; omega) hF0
        (by simp only [Nat.reduceSub]; rw [hFblock 19 (by decide) (by decide)]; decide)
        (by simpa only [Nat.reduceSub] using hFblock 20 (by decide) (by decide))
        (hFblock 21 (by decide) (by decide))
        (by simpa only [Nat.reduceAdd,h] using (show (15:Nat)≤16 by decide))
      rw [hZiter] at hz
      exact Or.inl hz.2.1
  have hFiter : iterPairs q L 1=(K,F) := by
    change (nextWidth q L,F)=(K,F)
    rw [hw]
  have hfour : iterPairs q L 4=(K,Z) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hFiter
    exact (iterPairs_add q L 1 3).symm.trans (h.trans hZiter)
  change Z 14=11 at hZ14
  change Z 15=17 at hZ15
  change (∀ j, 16≤j → j≤20 → Z j=18) at hZblock
  exact ⟨Z,hfour,hza,hZ0,hZ1,hZ14,hZ15,hZblock,hZedge⟩

private theorem second_four_steps
    (Z : Nat → Nat) (K : Nat) (hza : Admissible K Z) (hK : 27<K)
    (hZ0 : Z 0=10) (hZ1 : Z 1=5) (hZ14 : Z 14=11) (hZ15 : Z 15=17)
    (hZblock : ∀ j, 16≤j → j≤20 → Z j=18)
    (hZedge : 17≤Z 21 ∨
      (Z 21=16 ∧ ((5≤Z 22 ∧ Z 22≤6) ∨ Z 22=14))) :
    ∃ X : Nat → Nat, iterPairs Z K 4=(K+1,X) ∧ Admissible (K+1) X ∧
      X 0=10 ∧ X 16=7 ∧ (∀ j, 17≤j → j≤19 → X j=18) ∧ X 20=18 := by
  have hZ21lo : 16≤Z 21 := by rcases hZedge with h | h <;> omega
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
      (by omega) (by rw [hZ0]; decide)
      (by simpa only [Nat.reduceAdd,hZ1] using (show (5:Nat)≠9 by decide))
    simpa only [Y,Nat.reduceAdd,hZ0,hZ1,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hY15 : Y 15=10 := by
    have h := ordinary_adjacent_emission Z K 14 hza hmodeZ
      (by omega) (by rw [hZ14]; decide)
      (by simpa only [Nat.reduceAdd,hZ15] using (show (17:Nat)≠9 by decide))
    simpa only [Y,Nat.reduceAdd,hZ14,hZ15,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hY16 : Y 16=17 := by
    have hZ16 : Z 16=18 := hZblock 16 (by decide) (by decide)
    have h := ordinary_adjacent_emission Z K 15 hza hmodeZ
      (by omega) (by rw [hZ15]; decide)
      (by simpa only [Nat.reduceAdd,hZ16] using (show (18:Nat)≠9 by decide))
    simpa only [Y,Nat.reduceAdd,hZ15,hZ16,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hYblock : ∀ j, 17≤j → j≤20 → Y j=18 := by
    have h := (topExitWidthPrior% eighteen_iter_width_interval) Z K 16 20 1 hza
      (by omega) hZblock
    simp only [iterPairs,hwZ] at h
    intro j hj hitop
    exact h.2 j (by omega) (by dsimp [J]; omega)
  have hY21 : 16≤Y 21 := by
    have hZ20 : Z 20=18 := hZblock 20 (by decide) (by decide)
    have h := ordinary_adjacent_emission Z K 20 hza hmodeZ
      (by omega) (by rw [hZ20]; decide)
      (by simpa only [Nat.reduceAdd] using (show Z 21≠9 by omega))
    have hb := hza.2.2.1 21 (by omega)
    change Y 21=digitWeight (Z 20)+digitWeight (Z 21) at h
    rw [hZ20] at h
    simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at h
    have hdiv : Z 21/10=1 := by omega
    omega
  have hYedge : 17≤Y 21 ∨ (Y 21=16 ∧ 12≤Y 22 ∧ Y 22≤13) := by
    have hZ20 : Z 20=18 := hZblock 20 (by decide) (by decide)
    have he21 := ordinary_adjacent_emission Z K 20 hza hmodeZ
      (by omega) (by rw [hZ20]; decide)
      (by simpa only [Nat.reduceAdd] using (show Z 21≠9 by omega))
    change Y 21=digitWeight (Z 20)+digitWeight (Z 21) at he21
    rw [hZ20] at he21
    rcases hZedge with hhigh | hsmall
    · have hb := hza.2.2.1 21 (by omega)
      have hdiv : Z 21/10=1 := by omega
      simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at he21
      apply Or.inl
      omega
    · obtain ⟨hz21,hz22⟩ := hsmall
      have hn22 : Z 22≠9 := by rcases hz22 with h | h <;> omega
      have he22 := ordinary_adjacent_emission Z K 21 hza hmodeZ
        (by omega) (by rw [hz21]; decide)
        (by simpa only [Nat.reduceAdd] using hn22)
      change Y 22=digitWeight (Z 21)+digitWeight (Z 22) at he22
      rw [hz21] at he21 he22
      simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] at he21 he22
      have hy21 : Y 21=16 := by omega
      apply Or.inr
      refine ⟨hy21,?_,?_⟩
      · rcases hz22 with h | h
        · have hdiv : Z 22/10=0 := by omega
          omega
        · rw [h] at he22
          simp only [Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] at he22
          omega
      · rcases hz22 with h | h
        · have hdiv : Z 22/10=0 := by omega
          omega
        · rw [h] at he22
          simp only [Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] at he22
          omega
  obtain ⟨hXW,hX16,hXblock,_hXweak⟩ :=
    (twentyTwoModePrior% second_short_boundary) Y J hya
      (by dsimp [J]; omega) hY0 hY15 hY16 hYblock (by omega)
  obtain ⟨X,hXiter⟩ : ∃ X : Nat → Nat, iterPairs Y J 3=(J,X) := by
    refine ⟨(iterPairs Y J 3).2,?_⟩
    apply Prod.ext
    · exact hXW
    · rfl
  rw [hXiter] at hX16 hXblock _hXweak
  clear hXW
  change X 16=7 at hX16
  change (∀ j, 17≤j → j≤19 → X j=18) at hXblock
  have hxa : Admissible J X := by
    have h := iterPairs_admissible Y J 3 hya
    rw [hXiter] at h
    exact h
  have hX0 : X 0=10 := by
    have h := ((twentySixPrior% one_six_three_head) Y J hya
      (by dsimp [J]; omega) hY0 hY1).2
    simpa only [hXiter] using h
  have hX20 : X 20=18 := by
    rcases hYedge with hhigh | hsmall
    · have h := (twentyTwoLowPrior% three_nongrowing_right_edge)
        Y J 20 hya (by decide) (by dsimp [J]; omega) hY0
        (by simp only [Nat.reduceSub]; rw [hYblock 18 (by decide) (by decide)]; decide)
        (by simpa only [Nat.reduceSub] using hYblock 19 (by decide) (by decide))
        (hYblock 20 (by decide) (by decide))
        (by simpa only [Nat.reduceAdd] using (show 15≤Y 21 by omega))
      rw [hXiter] at h
      exact h.2.2.1 (by simpa only [Nat.reduceAdd] using hhigh)
    · have h := CapActualOriginalSeventeenNineEdgeStages.sixteen_twelve_three_step_edge Y J hya
        (by dsimp [J]; omega) hY0 hYblock hsmall.1 hsmall.2.1 hsmall.2.2
      rw [hXiter] at h
      exact h.2
  have hYiter : iterPairs Z K 1=(J,Y) := by
    change (nextWidth Z K,Y)=(J,Y)
    rw [hwZ]
  have hfour : iterPairs Z K 4=(J,X) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hYiter
    exact (iterPairs_add Z K 1 3).symm.trans (h.trans hXiter)
  exact ⟨X,hfour,hxa,hX0,hX16,hXblock,hX20⟩

private theorem last_four_steps
    (X : Nat → Nat) (J : Nat) (hxa : Admissible J X) (hJ : 28<J)
    (hX0 : X 0=10) (hX16 : X 16=7)
    (hXblock : ∀ j, 17≤j → j≤19 → X j=18) (hX20 : X 20=18) :
    (iterPairs X J 4).1=J+1 ∧
    17≤(iterPairs X J 4).2 18 ∧
    (iterPairs X J 4).2 19=18 ∧ 11≤(iterPairs X J 4).2 20 := by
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
      (by omega) (by rw [hX16]; decide)
      (by simpa only [Nat.reduceAdd,hX17] using (show (18:Nat)≠9 by decide))
    simpa only [T,Nat.reduceAdd,hX16,hX17,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hXlong : ∀ j, 17≤j → j≤20 → X j=18 := by
    intro j hj hitop
    by_cases heq : j=20
    · simpa only [heq] using hX20
    · exact hXblock j hj (by omega)
  have hTblock : ∀ j, 18≤j → j≤20 → T j=18 := by
    have h := (topExitWidthPrior% eighteen_iter_width_interval) X J 17 20 1 hxa
      (by omega) hXlong
    simp only [iterPairs,hwX] at h
    intro j hj hitop
    exact h.2 j (by omega) (by dsimp [O]; omega)
  obtain ⟨hUW,hU18,_hU19weak⟩ :=
    (twentyTwoModePrior% last_short_boundary) T O hta
      (by dsimp [O]; omega) hT0 hT17
      (fun j hj hitop => hTblock j hj (by omega))
      (by rw [hTblock 20 (by decide) (by decide)]; decide)
  obtain ⟨U,hUiter⟩ : ∃ U : Nat → Nat, iterPairs T O 3=(O,U) := by
    refine ⟨(iterPairs T O 3).2,?_⟩
    apply Prod.ext
    · exact hUW
    · rfl
  rw [hUiter] at hU18 _hU19weak
  clear hUW
  have hstrong := (twentyTwoLowPrior% three_nongrowing_right_edge) T O 19 hta (by decide)
    (by dsimp [O]; omega) hT0
    (by simpa only [Nat.reduceSub,hT17] using (show (10:Nat)≤16 by decide))
    (by simpa only [Nat.reduceSub] using hTblock 18 (by decide) (by decide))
    (hTblock 19 (by decide) (by decide))
    (by simpa only [Nat.reduceAdd] using (show 15≤T 20 by rw [hTblock 20 (by decide) (by decide)]; decide))
  rw [hUiter] at hstrong
  have hU19 : U 19=18 :=
    hstrong.2.2.1 (by simpa only [Nat.reduceAdd] using (show 17≤T 20 by rw [hTblock 20 (by decide) (by decide)]; decide))
  have hU20 : 11≤U 20 :=
    hstrong.2.2.2 (by simpa only [Nat.reduceAdd] using hTblock 20 (by decide) (by decide))
  have hTiter : iterPairs X J 1=(O,T) := by
    change (nextWidth X J,T)=(O,T)
    rw [hwX]
  have hfour : iterPairs X J 4=(O,U) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hTiter
    exact (iterPairs_add X J 1 3).symm.trans (h.trans hUiter)
  rw [hfour]
  exact ⟨rfl,hU18,hU19,hU20⟩

theorem twelve_step_nine_nonhigh_buffer
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 26<L)
    (h0 : q 0=10) (h1 : q 1=4) (h2 : q 2=14) (h3 : q 3=16)
    (h4 : q 4=11) (h12 : q 12=13) (h13 : q 13=15)
    (hblock : ∀ j, 14≤j → j≤21 → q j=18)
    (hcase : (q 22=14 ∧ 6≤q 23 ∧ q 23≤7) ∨
      (q 22=12 ∧ 12≤q 23 ∧ q 23≤13) ∨
      (q 22=13 ∧ q 23=4) ∨ (q 22=16 ∧ 10≤q 23 ∧ q 23≤11)) :
    (iterPairs q L 12).1=L+3 ∧
    17≤(iterPairs q L 12).2 18 ∧
    (iterPairs q L 12).2 19=18 ∧
    11≤(iterPairs q L 12).2 20 := by
  by_cases h14case : q 22=14 ∧ 6≤q 23 ∧ q 23≤7
  · exact (nonhighFuturePrior% twelve_step_fourteen_six_buffer)
      q L ha hL h0 h1 h2 h3 h4 h12 h13 hblock
      h14case.1 h14case.2.1 h14case.2.2
  have hother : (q 22=12 ∧ 12≤q 23 ∧ q 23≤13) ∨
      (q 22=13 ∧ q 23=4) ∨ (q 22=16 ∧ 10≤q 23 ∧ q 23≤11) := by
    rcases hcase with h | h
    · exact False.elim (h14case h)
    · exact h
  let K := L+1
  obtain ⟨Z,hfour,hza,hZ0,hZ1,hZ14,hZ15,hZblock,hZedge⟩ :=
    first_four_steps q L ha hL h0 h1 h2 h3 h4 h12 h13 hblock hother
  let J := K+1
  obtain ⟨X,hXfour,hxa,hX0,hX16,hXblock,hX20⟩ :=
    second_four_steps Z K hza (by dsimp [K]; omega)
      hZ0 hZ1 hZ14 hZ15 hZblock hZedge
  have height : iterPairs q L 8=(J,X) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 4) hfour
    exact (iterPairs_add q L 4 4).symm.trans (h.trans hXfour)
  have tail := last_four_steps X J hxa (by dsimp [J,K]; omega)
    hX0 hX16 hXblock hX20
  have htwelve : iterPairs q L 12=iterPairs X J 4 := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 4) height
    exact (iterPairs_add q L 8 4).symm.trans h
  rw [htwelve]
  exact ⟨by simpa only [J,K,Nat.add_assoc,Nat.reduceAdd] using tail.1,
    tail.2.1,tail.2.2.1,tail.2.2.2⟩

#print axioms CapActualOriginalSeventeenNineFutureStages.twelve_step_nine_nonhigh_buffer

end CapActualOriginalSeventeenNineFutureStages
