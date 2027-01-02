import P196.CapActualFirstHitNineRunTwentyTwoContactMode

/-! The retained right edge of the SAME k22 contact is transported through
its existing original future. This continuation reuses the complete previous
mode theorem and uses fixed-step definitional joins. It retains all
old records and excludes only the three selected k22 contact alternatives.
All other k22 contacts and the smaller even exits remain. -/
namespace CapActualFirstHitNineRunTwentyTwoContactObstruction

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

macro "twentyTwoModePrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyTwoContactMode
    (`CapActualFirstHitNineRunTwentyTwoContactMode ++ n.getId)))

private theorem three_nongrowing_right_edge
    (q : Nat → Nat) (L b : Nat) (ha : Admissible L q)
    (hb : 3≤b) (hL : b+1<L) (hhead : q 0=1)
    (hleft : 10≤q (b-2)) (hbefore : q (b-1)=18) (hhere : q b=18)
    (hright : 15≤q (b+1)) :
    (iterPairs q L 3).1=L ∧
    17≤(iterPairs q L 3).2 b ∧
    (17≤q (b+1) → (iterPairs q L 3).2 b=18) ∧
    (q (b+1)=18 → 11≤(iterPairs q L 3).2 (b+1)) := by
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
  have hright1 : 2*q (b+1)≤q1 (b+1)+19 := by
    have h := (twentyFourPrior% nongrowing_high_lower) q L (b+1) ha hmode0
      (by omega) hL
      (by simpa only [Nat.add_sub_cancel] using (show 10≤q b by omega))
      (by omega)
    exact h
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
  have hright2 : 2*q1 (b+1)≤q2 (b+1)+19 := by
    have h := (twentyFourPrior% nongrowing_high_lower) q1 L (b+1) ha1 hmode1
      (by omega) hL
      (by simpa only [Nat.add_sub_cancel] using (show 10≤q1 b by omega))
      (by omega)
    exact h
  have hhere3 : 17≤q3 b := by
    have h := (twentyFourPrior% nongrowing_high_lower) q2 L b ha2 hmode2
      (by omega) (by omega) (by omega) (by omega)
    change 2*q2 b≤q3 b+19 at h
    rw [hhere2] at h
    omega
  have hhigh3 : 17≤q (b+1) → q3 b=18 := by
    intro hhigh
    apply (fortyExitPrior% nongrowing_eighteen_cell) q2 L b ha2 hmode2
      (by omega) (by omega)
    · omega
    · exact hhere2
    · omega
  have heighteen3 : q (b+1)=18 → 11≤q3 (b+1) := by
    intro hright18
    have h := (twentyFourPrior% nongrowing_high_lower) q2 L (b+1) ha2 hmode2
      (by omega) hL
      (by simpa only [Nat.add_sub_cancel] using (show 10≤q2 b by omega))
      (by omega)
    change 2*q2 (b+1)≤q3 (b+1)+19 at h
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
  exact ⟨rfl,hhere3,hhigh3,heighteen3⟩

private theorem same_successor_right_edge
    (V W : Nat) (C B D R S : Nat → Nat)
    (frame : OriginalJZeroSuccessorFrame V W C B D R S)
    (hV : 25<V) (hblock : ∀ i, 18≤i → i≤22 → C i=18)
    (hright : 10≤C 23) : 15≤S 22 := by
  have hB : ∀ i, 19≤i → i≤22 → B i=18 := by
    intro i hi hitop
    rw [← frame.map_CB i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) C V i
      frame.admissible_C frame.mode_C (by omega) (by omega)
    · rw [hblock (i-1) (by omega) (by omega)]
      decide
    · exact hblock i (by omega) hitop
    · by_cases heq : i=22
      · subst i
        exact hright
      · rw [hblock (i+1) (by omega) (by omega)]
        decide
  have hD : ∀ i, 20≤i → i≤21 → D i=18 := by
    intro i hi hitop
    rw [← frame.map_BD i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) B V i
      frame.admissible_B frame.mode_B (by omega) (by omega)
    · rw [hB (i-1) (by omega) (by omega)]
      decide
    · exact hB i (by omega) (by omega)
    · rw [hB (i+1) (by omega) (by omega)]
      decide
  have hD22 : 17≤D 22 := by
    have h := (twentyFourPrior% nongrowing_high_lower) B V 22
      frame.admissible_B frame.mode_B (by decide) (by omega)
      (by simp only [Nat.reduceSub]; rw [hB 21 (by decide) (by decide)]; decide)
      (by rw [hB 22 (by decide) (by decide)]; decide)
    rw [frame.map_BD 22 (by omega),hB 22 (by decide) (by decide)] at h
    omega
  have hR21 : R 21=18 := by
    rw [← frame.map_DR 21 (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) D V 21
      frame.admissible_D frame.mode_D (by decide) (by omega)
    · simpa only [Nat.reduceSub] using (show 10≤D 20 by rw [hD 20 (by decide) (by decide)]; decide)
    · exact hD 21 (by decide) (by decide)
    · simpa only [Nat.reduceAdd] using (show 10≤D 22 by omega)
  have hR22 : 15≤R 22 := by
    have h := (twentyFourPrior% nongrowing_high_lower) D V 22
      frame.admissible_D frame.mode_D (by decide) (by omega)
      (by simp only [Nat.reduceSub]; rw [hD 21 (by decide) (by decide)]; decide)
      (by omega)
    rw [frame.map_DR 22 (by omega)] at h
    omega
  have he := ordinary_adjacent_emission R V 21 frame.admissible_R frame.mode_R
    (by omega) (by rw [hR21]; decide)
    (by simpa only [Nat.reduceAdd] using (show R 22≠9 by omega))
  have hbound := frame.admissible_R.2.2.1 22 (by omega)
  simp only [Nat.reduceAdd] at he
  rw [frame.map_RS 22 (by have hw := frame.width_RS; omega),hR21] at he
  simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at he
  omega

private theorem twelve_step_right_edge
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 26<L)
    (h0 : q 0=10) (h1 : q 1=4) (h2 : q 2=14) (h3 : q 3=16)
    (h4 : q 4=11) (h12 : q 12=13) (h13 : q 13=15)
    (hblock : ∀ j, 14≤j → j≤21 → q j=18) (h22 : 15≤q 22) :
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
  have hF22 : 15≤F 22 := by
    have h21 : q 21=18 := hblock 21 (by decide) (by decide)
    have h := ordinary_adjacent_emission q L 21 ha hmode
      (by omega) (by rw [h21]; decide)
      (by simpa only [Nat.reduceAdd] using (show q 22≠9 by omega))
    have hb := ha.2.2.1 22 (by omega)
    change F 22=digitWeight (q 21)+digitWeight (q 22) at h
    rw [h21] at h
    simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at h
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
    have h := three_nongrowing_right_edge F K 21 hfa (by decide)
      (by dsimp [K]; omega) hF0
      (by simp only [Nat.reduceSub]; rw [hFblock 19 (by decide) (by decide)]; decide)
      (by simpa only [Nat.reduceSub] using hFblock 20 (by decide) (by decide))
      (hFblock 21 (by decide) (by decide)) (by simpa only [Nat.reduceAdd] using hF22)
    exact h.2.1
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
    have h := three_nongrowing_right_edge Y J 20 hya (by decide)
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
  have hstrong := three_nongrowing_right_edge T O 19 hta (by decide)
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
  exact ⟨by dsimp [O,J,K]; omega,hU18,hU19,hU20⟩

private theorem original_twenty_two_buffer_impossible
    (tau W F t V W0 : Nat) (g final c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (same : SameCOriginalSuccessorFrame t V W0 c s)
    (htime : t+21=tau) (hV : 25<V)
    (h10 : columnSum c V 10=0) (h11 : columnSum c V 11=10)
    (hblock : ∀ j, 12≤j → j<23 → columnSum c V j=18)
    (hright : 10≤columnSum c V 23) : False := by
  obtain ⟨previous,K,hprevious,hKW,hmap,growing,hprevious18,_hprevious19weak⟩ :=
    (twentyTwoModePrior% original_twenty_two_buffer_forces_growing)
      tau W F t V W0 g final c s segment0 same htime hV h10 h11 hblock hright
  obtain ⟨hs,terminal,b,d,r,_hterminal,_hb,_hd,_hr,hrep,frame⟩ := same
  have hterminal10 : columnSum terminal V 10=0 :=
    (hrep 10 (by omega)).trans h10
  have hterminal11 : columnSum terminal V 11=10 :=
    (hrep 11 (by omega)).trans h11
  have hterminalBlock : ∀ j, 12≤j → j<23 → columnSum terminal V j=18 := by
    intro j hj hitop
    rw [hrep j (by omega)]
    exact hblock j hj hitop
  have hterminalRight : 10≤columnSum terminal V 23 := by
    rw [hrep 23 (by omega)]
    exact hright
  obtain ⟨hS0,hS4,hS12,hS13,hSblock⟩ :=
    (twentyTwoModePrior% same_successor_twenty_two_seed) V W0
      (columnSum terminal V) (columnSum b V) (columnSum d V)
      (columnSum r V) (columnSum s W0) frame hV
      hterminal10 hterminal11 hterminalBlock hterminalRight
  obtain ⟨hS1,hS2,hS3⟩ := (thirtyFourPrior% same_successor_front) V W0
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W0) frame
  have hS22 : 15≤columnSum s W0 22 :=
    same_successor_right_edge V W0
      (columnSum terminal V) (columnSum b V) (columnSum d V)
      (columnSum r V) (columnSum s W0) frame hV
      (fun j hj hitop => hterminalBlock j (by omega) (by omega)) hterminalRight
  have edge := twelve_step_right_edge (columnSum s W0) W0 frame.admissible_S
    (by have hw := frame.width_RS; omega)
    hS0 hS1 hS2 hS3 hS4 hS12 hS13 hSblock hS22
  have hscan : Canonical (value s W0) s W0 :=
    ⟨hs.1,hs.2.1,hs.2.2.1,rfl⟩
  obtain ⟨out,hout,houtmap⟩ := iterPairs_representation
    (value s W0) s (columnSum s W0) W0 12 hscan (fun _ _ => rfl)
  rw [edge.1] at hout houtmap
  have hactual : Canonical (orbit 196 (tau-2)) out (W0+3) := by
    have h := hout
    rw [hs.2.2.2,← LychrelCertificates.orbit_add] at h
    have ht : (t+7)+12=tau-2 := by omega
    rw [ht] at h
    exact h
  obtain ⟨hwidth,hdigits⟩ := canonical_unique hactual hprevious
  rw [hwidth] at houtmap hdigits
  have hK : 20<K := by
    have hw := frame.width_RS
    omega
  have hcolumns : ∀ j, j<K → columnSum out K j=columnSum previous K j := by
    intro j hj
    simp only [columnSum,reflected]
    rw [hdigits j hj,hdigits (K-1-j) (by omega)]
  have hprevious19 : columnSum previous K 19=18 := by
    rw [← hcolumns 19 (by omega),houtmap 19 (by omega)]
    exact edge.2.2.1
  have hprevious20 : 11≤columnSum previous K 20 := by
    rw [← hcolumns 20 (by omega),houtmap 20 (by omega)]
    exact edge.2.2.2
  have ha := canonical_admissible _ _ _ hprevious
  have hG19 : 17≤columnSum g W 19 := by
    have h := ordinary_adjacent_emission (columnSum previous K) K 18 ha growing.mode
      (by omega) (by omega)
      (by simpa only [Nat.reduceAdd] using (show columnSum previous K 19≠9 by omega))
    have hb := ha.2.2.1 18 (by omega)
    simp only [Nat.reduceAdd] at h
    rw [hmap 19 (by omega),hprevious19] at h
    simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at h
    omega
  have hG20 : 11≤columnSum g W 20 := by
    have h := ordinary_adjacent_emission (columnSum previous K) K 19 ha growing.mode
      (by omega) (by rw [hprevious19]; decide)
      (by simpa only [Nat.reduceAdd] using (show columnSum previous K 20≠9 by omega))
    have hb := ha.2.2.1 20 (by omega)
    simp only [Nat.reduceAdd] at h
    rw [hmap 20 (by omega),hprevious19] at h
    simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at h
    omega
  have hga := canonical_admissible _ _ _ segment0.incoming
  have hlow := (first_hit_k1_entry_restrictions tau W F g final segment0).low_output
  have hbound19 := hga.2.2.1 19 (by omega)
  have hbound20 := hga.2.2.1 20 (by omega)
  have hweight := growing_low_ordinary_weight_bound (columnSum g W) W 19
    hga hlow (by omega) (by omega) (by change columnSum g W 20≠9; omega)
  simp only [Nat.reduceAdd] at hweight
  unfold digitWeight at hweight
  omega

private theorem original_twenty_two_contact_impossible
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hinside : 23<L)
    (run : ∀ m, 16≤m → m<22 → columnSum e L m=9)
    (hF22 : columnSum f L 22=9) (hE22 : columnSum e L 22=9)
    (hFcarry : carry (columnSum f L) 22=1)
    (hFback : carry (columnSum f L) (L-23)=0)
    (hEback : carry (columnSum e L) (L-23)=0) : False := by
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
  have hErun : ∀ m, 12≤m → m<23 → columnSum e L m=9 := by
    intro m hm hmk
    by_cases h12 : m=12
    · simpa only [h12] using hE12
    by_cases h13 : m=13
    · simpa only [h13] using hE13
    by_cases h14 : m=14
    · simpa only [h14] using hE14
    by_cases h15 : m=15
    · simpa only [h15] using hE15
    by_cases h22 : m=22
    · simpa only [h22] using hE22
    exact run m (by omega) (by omega)
  have hI11 : columnSum i L 11=9 :=
    (eleven hi7 hi8 hi9).incoming_eleventh.2.1
  have hL : 24<L := by
    by_cases heq : L=24
    · have hreflect := base.admissible_I.2.2.2.1 11 (by omega)
      have hindex : L-1-11=12 := by omega
      rw [hindex,hI11,hi12] at hreflect
      omega
    · omega
  have hpositive : 1≤columnSum e L 23 :=
    (twentyTwoContactPrior% following_contact_positive) (columnSum f L) (columnSum e L) L 22
      base.admissible_F base.mode_F base.map_FE hinside hF22 hFcarry hFback
  obtain ⟨hCblock,hCright⟩ := (twentyTwoModePrior% contact_twenty_two_buffer)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    L N M V base.admissible_E base.admissible_A base.admissible_P
    frame.width_EA frame.width_AP frame.width_PC
    frame.mode_E frame.mode_A frame.mode_P frame.map_EA frame.map_AP frame.map_PC
    hL hA12 hP12 hC12 hEback hErun hpositive
  exact original_twenty_two_buffer_impossible tau W F t V W0
    gFinal final c s segment0 same time0
    (by
      have hw1 := frame.width_EA
      have hw2 := frame.width_AP
      have hw3 := frame.width_PC
      omega) hC10 hC11 hCblock hCright

def OriginalNineRunTwentyTwoLowContactHistory
    (tau W t tI L N M V K0 W0 v : Nat)
    (gFinal i h g f e a p c s : Nat → Nat) : Prop :=
  OriginalNineRunTwentyTwoModeHistory tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s ∧
  ∃ k, ( (((16≤k ∧ k+1<L ∧ ((columnSum i L) k=12 ∨ (columnSum i L) k=13 ∨ (columnSum i L) k=14) ∧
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

theorem original_nine_run_twenty_two_low_contact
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
    OriginalNineRunTwentyTwoLowContactHistory tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s := by
  have old := original_nine_run_twenty_two_mode tau W F t tI L N M V K0 W0 v
    gFinal final i h g f e a p c s segment0 frame time0 history
    hi7 hi8 hi9 hi12 hi13
  obtain ⟨k,saved⟩ := old.2
  have retained := saved
  have selected := saved.1.1.1
  rcases selected with ⟨_hk16,hkL,hexit,_hIL,_hHL,_hGL,hFL,
    _hIR,_hHR,_hGR,_hFR,_hER,run,_even,contact13,contact14,contact12⟩
  refine ⟨old,k,retained,?_⟩
  intro hk
  rcases hk with rfl
  have conclude
      (hF22 : columnSum f L 22=9) (hE22 : columnSum e L 22=9)
      (hFback : carry (columnSum f L) (L-23)=0)
      (hEback : carry (columnSum e L) (L-23)=0) : False :=
    original_twenty_two_contact_impossible
      tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
      segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hkL
      (fun m hm hmk => (run m hm hmk).2.2.2.2)
      hF22 hE22 hFL hFback hEback
  have hnot13 : columnSum i L 22≠13 := by
    intro h13
    obtain ⟨_hh,_hg,hf,he,_ir,_hr,_gr,fr,er⟩ := contact13 h13
    exact conclude hf he fr er
  have hnot14 : columnSum i L 22≠14 := by
    intro h14
    obtain ⟨_hh,_hg,hf,he,_ir,_hr,_gr,fr,er⟩ := contact14 h14
    exact conclude hf he fr er
  have hI12 : columnSum i L 22=12 := by
    rcases hexit with h12 | h13 | h14
    · exact h12
    · exact False.elim (hnot13 h13)
    · exact False.elim (hnot14 h14)
  rcases contact12 hI12 with h9 | h10 | h11 | h12G
  · obtain ⟨_hh,_hg,hf,he,_ir,_hr,_gr,fr,er⟩ := h9
    exact False.elim (conclude hf he fr er)
  · exact ⟨hI12,Or.inl h10.2.1⟩
  · exact ⟨hI12,Or.inr (Or.inl h11.2.1)⟩
  · exact ⟨hI12,Or.inr (Or.inr h12G.2.1)⟩

theorem original_firstp_nine_run_twenty_two_low_contact
    (tau W F P V R S v : Nat) (g final p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : FirstPHighReturnOriginalSuccessorHistory (tau-19) P V R S v p c s) :
    OriginalFirstHitFirstFamilyLink tau W F P V R S v g final p c s ∧
    ∃ e a U N, (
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
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s) := by
  have previous := original_firstp_nine_run_twenty_two_mode
    tau W F P V R S v g final p c s segment0 old
  obtain ⟨linked,e,a,U,N,saved⟩ := previous
  have retained := saved
  rcases saved with ⟨⟨⟨⟨ht,_hage,_htime,frame,_eighth,_successor⟩,_prior⟩,_below⟩,_mode⟩
  refine ⟨linked,e,a,U,N,retained,?_⟩
  intro tI i h q f history hi7 hi8 hi9 hi12 hi13
  exact original_nine_run_twenty_two_low_contact
    tau W F ((tau-19)-2) tI U N P V R S v g final i h q f e a p c s
    segment0 frame (by omega) history hi7 hi8 hi9 hi12 hi13

end CapActualFirstHitNineRunTwentyTwoContactObstruction

#print axioms CapActualFirstHitNineRunTwentyTwoContactObstruction.original_nine_run_twenty_two_low_contact
#print axioms CapActualFirstHitNineRunTwentyTwoContactObstruction.original_firstp_nine_run_twenty_two_low_contact
