import Lean
import P196.CapActualFirstHitNineRunTwentyFourExitObstruction
import P196.Actual196OneGrowthFirstHitPreimage

/-! The SAME original k22 contact retains its final growing/source-nine mode.
The shorter boundary intervals reuse the previous exact scalar and forward
interfaces with their prior credit. Their right endpoints are reduced by one,
and the final argument excludes only the nongrowing predecessor of the original
GrowingLow witness. Accepted growing_preimage_second_high supplies the complete
remaining head-nine mode, without a new generic predecessor theorem.
All old contact and FirstP records remain; smaller exits and other k22 contacts
are untouched. No shifted FirstHit, early GrowingLow or suffix premise is used. -/
namespace CapActualFirstHitNineRunTwentyTwoContactMode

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

macro "twentyTwoLowPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196OneGrowthFirstHitPreimage
    (`Actual196OneGrowthFirstHitPreimage ++ n.getId)))

macro "twentyTwoContactPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyFourContactObstruction
    (`CapActualFirstHitNineRunTwentyFourContactObstruction ++ n.getId)))

private theorem contact_twenty_two_buffer
    (E A P C : Nat → Nat) (L N M V : Nat)
    (haE : Admissible L E) (haA : Admissible N A) (haP : Admissible M P)
    (hEA : L+1=N) (hAP : N+1=M) (hPC : M+1=V)
    (hmE : carry E L=1) (hmA : carry A N=1) (hmP : carry P M=1)
    (mapEA : ∀ j, j<N → nextColumns E L j=A j)
    (mapAP : ∀ j, j<M → nextColumns A N j=P j)
    (mapPC : ∀ j, j<V → nextColumns P M j=C j)
    (hL : 24<L) (hA12 : A 12=18) (hP12 : P 12=18) (hC12 : C 12=18)
    (hback : carry E (L-23)=0)
    (h9 : ∀ j, 12≤j → j<23 → E j=9)
    (hpositive : 1≤E 23) :
    (∀ j, 12≤j → j<23 → C j=18) ∧ 10≤C 23 := by
  have hA := (topExitLengthPrior% nine_interval_to_eighteen) E A L N 23
    haE hEA hmE mapEA (by decide) hL hA12 hback h9
  have hP := (topExitLengthPrior% growing_eighteen_interval) A P N M 23
    haA hAP hmA mapAP (by omega) hP12 hA
  have hC := (topExitLengthPrior% growing_eighteen_interval) P C M V 23
    haP hPC hmP mapPC (by omega) hC12 hP
  have hEr := (folded_carry_transition E L 23 (by omega) haE.2.2.2.1).2
  rw [hback] at hEr
  have hsmall : E 23≤9 := by omega
  have hforward23 : carry E 22=0 := by
    have hb := carry_bounded E L haE.2.2.1 22 (by omega)
    have he := folded_emission_overflow E L 22 (by omega) hmE
    rw [mapEA 22 (by omega),hA 22 (by decide) (by decide),
      h9 22 (by decide) (by decide)] at he
    have hdigit : extended E L (L-22)≤9 := by
      rw [extended,if_pos (by omega),output]
      have hm := Nat.mod_lt (E (L-22)+carry E (L-22)) (by decide : 0<10)
      omega
    by_cases hz : carry E 22=0
    · exact hz
    · have hone : carry E 22=1 := by omega
      rw [hone] at he
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      omega
  have hforward24 : carry E 23=0 := by
    change (E 22+carry E 22)/10=0
    rw [h9 22 (by decide) (by decide),hforward23]
    all_goals decide +kernel
  have hmirror := haE.2.2.2.1 22 (by omega)
  have hmirrorIndex : L-1-22=L-23 := by omega
  rw [hmirrorIndex] at hmirror
  have heA := folded_emission_overflow E L 23 (by omega) hmE
  rw [mapEA 23 (by omega),hforward24,extended,if_pos (by omega),output,
    hback,← hmirror,h9 22 (by decide) (by decide)] at heA
  simp only [Nat.add_zero,Nat.reduceMod] at heA
  rw [Nat.mod_eq_of_lt (by omega)] at heA
  have hA24 : 10≤A 23 := by omega
  have hbA := haA.2.2.1 23 (by omega)
  have heP := ordinary_adjacent_emission A N 22 haA hmA
    (by omega) (by rw [hA 22 (by decide) (by decide)]; decide)
    (by change A 23≠9; omega)
  rw [mapAP (22+1) (by omega)] at heP
  simp only [Nat.reduceAdd,hA 22 (by decide) (by decide),
    digitWeight,Nat.reduceMod,Nat.reduceDiv] at heP
  have hP24 : 10≤P 23 := by omega
  have hbP := haP.2.2.1 23 (by omega)
  have heC := ordinary_adjacent_emission P M 22 haP hmP
    (by omega) (by rw [hP 22 (by decide) (by decide)]; decide)
    (by change P 23≠9; omega)
  rw [mapPC (22+1) (by omega)] at heC
  simp only [Nat.reduceAdd,hP 22 (by decide) (by decide),
    digitWeight,Nat.reduceMod,Nat.reduceDiv] at heC
  exact ⟨hC,by omega⟩

private theorem same_successor_twenty_two_seed
    (V W : Nat) (C B D R S : Nat → Nat)
    (frame : OriginalJZeroSuccessorFrame V W C B D R S)
    (hV : 25<V) (h10 : C 10=0) (h11 : C 11=10)
    (hblock : ∀ i, 12≤i → i<23 → C i=18)
    (hright : 10≤C 23) :
    S 0=10 ∧ S 4=11 ∧ S 12=13 ∧ S 13=15 ∧
    (∀ i, 14≤i → i≤21 → S i=18) := by
  have hB : ∀ i, 12≤i → i≤22 → B i=18 := by
    intro i hi hi38
    rw [← frame.map_CB i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) C V i frame.admissible_C
      frame.mode_C (by omega) (by omega)
    · by_cases hi12 : i=12
      · subst i
        simpa only [Nat.reduceSub,h11] using (show (10:Nat)≤10 by decide)
      · rw [hblock (i-1) (by omega) (by omega)]
        decide
    · exact hblock i hi (by omega)
    · by_cases hi23 : i=22
      · subst i
        exact hright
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
  have hD : ∀ i, 13≤i → i≤21 → D i=18 := by
    intro i hi hi37
    rw [← frame.map_BD i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) B V i frame.admissible_B
      frame.mode_B (by omega) (by omega)
    · rw [hB (i-1) (by omega) (by omega)]
      decide
    · exact hB i (by omega) (by omega)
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
  have hD23 : 17≤D 22 := by
    have hleft : 10≤B (22-1) := by
      change 10≤B 21
      rw [hB 21 (by decide) (by decide)]
      decide
    have hhere : 10≤B 22 := by
      rw [hB 22 (by decide) (by decide)]
      decide
    have lower := (twentyFourPrior% nongrowing_high_lower) B V 22
      frame.admissible_B frame.mode_B (by decide) (by omega) hleft hhere
    rw [frame.map_BD 22 (by omega),hB 22 (by decide) (by decide)] at lower
    omega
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
  refine ⟨hS0,?_,?_,?_,?_⟩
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

private theorem first_short_boundary
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 21<L) (hhead : q 0=1) (h13 : q 13=10) (h14 : q 14=15)
    (hblock : ∀ i, 15≤i → i≤21 → q i=18) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 14=11 ∧
    (iterPairs q L 3).2 15=17 ∧
    (∀ i, 16≤i → i≤20 → (iterPairs q L 3).2 i=18) ∧
    11≤(iterPairs q L 3).2 21 := by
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
  have hblock1 : ∀ i, 15≤i → i≤20 → q1 i=18 := by
    intro i hi hi35
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L i ha hmode0
      (by omega) (by omega)
    · by_cases hi15 : i=15
      · subst i
        simpa only [Nat.reduceSub,h14] using (show (10:Nat)≤15 by decide)
      · rw [hblock (i-1) (by omega) (by omega)]
        decide
    · exact hblock i hi (by omega)
    · rw [hblock (i+1) (by omega) (by omega)]
      decide
  have hright1 : 17≤q1 21 := by
    have h := (twentyFourPrior% nongrowing_high_lower) q L 21 ha hmode0 (by decide) (by omega)
      (by simp only [Nat.reduceSub]; rw [hblock 20 (by decide) (by decide)]; decide)
      (by rw [hblock 21 (by decide) (by decide)]; decide)
    change 2*q 21≤q1 21+19 at h
    rw [hblock 21 (by decide) (by decide)] at h
    omega
  have hfirst13 : q1 13≤2 := by
    have hl := carry_bounded q L ha.2.2.1 13 (by omega)
    have hr := carry_bounded q L ha.2.2.1 (L-1-13) (by omega)
    have he := folded_emission_no_overflow q L 13 (by omega) ha.2.2.2.1 hmode0
    change q1 13=(q 13+carry q 13)%10+(q 13+carry q (L-1-13))%10 at he
    rw [h13] at he
    have hm1 : (10+carry q 13)%10=carry q 13 := by omega
    have hm2 : (10+carry q (L-1-13))%10=carry q (L-1-13) := by omega
    rw [hm1,hm2] at he
    omega
  have hfirst14 : q1 14=12 := by
    have hl : carry q 14=1 :=
      (fortyExitPrior% high_forward_carry) q L 13 ha (by omega) (by omega)
    have hr : carry q (L-15)=1 :=
      (thirtyFourPrior% reverse_high_cell) q L 15 ha (by omega)
        (by rw [hblock 15 (by decide) (by decide)]; decide)
    have he := folded_emission_no_overflow q L 14 (by omega) ha.2.2.2.1 hmode0
    simp only [Nat.sub_sub,Nat.reduceAdd] at he
    change q1 14=(q 14+carry q 14)%10+(q 14+carry q (L-15))%10 at he
    rw [h14,hl,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hlarge1 : 10≤q1 14 := by omega
  have hsecond13 : q2 13≤6 := by
    have hl := carry_bounded q1 L ha1.2.2.1 13 (by omega)
    have hr := carry_bounded q1 L ha1.2.2.1 (L-1-13) (by omega)
    have he := folded_emission_no_overflow q1 L 13 (by omega) ha1.2.2.2.1 hmode1
    change q2 13=(q1 13+carry q1 13)%10+(q1 13+carry q1 (L-1-13))%10 at he
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hsmall2 : q2 14=5 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) q1 L 14 ha1 hmode1
      (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show q1 13≤8 by omega))
      (by rw [hblock1 15 (by decide) (by decide)]; decide)
    change q2 14=q1 14%10+(q1 14+1)%10 at he
    rw [hfirst14] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hblock2 : ∀ i, 15≤i → i≤20 → q2 i=18 := by
    intro i hi hi34
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L i ha1 hmode1
      (by omega) (by omega)
    · by_cases hi15 : i=15
      · subst i
        simpa only [Nat.reduceSub] using hlarge1
      · rw [hblock1 (i-1) (by omega) (by omega)]
        decide
    · exact hblock1 i hi (by omega)
    · by_cases hitop : i=20
      · subst i
        simpa only [Nat.reduceAdd] using (show 10≤q1 21 by omega)
      · rw [hblock1 (i+1) (by omega) (by omega)]
        decide
  have hright2 : 15≤q2 21 := by
    have h := (twentyFourPrior% nongrowing_high_lower) q1 L 21 ha1 hmode1 (by decide) (by omega)
      (by simp only [Nat.reduceSub]; rw [hblock1 20 (by decide) (by decide)]; decide)
      (by omega)
    change 2*q1 21≤q2 21+19 at h
    omega
  have hblock3 : ∀ i, 16≤i → i≤20 → q3 i=18 := by
    intro i hi hi33
    apply (fortyExitPrior% nongrowing_eighteen_cell) q2 L i ha2 hmode2
      (by omega) (by omega)
    · rw [hblock2 (i-1) (by omega) (by omega)]
      decide
    · exact hblock2 i (by omega) (by omega)
    · by_cases hitop : i=20
      · subst i
        simpa only [Nat.reduceAdd] using (show 10≤q2 21 by omega)
      · rw [hblock2 (i+1) (by omega) (by omega)]
        decide
  have hright3 : 11≤q3 21 := by
    have h := (twentyFourPrior% nongrowing_high_lower) q2 L 21 ha2 hmode2 (by decide) (by omega)
      (by simp only [Nat.reduceSub]; rw [hblock2 20 (by decide) (by decide)]; decide)
      (by omega)
    change 2*q2 21≤q3 21+19 at h
    omega
  have heleven : q3 14=11 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) q2 L 14 ha2 hmode2
      (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show q2 13≤8 by omega))
      (by rw [hblock2 15 (by decide) (by decide)]; decide)
    change q3 14=q2 14%10+(q2 14+1)%10 at he
    rw [hsmall2] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hseventeen : q3 15=17 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) q2 L 15 ha2 hmode2
      (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show q2 14≤8 by omega))
      (by rw [hblock2 16 (by decide) (by decide)]; decide)
    change q3 15=q2 15%10+(q2 15+1)%10 at he
    rw [hblock2 15 (by decide) (by decide)] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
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
  exact ⟨rfl,heleven,hseventeen,hblock3,hright3⟩

private theorem second_short_boundary
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 21<L) (hhead : q 0=1) (h15 : q 15=10) (h16 : q 16=17)
    (hblock : ∀ i, 17≤i → i≤20 → q i=18)
    (hright : 11≤q 21) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 16=7 ∧
    (∀ i, 17≤i → i≤19 → (iterPairs q L 3).2 i=18) ∧
    15≤(iterPairs q L 3).2 20 := by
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
  have hblock1 : ∀ i, 17≤i → i≤20 → q1 i=18 := by
    intro i hi hi30
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L i ha hmode0
      (by omega) (by omega)
    · by_cases hi17 : i=17
      · subst i
        simpa only [Nat.reduceSub,h16] using (show (10:Nat)≤17 by decide)
      · rw [hblock (i-1) (by omega) (by omega)]
        decide
    · exact hblock i hi (by omega)
    · by_cases hitop : i=20
      · subst i
        simpa only [Nat.reduceAdd] using (show 10≤q 21 by omega)
      · rw [hblock (i+1) (by omega) (by omega)]
        decide
  have hfirst15 : q1 15≤2 := by
    have hl := carry_bounded q L ha.2.2.1 15 (by omega)
    have hr := carry_bounded q L ha.2.2.1 (L-1-15) (by omega)
    have he := folded_emission_no_overflow q L 15 (by omega) ha.2.2.2.1 hmode0
    change q1 15=(q 15+carry q 15)%10+(q 15+carry q (L-1-15))%10 at he
    rw [h15] at he
    have hm1 : (10+carry q 15)%10=carry q 15 := by omega
    have hm2 : (10+carry q (L-1-15))%10=carry q (L-1-15) := by omega
    rw [hm1,hm2] at he
    omega
  have hfirst16 : q1 16=16 := by
    have hl : carry q 16=1 :=
      (fortyExitPrior% high_forward_carry) q L 15 ha (by omega) (by omega)
    have hr : carry q (L-17)=1 :=
      (thirtyFourPrior% reverse_high_cell) q L 17 ha (by omega)
        (by rw [hblock 17 (by decide) (by decide)]; decide)
    have he := folded_emission_no_overflow q L 16 (by omega) ha.2.2.2.1 hmode0
    simp only [Nat.sub_sub,Nat.reduceAdd] at he
    change q1 16=(q 16+carry q 16)%10+(q 16+carry q (L-17))%10 at he
    rw [h16,hl,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hlarge1 : 10≤q1 16 := by omega
  have hsecond15 : q2 15≤6 := by
    have hl := carry_bounded q1 L ha1.2.2.1 15 (by omega)
    have hr := carry_bounded q1 L ha1.2.2.1 (L-1-15) (by omega)
    have he := folded_emission_no_overflow q1 L 15 (by omega) ha1.2.2.2.1 hmode1
    change q2 15=(q1 15+carry q1 15)%10+(q1 15+carry q1 (L-1-15))%10 at he
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hsecond16 : q2 16=13 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) q1 L 16 ha1 hmode1
      (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show q1 15≤8 by omega))
      (by rw [hblock1 17 (by decide) (by decide)]; decide)
    change q2 16=q1 16%10+(q1 16+1)%10 at he
    rw [hfirst16] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hlarge2 : 10≤q2 16 := by omega
  have hblock2 : ∀ i, 17≤i → i≤19 → q2 i=18 := by
    intro i hi hi29
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L i ha1 hmode1
      (by omega) (by omega)
    · by_cases hi17 : i=17
      · subst i
        simpa only [Nat.reduceSub] using hlarge1
      · rw [hblock1 (i-1) (by omega) (by omega)]
        decide
    · exact hblock1 i hi (by omega)
    · rw [hblock1 (i+1) (by omega) (by omega)]
      decide
  have hright2 : 17≤q2 20 := by
    have h := (twentyFourPrior% nongrowing_high_lower) q1 L 20 ha1 hmode1 (by decide) (by omega)
      (by simp only [Nat.reduceSub]; rw [hblock1 19 (by decide) (by decide)]; decide)
      (by rw [hblock1 20 (by decide) (by decide)]; decide)
    change 2*q1 20≤q2 20+19 at h
    rw [hblock1 20 (by decide) (by decide)] at h
    omega
  have hblock3 : ∀ i, 17≤i → i≤19 → q3 i=18 := by
    intro i hi hi28
    apply (fortyExitPrior% nongrowing_eighteen_cell) q2 L i ha2 hmode2
      (by omega) (by omega)
    · by_cases hi17 : i=17
      · subst i
        simpa only [Nat.reduceSub] using hlarge2
      · rw [hblock2 (i-1) (by omega) (by omega)]
        decide
    · exact hblock2 i hi (by omega)
    · by_cases hitop : i=19
      · subst i
        simpa only [Nat.reduceAdd] using (show 10≤q2 20 by omega)
      · rw [hblock2 (i+1) (by omega) (by omega)]
        decide
  have hright3 : 15≤q3 20 := by
    have h := (twentyFourPrior% nongrowing_high_lower) q2 L 20 ha2 hmode2 (by decide) (by omega)
      (by simp only [Nat.reduceSub]; rw [hblock2 19 (by decide) (by decide)]; decide)
      (by omega)
    change 2*q2 20≤q3 20+19 at h
    omega
  have hthird16 : q3 16=7 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) q2 L 16 ha2 hmode2
      (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show q2 15≤8 by omega))
      (by rw [hblock2 17 (by decide) (by decide)]; decide)
    change q3 16=q2 16%10+(q2 16+1)%10 at he
    rw [hsecond16] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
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
  exact ⟨rfl,hthird16,hblock3,hright3⟩

private theorem last_short_boundary
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 20<L) (hhead : q 0=1) (h17 : q 17=16)
    (hblock : ∀ i, 18≤i → i≤19 → q i=18)
    (hright : 15≤q 20) :
    (iterPairs q L 3).1=L ∧ 17≤(iterPairs q L 3).2 18 ∧
    17≤(iterPairs q L 3).2 19 := by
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
  have hblock1 : ∀ i, 18≤i → i≤19 → q1 i=18 := by
    intro i hi hi23
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L i ha hmode0
      (by omega) (by omega)
    · by_cases hi18 : i=18
      · subst i
        simpa only [Nat.reduceSub,h17] using (show (10:Nat)≤16 by decide)
      · rw [hblock (i-1) (by omega) (by omega)]
        decide
    · exact hblock i hi (by omega)
    · by_cases hitop : i=19
      · subst i
        simpa only [Nat.reduceAdd] using (show 10≤q 20 by omega)
      · rw [hblock (i+1) (by omega) (by omega)]
        decide
  have hright1 : 11≤q1 20 := by
    have h := (twentyFourPrior% nongrowing_high_lower) q L 20 ha hmode0 (by decide) (by omega)
      (by simp only [Nat.reduceSub]; rw [hblock 19 (by decide) (by decide)]; decide)
      (by omega)
    change 2*q 20≤q1 20+19 at h
    omega
  have hlarge1 : 10≤q1 17 := by
    have hl := carry_bounded q L ha.2.2.1 17 (by omega)
    have hr : carry q (L-18)=1 :=
      (thirtyFourPrior% reverse_high_cell) q L 18 ha (by omega)
        (by rw [hblock 18 (by decide) (by decide)]; decide)
    have he := folded_emission_no_overflow q L 17 (by omega) ha.2.2.2.1 hmode0
    simp only [Nat.sub_sub,Nat.reduceAdd] at he
    change q1 17=(q 17+carry q 17)%10+(q 17+carry q (L-18))%10 at he
    rw [h17,hr] at he
    have hm : (16+carry q 17)%10=6+carry q 17 := by omega
    rw [hm] at he
    simp only [Nat.reduceAdd,Nat.reduceMod] at he
    omega
  have hblock2 : ∀ i, 18≤i → i≤19 → q2 i=18 := by
    intro i hi hi22
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L i ha1 hmode1
      (by omega) (by omega)
    · by_cases hi18 : i=18
      · subst i
        simpa only [Nat.reduceSub] using hlarge1
      · rw [hblock1 (i-1) (by omega) (by omega)]
        decide
    · exact hblock1 i hi (by omega)
    · by_cases hitop : i=19
      · subst i
        simpa only [Nat.reduceAdd] using (show 10≤q1 20 by omega)
      · rw [hblock1 (i+1) (by omega) (by omega)]
        decide
  have hleft : 17≤q3 18 := by
    have hl := carry_bounded q2 L ha2.2.2.1 18 (by omega)
    have hr : carry q2 (L-19)=1 :=
      (thirtyFourPrior% reverse_high_cell) q2 L 19 ha2 (by omega)
        (by rw [hblock2 19 (by decide) (by decide)]; decide)
    have he := folded_emission_no_overflow q2 L 18 (by omega) ha2.2.2.2.1 hmode2
    simp only [Nat.sub_sub,Nat.reduceAdd] at he
    change q3 18=(q2 18+carry q2 18)%10+(q2 18+carry q2 (L-19))%10 at he
    rw [hblock2 18 (by decide) (by decide),hr] at he
    have hm : (18+carry q2 18)%10=8+carry q2 18 := by omega
    rw [hm] at he
    simp only [Nat.reduceAdd,Nat.reduceMod] at he
    omega
  have hright3 : 17≤q3 19 := by
    have h := (twentyFourPrior% nongrowing_high_lower) q2 L 19 ha2 hmode2 (by decide) (by omega)
      (by simp only [Nat.reduceSub]; rw [hblock2 18 (by decide) (by decide)]; decide)
      (by rw [hblock2 19 (by decide) (by decide)]; decide)
    change 2*q2 19≤q3 19+19 at h
    rw [hblock2 19 (by decide) (by decide)] at h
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
  exact ⟨rfl,hleft,hright3⟩

private theorem original_twenty_two_buffer_forces_growing
    (tau W F t V W0 : Nat) (g final c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (same : SameCOriginalSuccessorFrame t V W0 c s)
    (htime : t+21=tau) (hV : 25<V)
    (h10 : columnSum c V 10=0)
    (h11 : columnSum c V 11=10)
    (hblock : ∀ j, 12≤j → j<23 → columnSum c V j=18)
    (hright : 10≤columnSum c V 23) :
    ∃ previous K,
      Canonical (orbit 196 (tau-2)) previous K ∧ K+1=W ∧
      (∀ j, j<W → nextColumns (columnSum previous K) K j=columnSum g W j) ∧
      GrowingEarlier W K previous g ∧
      17≤columnSum previous K 18 ∧ 17≤columnSum previous K 19 := by
  obtain ⟨hs,terminal,b,d,r,_hterminal,_hb,_hd,_hr,hrep,frame⟩ := same
  have hterminal10 : columnSum terminal V 10=0 :=
    (hrep 10 (by omega)).trans h10
  have hterminal11 : columnSum terminal V 11=10 :=
    (hrep 11 (by omega)).trans h11
  have hterminalBlock : ∀ j, 12≤j → j<23 → columnSum terminal V j=18 := by
    intro j hj hj38
    rw [hrep j (by omega)]
    exact hblock j hj hj38
  have hterminalRight : 10≤columnSum terminal V 23 := by
    rw [hrep 23 (by omega)]
    exact hright
  obtain ⟨hS0,hS4,hS12,hS13,hSBlock⟩ := same_successor_twenty_two_seed V W0
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W0) frame hV hterminal10 hterminal11 hterminalBlock hterminalRight
  obtain ⟨hS1,hS2,hS3⟩ := (thirtyFourPrior% same_successor_front) V W0
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W0) frame
  let Q := columnSum s W0
  let K := W0+1
  have hK : K=V+2 := by
    have hw := frame.width_RS
    dsimp [K]
    omega
  have hmodeS : carry Q W0=1 :=
    OverflowNormalizationNine.outer_large_overflow Q W0 frame.admissible_S (by change 10≤columnSum s W0 0; omega)
  have hwS : nextWidth Q W0=K := by
    simp only [nextWidth,hmodeS,if_neg (show (1:Nat)≠0 by decide),K]
  have hSfirst : carry Q 1=1 := by
    change (columnSum s W0 0+0)/10=1
    rw [hS0]
    all_goals decide +kernel
  have hQ0 : nextColumns Q W0 0=1 := by
    have he := next_column_overflow_outer Q W0 frame.admissible_S.1 hmodeS
    rw [hSfirst] at he
    change nextColumns Q W0 0+10*1=columnSum s W0 0+1 at he
    rw [hS0] at he
    omega
  have hQ1 : nextColumns Q W0 1=5 := by
    have hq0 : Q 0=10 := hS0
    have hq1 : Q 1=4 := hS1
    have he := ordinary_adjacent_emission Q W0 0 frame.admissible_S hmodeS
      (by have hw := frame.width_RS; omega)
      (by rw [hq0]; decide)
      (by simpa only [Nat.reduceAdd,hq1] using (show (4:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hq0,hq1,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hQ2 : nextColumns Q W0 2=9 := by
    have hq1 : Q 1=4 := hS1
    have hq2 : Q 2=14 := hS2
    have he := ordinary_adjacent_emission Q W0 1 frame.admissible_S hmodeS
      (by have hw := frame.width_RS; omega)
      (by rw [hq1]; decide)
      (by simpa only [Nat.reduceAdd,hq2] using (show (14:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hq1,hq2,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hQ3 : nextColumns Q W0 3=12 := by
    have hq2 : Q 2=14 := hS2
    have hq3 : Q 3=16 := hS3
    have he := ordinary_adjacent_emission Q W0 2 frame.admissible_S hmodeS
      (by have hw := frame.width_RS; omega)
      (by rw [hq2]; decide)
      (by simpa only [Nat.reduceAdd,hq3] using (show (16:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hq2,hq3,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hQ4 : nextColumns Q W0 4=9 := by
    have hq3 : Q 3=16 := hS3
    have hq4 : Q 4=11 := hS4
    have he := ordinary_adjacent_emission Q W0 3 frame.admissible_S hmodeS
      (by have hw := frame.width_RS; omega)
      (by rw [hq3]; decide)
      (by simpa only [Nat.reduceAdd,hq4] using (show (11:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hq3,hq4,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hQ13 : nextColumns Q W0 13=10 := by
    have hq12 : Q 12=13 := hS12
    have hq13 : Q 13=15 := hS13
    have he := ordinary_adjacent_emission Q W0 12 frame.admissible_S hmodeS
      (by have hw := frame.width_RS; omega)
      (by rw [hq12]; decide)
      (by simpa only [Nat.reduceAdd,hq13] using (show (15:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hq12,hq13,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hQ14 : nextColumns Q W0 14=15 := by
    have hq13 : Q 13=15 := hS13
    have hq14 : Q 14=18 := hSBlock 14 (by decide) (by decide)
    have he := ordinary_adjacent_emission Q W0 13 frame.admissible_S hmodeS
      (by have hw := frame.width_RS; omega)
      (by rw [hq13]; decide)
      (by simpa only [Nat.reduceAdd,hq14] using (show (18:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hq13,hq14,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hQBlock : ∀ j, 15≤j → j≤21 → nextColumns Q W0 j=18 := by
    have hp := (topExitWidthPrior% eighteen_iter_width_interval) Q W0 14 21 1
      frame.admissible_S (by have hw := frame.width_RS; omega) hSBlock
    simp only [iterPairs,hwS] at hp
    intro j hj hj34
    exact hp.2 j (by omega) (by dsimp [K]; omega)
  have hscan : Canonical (value s W0) s W0 :=
    ⟨hs.1,hs.2.1,hs.2.2.1,rfl⟩
  obtain ⟨f,hf,hFrep⟩ := iterPairs_representation (value s W0) s Q W0 1
    hscan (fun _ _ => rfl)
  have hiter1 : iterPairs Q W0 1=(K,nextColumns Q W0) := by
    change (nextWidth Q W0,nextColumns Q W0)=(K,nextColumns Q W0)
    rw [hwS]
  rw [hiter1] at hf hFrep
  have hfActual : Canonical (orbit 196 (t+8)) f K := by
    have h := hf
    rw [hs.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hfa : Admissible K (columnSum f K) := canonical_admissible _ _ _ hfActual
  have hF0 : columnSum f K 0=1 := by
    rw [hFrep 0 (by omega)]
    exact hQ0
  have hF1 : columnSum f K 1=5 := by
    rw [hFrep 1 (by omega)]
    exact hQ1
  have hF2 : columnSum f K 2=9 := by
    rw [hFrep 2 (by omega)]
    exact hQ2
  have hF3 : columnSum f K 3=12 := by
    rw [hFrep 3 (by omega)]
    exact hQ3
  have hF4 : columnSum f K 4=9 := by
    rw [hFrep 4 (by omega)]
    exact hQ4
  have hF13 : columnSum f K 13=10 := by
    rw [hFrep 13 (by omega)]
    exact hQ13
  have hF14 : columnSum f K 14=15 := by
    rw [hFrep 14 (by omega)]
    exact hQ14
  have hFBlock : ∀ j, 15≤j → j≤21 → columnSum f K j=18 := by
    intro j hj hj34
    rw [hFrep j (by omega)]
    exact hQBlock j hj hj34
  obtain ⟨hthreeWidth,hthree14,hthree15,hthreeBlock,hthreeRight⟩ := first_short_boundary
    (columnSum f K) K hfa (by omega) hF0 hF13 hF14 hFBlock
  have hthreeHead := ((thirtyFourPrior% three_nongrowing_front)
    (columnSum f K) K hfa (by omega) hF0 hF1 hF2 hF3).2
  have hthreeSecond := ((twentySixPrior% three_nongrowing_second)
    (columnSum f K) K hfa (by omega) hF0 hF1 hF2 hF3 hF4).2
  have hfCan : Canonical (value f K) f K :=
    ⟨hfActual.1,hfActual.2.1,hfActual.2.2.1,rfl⟩
  obtain ⟨z,hz,hZrep⟩ := iterPairs_representation (value f K) f (columnSum f K) K 3
    hfCan (fun _ _ => rfl)
  rw [hthreeWidth] at hz hZrep
  have hzActual : Canonical (orbit 196 (t+11)) z K := by
    have h := hz
    rw [hfActual.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hza : Admissible K (columnSum z K) := canonical_admissible _ _ _ hzActual
  have hZ0 : columnSum z K 0=10 := by
    rw [hZrep 0 (by omega)]
    exact hthreeHead
  have hZ1 : columnSum z K 1=5 := by
    rw [hZrep 1 (by omega)]
    exact hthreeSecond
  have hZ14 : columnSum z K 14=11 := by
    rw [hZrep 14 (by omega)]
    exact hthree14
  have hZ15 : columnSum z K 15=17 := by
    rw [hZrep 15 (by omega)]
    exact hthree15
  have hZBlock : ∀ j, 16≤j → j≤20 → columnSum z K j=18 := by
    intro j hj hj31
    rw [hZrep j (by omega)]
    exact hthreeBlock j hj hj31
  have hZ22 : 11≤columnSum z K 21 := by
    rw [hZrep 21 (by omega)]
    exact hthreeRight
  let J := K+1
  have hJ : J=V+3 := by dsimp [J]; omega
  have hmodeZ : carry (columnSum z K) K=1 :=
    OverflowNormalizationNine.outer_large_overflow (columnSum z K) K hza (by omega)
  have hwZ : nextWidth (columnSum z K) K=J := by
    simp only [nextWidth,hmodeZ,if_neg (show (1:Nat)≠0 by decide),J]
  have hZfirst : carry (columnSum z K) 1=1 := by
    change (columnSum z K 0+0)/10=1
    rw [hZ0]
    all_goals decide +kernel
  have hY0 : nextColumns (columnSum z K) K 0=1 := by
    have he := next_column_overflow_outer (columnSum z K) K hza.1 hmodeZ
    rw [hZfirst,hZ0] at he
    omega
  have hY1 : nextColumns (columnSum z K) K 1=6 := by
    have he := ordinary_adjacent_emission (columnSum z K) K 0 hza hmodeZ
      (by omega) (by rw [hZ0]; decide)
      (by simpa only [Nat.reduceAdd,hZ1] using (show (5:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hZ0,hZ1,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hY15 : nextColumns (columnSum z K) K 15=10 := by
    have he := ordinary_adjacent_emission (columnSum z K) K 14 hza hmodeZ
      (by omega) (by rw [hZ14]; decide)
      (by simpa only [Nat.reduceAdd,hZ15] using (show (17:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hZ14,hZ15,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hY16 : nextColumns (columnSum z K) K 16=17 := by
    have hZ16 : columnSum z K 16=18 := hZBlock 16 (by decide) (by decide)
    have he := ordinary_adjacent_emission (columnSum z K) K 15 hza hmodeZ
      (by omega) (by rw [hZ15]; decide)
      (by simpa only [Nat.reduceAdd,hZ16] using (show (18:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hZ15,hZ16,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hYBlock : ∀ j, 17≤j → j≤20 → nextColumns (columnSum z K) K j=18 := by
    have hp := (topExitWidthPrior% eighteen_iter_width_interval) (columnSum z K) K 16 20 1
      hza (by omega) hZBlock
    simp only [iterPairs,hwZ] at hp
    intro j hj hj31
    exact hp.2 j (by omega) (by dsimp [J]; omega)
  have hY22 : 11≤nextColumns (columnSum z K) K 21 := by
    have hZ21 : columnSum z K 20=18 := hZBlock 20 (by decide) (by decide)
    have hb := hza.2.2.1 21 (by omega)
    have he := ordinary_adjacent_emission (columnSum z K) K 20 hza hmodeZ
      (by omega) (by rw [hZ21]; decide)
      (by simpa only [Nat.reduceAdd] using (show columnSum z K 21≠9 by omega))
    simp only [Nat.reduceAdd,hZ21,digitWeight,Nat.reduceMod,Nat.reduceDiv] at he
    omega
  have hzCan : Canonical (value z K) z K :=
    ⟨hzActual.1,hzActual.2.1,hzActual.2.2.1,rfl⟩
  obtain ⟨y,hy,hYrep⟩ := iterPairs_representation (value z K) z (columnSum z K) K 1
    hzCan (fun _ _ => rfl)
  have hiterZ1 : iterPairs (columnSum z K) K 1=(J,nextColumns (columnSum z K) K) := by
    change (nextWidth (columnSum z K) K,nextColumns (columnSum z K) K)=
      (J,nextColumns (columnSum z K) K)
    rw [hwZ]
  rw [hiterZ1] at hy hYrep
  have hyActual : Canonical (orbit 196 (t+12)) y J := by
    have h := hy
    rw [hzActual.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hya : Admissible J (columnSum y J) := canonical_admissible _ _ _ hyActual
  have hYactual0 : columnSum y J 0=1 := by
    rw [hYrep 0 (by omega)]
    exact hY0
  have hYactual1 : columnSum y J 1=6 := by
    rw [hYrep 1 (by omega)]
    exact hY1
  have hYactual15 : columnSum y J 15=10 := by
    rw [hYrep 15 (by omega)]
    exact hY15
  have hYactual16 : columnSum y J 16=17 := by
    rw [hYrep 16 (by omega)]
    exact hY16
  have hYactualBlock : ∀ j, 17≤j → j≤20 → columnSum y J j=18 := by
    intro j hj hj31
    rw [hYrep j (by omega)]
    exact hYBlock j hj hj31
  have hYactual22 : 11≤columnSum y J 21 := by
    rw [hYrep 21 (by omega)]
    exact hY22
  obtain ⟨hnextThreeWidth,hnextThree16,hnextThreeBlock,hnextThreeRight⟩ :=
    second_short_boundary
      (columnSum y J) J hya (by omega) hYactual0 hYactual15 hYactual16
      hYactualBlock hYactual22
  have hnextThreeHead := ((twentySixPrior% one_six_three_head)
    (columnSum y J) J hya (by omega) hYactual0 hYactual1).2
  have hyCan : Canonical (value y J) y J :=
    ⟨hyActual.1,hyActual.2.1,hyActual.2.2.1,rfl⟩
  obtain ⟨x,hx,hXrep⟩ := iterPairs_representation (value y J) y (columnSum y J) J 3
    hyCan (fun _ _ => rfl)
  rw [hnextThreeWidth] at hx hXrep
  have hxActual : Canonical (orbit 196 (t+15)) x J := by
    have h := hx
    rw [hyActual.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hxa : Admissible J (columnSum x J) := canonical_admissible _ _ _ hxActual
  have hX0 : columnSum x J 0=10 := by
    rw [hXrep 0 (by omega)]
    exact hnextThreeHead
  have hX16 : columnSum x J 16=7 := by
    rw [hXrep 16 (by omega)]
    exact hnextThree16
  have hXBlock : ∀ j, 17≤j → j≤19 → columnSum x J j=18 := by
    intro j hj hj28
    rw [hXrep j (by omega)]
    exact hnextThreeBlock j hj hj28
  have hX21 : 15≤columnSum x J 20 := by
    rw [hXrep 20 (by omega)]
    exact hnextThreeRight
  let O := J+1
  have hO : O=V+4 := by dsimp [O]; omega
  have hmodeX : carry (columnSum x J) J=1 :=
    OverflowNormalizationNine.outer_large_overflow (columnSum x J) J hxa (by omega)
  have hwX : nextWidth (columnSum x J) J=O := by
    simp only [nextWidth,hmodeX,if_neg (show (1:Nat)≠0 by decide),O]
  have hXfirst : carry (columnSum x J) 1=1 := by
    change (columnSum x J 0+0)/10=1
    rw [hX0]
    all_goals decide +kernel
  have hW0 : nextColumns (columnSum x J) J 0=1 := by
    have he := next_column_overflow_outer (columnSum x J) J hxa.1 hmodeX
    rw [hXfirst,hX0] at he
    omega
  have hW17 : nextColumns (columnSum x J) J 17=16 := by
    have hX17 : columnSum x J 17=18 := hXBlock 17 (by decide) (by decide)
    have he := ordinary_adjacent_emission (columnSum x J) J 16 hxa hmodeX
      (by omega) (by rw [hX16]; decide)
      (by simpa only [Nat.reduceAdd,hX17] using (show (18:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hX16,hX17,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hWBlock : ∀ j, 18≤j → j≤19 → nextColumns (columnSum x J) J j=18 := by
    have hp := (topExitWidthPrior% eighteen_iter_width_interval) (columnSum x J) J 17 19 1
      hxa (by omega) hXBlock
    simp only [iterPairs,hwX] at hp
    intro j hj hj24
    exact hp.2 j (by omega) (by dsimp [O]; omega)
  have hW21 : 15≤nextColumns (columnSum x J) J 20 := by
    have hX20 : columnSum x J 19=18 := hXBlock 19 (by decide) (by decide)
    have hb := hxa.2.2.1 20 (by omega)
    have he := ordinary_adjacent_emission (columnSum x J) J 19 hxa hmodeX
      (by omega) (by rw [hX20]; decide)
      (by simpa only [Nat.reduceAdd] using (show columnSum x J 20≠9 by omega))
    simp only [Nat.reduceAdd,hX20,digitWeight,Nat.reduceMod,Nat.reduceDiv] at he
    omega
  have hxCan : Canonical (value x J) x J :=
    ⟨hxActual.1,hxActual.2.1,hxActual.2.2.1,rfl⟩
  obtain ⟨w,hw,hWrep⟩ := iterPairs_representation (value x J) x (columnSum x J) J 1
    hxCan (fun _ _ => rfl)
  have hiterX1 : iterPairs (columnSum x J) J 1=(O,nextColumns (columnSum x J) J) := by
    change (nextWidth (columnSum x J) J,nextColumns (columnSum x J) J)=
      (O,nextColumns (columnSum x J) J)
    rw [hwX]
  rw [hiterX1] at hw hWrep
  have hwActual : Canonical (orbit 196 (t+16)) w O := by
    have h := hw
    rw [hxActual.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hwa : Admissible O (columnSum w O) := canonical_admissible _ _ _ hwActual
  have hWactual0 : columnSum w O 0=1 := by
    rw [hWrep 0 (by omega)]
    exact hW0
  have hWactual17 : columnSum w O 17=16 := by
    rw [hWrep 17 (by omega)]
    exact hW17
  have hWactualBlock : ∀ j, 18≤j → j≤19 → columnSum w O j=18 := by
    intro j hj hj24
    rw [hWrep j (by omega)]
    exact hWBlock j hj hj24
  have hWactual21 : 15≤columnSum w O 20 := by
    rw [hWrep 20 (by omega)]
    exact hW21
  obtain ⟨hlastWidth,hlastLeft,hlastRight⟩ := last_short_boundary
    (columnSum w O) O hwa (by omega) hWactual0 hWactual17 hWactualBlock hWactual21
  have hwCan : Canonical (value w O) w O :=
    ⟨hwActual.1,hwActual.2.1,hwActual.2.2.1,rfl⟩
  obtain ⟨v,hv,hVrep⟩ := iterPairs_representation (value w O) w (columnSum w O) O 3
    hwCan (fun _ _ => rfl)
  rw [hlastWidth] at hv hVrep
  have hvActual : Canonical (orbit 196 (t+19)) v O := by
    have h := hv
    rw [hwActual.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hva : Admissible O (columnSum v O) := canonical_admissible _ _ _ hvActual
  have hVleft : 17≤columnSum v O 18 := by
    rw [hVrep 18 (by omega)]
    exact hlastLeft
  have hVright : 17≤columnSum v O 19 := by
    rw [hVrep 19 (by omega)]
    exact hlastRight
  have incoming := segment0.incoming
  have htime' : tau-1=(t+19)+1 := by omega
  rw [htime',LychrelCertificates.orbit_add,← hvActual.2.2.2] at incoming
  have hvCan : Canonical (value v O) v O :=
    ⟨hvActual.1,hvActual.2.1,hvActual.2.2.1,rfl⟩
  obtain ⟨u,hu,hfuture⟩ := iterPairs_representation (value v O) v (columnSum v O) O 1
    hvCan (fun _ _ => rfl)
  obtain ⟨hwidth,hdigits⟩ := canonical_unique hu incoming
  have hfutureW := hfuture
  have hdigitsW := hdigits
  rw [hwidth] at hfutureW hdigitsW
  have hwV : nextWidth (columnSum v O) O=W := by
    simpa only [iterPairs] using hwidth
  have hOW : O≤W := by
    rw [← hwV]
    unfold nextWidth
    split <;> omega
  have hcolumns : ∀ j, j<W →
      nextColumns (columnSum v O) O j=columnSum g W j := by
    intro j hj
    change (iterPairs (columnSum v O) O 1).2 j=columnSum g W j
    rw [← hfutureW j hj]
    simp only [columnSum,reflected]
    rw [hdigitsW j hj,hdigitsW (W-1-j) (by omega)]
  have hga := canonical_admissible _ _ _ segment0.incoming
  have hlow := (first_hit_k1_entry_restrictions tau W F g final segment0).low_output
  have hmodeV1 : carry (columnSum v O) O=1 := by
    have hb := carry_bounded (columnSum v O) O hva.2.2.1 O (by omega)
    by_cases hmodeV : carry (columnSum v O) O=0
    · have high : ∀ j, j=18 ∨ j=19 → 14≤nextColumns (columnSum v O) O j := by
        intro j hj
        have hjO : j<O := by rcases hj with rfl | rfl <;> omega
        have hq : 17≤columnSum v O j := by
          rcases hj with rfl | rfl
          · exact hVleft
          · exact hVright
        have hqBound := hva.2.2.1 j hjO
        have hl := carry_bounded (columnSum v O) O hva.2.2.1 j (by omega)
        have hr := carry_bounded (columnSum v O) O hva.2.2.1 (O-1-j) (by omega)
        have he := folded_emission_no_overflow (columnSum v O) O j hjO
          hva.2.2.2.1 hmodeV
        change nextColumns (columnSum v O) O j=
          (columnSum v O j+carry (columnSum v O) j)%10+
          (columnSum v O j+carry (columnSum v O) (O-1-j))%10 at he
        omega
      have hleft : 14≤columnSum g W 18 := by
        rw [← hcolumns 18 (by omega)]
        exact high 18 (Or.inl rfl)
      have hright : 14≤columnSum g W 19 := by
        rw [← hcolumns 19 (by omega)]
        exact high 19 (Or.inr rfl)
      have hleftBound := hga.2.2.1 18 (by omega)
      have hrightBound := hga.2.2.1 19 (by omega)
      have hbound := growing_low_ordinary_weight_bound (columnSum g W) W 18
        hga hlow (by omega) (by omega) (by change columnSum g W 19≠9; omega)
      simp only [Nat.reduceAdd] at hbound
      unfold digitWeight at hbound
      exact False.elim (by omega)
    · omega
  have hwidthGrow : O+1=W := by
    simpa only [nextWidth,hmodeV1,Nat.one_ne_zero,if_false] using hwV
  have current := first_hit_k1_complete_word tau W F g final segment0
  have hword : LowGrowthWord (nextColumns (columnSum v O) O) W :=
    (twentyTwoLowPrior% word_of_bounded_equality)
      (nextColumns (columnSum v O) O) (columnSum g W) W
      segment0.incoming.1 hcolumns current.word
  have hwordGrow : LowGrowthWord (nextColumns (columnSum v O) O) (O+1) := by
    rw [hwidthGrow]
    exact hword
  obtain ⟨hq0,hq1,hqb,hc1,hc2,hcr,he0,he1,hO2⟩ :=
    growing_preimage_second_high (columnSum v O) O hva hmodeV1 hwordGrow
  have growing : GrowingEarlier W O v g := by
    refine ⟨hmodeV1,hwidthGrow,hO2,hq0,hq1,hqb,hc1,hc2,hcr,?_,?_,?_⟩
    · rw [← hcolumns 0 segment0.incoming.1]
      exact he0
    · rw [← hcolumns 1 (by omega)]
      exact he1
    · intro j hj0 hj
      rw [← hcolumns j (by omega)]
      exact next_column_overflow_interior (columnSum v O) O j hj0 hj
        hva.2.2.2.1 hmodeV1
  have hvEarlier : Canonical (orbit 196 (tau-2)) v O := by
    rw [show tau-2=t+19 by omega]
    exact hvActual
  exact ⟨v,O,hvEarlier,hwidthGrow,hcolumns,growing,hVleft,hVright⟩

private theorem original_twenty_two_contact_growing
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
    (hEback : carry (columnSum e L) (L-23)=0) :
    ∃ previous K,
      Canonical (orbit 196 (tau-2)) previous K ∧ K+1=W ∧
      (∀ j, j<W → nextColumns (columnSum previous K) K j=columnSum gFinal W j) ∧
      GrowingEarlier W K previous gFinal ∧
      17≤columnSum previous K 18 ∧ 17≤columnSum previous K 19 := by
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
  obtain ⟨hCblock,hCright⟩ := contact_twenty_two_buffer
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    L N M V base.admissible_E base.admissible_A base.admissible_P
    frame.width_EA frame.width_AP frame.width_PC
    frame.mode_E frame.mode_A frame.mode_P frame.map_EA frame.map_AP frame.map_PC
    hL hA12 hP12 hC12 hEback hErun hpositive
  exact original_twenty_two_buffer_forces_growing tau W F t V W0
    gFinal final c s segment0 same time0
    (by
      have hw1 := frame.width_EA
      have hw2 := frame.width_AP
      have hw3 := frame.width_PC
      omega) hC10 hC11 hCblock hCright

def OriginalNineRunTwentyTwoModeHistory
    (tau W t tI L N M V K0 W0 v : Nat)
    (gFinal i h g f e a p c s : Nat → Nat) : Prop :=
  OriginalNineRunBelowTwentyFourHistory W t tI L N M V K0 W0 v i h g f e a p c s ∧
  ∃ k, (((16≤k ∧ k+1<L ∧ ((columnSum i L) k=12 ∨ (columnSum i L) k=13 ∨ (columnSum i L) k=14) ∧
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
        17≤columnSum previous K 18 ∧ 17≤columnSum previous K 19)

theorem original_nine_run_twenty_two_mode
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
    OriginalNineRunTwentyTwoModeHistory tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s := by
  have old := original_nine_run_exit_below_twenty_four tau W F t tI L N M V K0 W0 v
    gFinal final i h g f e a p c s segment0 frame time0 history
    hi7 hi8 hi9 hi12 hi13
  obtain ⟨k,saved⟩ := old.2
  have retained := saved
  have selected := saved.1.1
  rcases selected with ⟨_hk16,hkL,hexit,_hIL,_hHL,_hGL,hFL,
    _hIR,_hHR,_hGR,_hFR,_hER,run,_even,contact13,contact14,contact12⟩
  refine ⟨old,k,retained,?_⟩
  intro hk alternative
  rcases hk with rfl
  have conclude
      (hF22 : columnSum f L 22=9) (hE22 : columnSum e L 22=9)
      (hFback : carry (columnSum f L) (L-23)=0)
      (hEback : carry (columnSum e L) (L-23)=0) :
      ∃ previous K,
        Canonical (orbit 196 (tau-2)) previous K ∧ K+1=W ∧
        (∀ j, j<W → nextColumns (columnSum previous K) K j=columnSum gFinal W j) ∧
        GrowingEarlier W K previous gFinal ∧
        17≤columnSum previous K 18 ∧ 17≤columnSum previous K 19 := by
    exact original_twenty_two_contact_growing
      tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
      segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hkL
      (fun m hm hmk => (run m hm hmk).2.2.2.2)
      hF22 hE22 hFL hFback hEback
  rcases alternative with h13 | h14 | hG9
  · obtain ⟨_hh,_hg,hf,he,_ir,_hr,_gr,fr,er⟩ := contact13 h13
    exact conclude hf he fr er
  · obtain ⟨_hh,_hg,hf,he,_ir,_hr,_gr,fr,er⟩ := contact14 h14
    exact conclude hf he fr er
  · rcases hexit with h12 | h13 | h14
    · rcases contact12 h12 with h9 | h10 | h11 | h12G
      · obtain ⟨_hh,_hg,hf,he,_ir,_hr,_gr,fr,er⟩ := h9
        exact conclude hf he fr er
      · have hg := h10.2.1
        exact False.elim (by omega)
      · have hg := h11.2.1
        exact False.elim (by omega)
      · have hg := h12G.2.1
        exact False.elim (by omega)
    · obtain ⟨_hh,_hg,hf,he,_ir,_hr,_gr,fr,er⟩ := contact13 h13
      exact conclude hf he fr er
    · obtain ⟨_hh,_hg,hf,he,_ir,_hr,_gr,fr,er⟩ := contact14 h14
      exact conclude hf he fr er

theorem original_firstp_nine_run_twenty_two_mode
    (tau W F P V R S v : Nat) (g final p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : FirstPHighReturnOriginalSuccessorHistory (tau-19) P V R S v p c s) :
    OriginalFirstHitFirstFamilyLink tau W F P V R S v g final p c s ∧
    ∃ e a U N,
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
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s) := by
  have previous := original_firstp_nine_run_below_twenty_four
    tau W F P V R S v g final p c s segment0 old
  obtain ⟨linked,e,a,U,N,saved⟩ := previous
  have retained := saved
  rcases saved with ⟨⟨⟨ht,_hage,_htime,frame,_eighth,_successor⟩,_prior⟩,_below⟩
  refine ⟨linked,e,a,U,N,retained,?_⟩
  intro tI i h q f history hi7 hi8 hi9 hi12 hi13
  exact original_nine_run_twenty_two_mode
    tau W F ((tau-19)-2) tI U N P V R S v g final i h q f e a p c s
    segment0 frame (by omega) history hi7 hi8 hi9 hi12 hi13

end CapActualFirstHitNineRunTwentyTwoContactMode

#print axioms CapActualFirstHitNineRunTwentyTwoContactMode.original_nine_run_twenty_two_mode
#print axioms CapActualFirstHitNineRunTwentyTwoContactMode.original_firstp_nine_run_twenty_two_mode
