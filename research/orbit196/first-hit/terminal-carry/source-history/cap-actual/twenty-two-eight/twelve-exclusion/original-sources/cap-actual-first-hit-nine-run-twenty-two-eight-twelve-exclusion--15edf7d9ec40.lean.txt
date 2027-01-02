import Lean
import P196.CapActualOriginalSeventeenNineNonhighBufferObstruction

/-!
Connected exclusion of the SAME original k22/E22=8/E23=12 arm.
The whole accepted nonthree history and every previous branch are retained.
The three original growing maps yield C22=17/C23=9/C24<=9 without an
E24 premise; genuine source-nine cases are retained in both right bounds.
The original FirstHitSegment and its actual time join are used unchanged.
-/
namespace CapActualFirstHitNineRunTwentyTwoEightTwelveExclusion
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

private theorem eight_twelve_contact_buffer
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
    (hE22 : E 22=8) (hE23 : E 23=12) :
    (∀ j, 12≤j → j<22 → C j=18) ∧ C 22=17 ∧ C 23=9 ∧ C 24≤9 := by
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
      (by simpa only [Nat.reduceAdd,hE23] using (show (12:Nat)≠9 by decide))
    rw [mapEA (22+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hE22,hE23,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hA24 : A 24≤12 := by
    have hd := folded_delay_update E L 23 (by omega) haE.2.2.2.1
    simp only [Nat.reduceAdd] at hd
    have he := folded_emission_overflow E L 24 hL hmE
    rw [mapEA 24 (by omega),hd,hE23] at he
    have hm := Nat.mod_lt (E 24+carry E 24) (by decide : 0<10)
    have hb := carry_bounded E L haE.2.2.1 (L-1-23) (by omega)
    have hbit : carry E (L-1-23)=0 ∨ carry E (L-1-23)=1 := by omega
    rcases hbit with h | h
    · rw [h] at he
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      omega
    · rw [h] at he
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      omega
  have hP23 : P 23=10 := by
    have he := ordinary_adjacent_emission A N 22 haA hmA
      (by omega) (by rw [hA22]; decide)
      (by simpa only [Nat.reduceAdd,hA23] using (show (11:Nat)≠9 by decide))
    rw [mapAP (22+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hA22,hA23,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hAl24 : carry A 24=1 := by
    have hb := carry_bounded A N haA.2.2.1 23 (by omega)
    change (A 23+carry A 23)/10=1
    rw [hA23]
    omega
  have hP24 : P 24≤10 := by
    by_cases hA9 : A 24=9
    · have hd := folded_delay_update A N 23 (by omega) haA.2.2.2.1
      simp only [Nat.reduceAdd] at hd
      have he := folded_emission_overflow A N 24 (by omega) hmA
      rw [mapAP 24 (by omega),hd,hA9,hAl24,hA23] at he
      have hb := carry_bounded A N haA.2.2.1 (N-1-23) (by omega)
      have hbit : carry A (N-1-23)=0 ∨ carry A (N-1-23)=1 := by omega
      rcases hbit with h | h
      · rw [h] at he
        simp only [Nat.reduceAdd,Nat.reduceMod] at he
        omega
      · rw [h] at he
        simp only [Nat.reduceAdd,Nat.reduceMod] at he
        omega
    · have he := ordinary_adjacent_emission A N 23 haA hmA
        (by omega) (by rw [hA23]; decide)
        (by simpa only [Nat.reduceAdd] using hA9)
      rw [mapAP (23+1) (by omega)] at he
      simp only [Nat.reduceAdd,hA23,digitWeight,Nat.reduceMod,Nat.reduceDiv] at he
      by_cases hsmall : A 24<9
      · rw [Nat.mod_eq_of_lt (by omega : A 24<10),
          Nat.div_eq_of_lt (by omega : A 24<10)] at he
        omega
      · have hdiv : A 24/10=1 := by omega
        have hsplit := Nat.mod_add_div (A 24) 10
        rw [hdiv] at hsplit he
        omega
  have hC23 : C 23=9 := by
    have he := ordinary_adjacent_emission P M 22 haP hmP
      (by omega) (by rw [hP22]; decide)
      (by simpa only [Nat.reduceAdd,hP23] using (show (10:Nat)≠9 by decide))
    rw [mapPC (22+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hP22,hP23,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hPl24 : carry P 24=1 := by
    have hb := carry_bounded P M haP.2.2.1 23 (by omega)
    change (P 23+carry P 23)/10=1
    rw [hP23]
    omega
  have hC24 : C 24≤9 := by
    by_cases hP9 : P 24=9
    · have hd := folded_delay_update P M 23 (by omega) haP.2.2.2.1
      simp only [Nat.reduceAdd] at hd
      have he := folded_emission_overflow P M 24 (by omega) hmP
      rw [mapPC 24 (by omega),hd,hP9,hPl24,hP23] at he
      have hb := carry_bounded P M haP.2.2.1 (M-1-23) (by omega)
      have hbit : carry P (M-1-23)=0 ∨ carry P (M-1-23)=1 := by omega
      rcases hbit with h | h
      · rw [h] at he
        simp only [Nat.reduceAdd,Nat.reduceMod] at he
        omega
      · rw [h] at he
        simp only [Nat.reduceAdd,Nat.reduceMod] at he
        omega
    · have he := ordinary_adjacent_emission P M 23 haP hmP
        (by omega) (by rw [hP23]; decide)
        (by simpa only [Nat.reduceAdd] using hP9)
      rw [mapPC (23+1) (by omega)] at he
      simp only [Nat.reduceAdd,hP23,digitWeight,Nat.reduceMod,Nat.reduceDiv] at he
      by_cases hsmall : P 24<9
      · rw [Nat.mod_eq_of_lt (by omega : P 24<10),
          Nat.div_eq_of_lt (by omega : P 24<10)] at he
        omega
      · have hdiv : P 24/10=1 := by omega
        have hsplit := Nat.mod_add_div (P 24) 10
        rw [hdiv] at hsplit he
        omega
  exact ⟨hC,hC22,hC23,hC24⟩

private theorem original_eight_twelve_impossible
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
    (hE23 : columnSum e L 23=12) : False := by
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
  obtain ⟨hCblock,hC22,hC23,hC24⟩ := eight_twelve_contact_buffer
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    L N M V base.admissible_E base.admissible_A base.admissible_P
    frame.width_EA frame.width_AP frame.width_PC
    frame.mode_E frame.mode_A frame.mode_P frame.map_EA frame.map_AP frame.map_PC
    hinside hA12 hP12 hC12 hEback hErun hE22 hE23
  have hV : 25<V := by
    have hw1 := frame.width_EA
    have hw2 := frame.width_AP
    have hw3 := frame.width_PC
    omega
  exact CapActualOriginalSeventeenNineNonhighBufferObstruction.original_seventeen_nine_nonhigh_buffer_impossible tau W F t V W0
    gFinal final c s segment0 same time0 hV
    hC10 hC11 hCblock hC22 hC23 hC24

def OriginalNineRunTwentyTwoEightNontwelveHistory
    (tau W t tI L N M V K0 W0 v : Nat)
    (gFinal i h g f e a p c s : Nat → Nat) : Prop :=
  OriginalNineRunTwentyTwoEightNonthreeHistory
    tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s ∧
  ∃ k, (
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
    (k=22 → columnSum e L 22=8 → columnSum e L 23≠12)

theorem original_nine_run_twenty_two_eight_nontwelve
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
    OriginalNineRunTwentyTwoEightNontwelveHistory tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s := by
  have old := original_nine_run_twenty_two_eight_nonthree
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13
  obtain ⟨k,saved⟩ := old.2
  have retained := saved
  have selected := saved.1.1.1.1.1.1.1.1.1.1.1
  rcases selected with ⟨_hk16,hkL,_hexit,_hIL,_hHL,_hGL,_hFL,
    _hIR,_hHR,_hGR,_hFR,hER,run,_even,_contact13,_contact14,_contact12⟩
  refine ⟨old,k,retained,?_⟩
  intro hk he8 he12
  rcases hk with rfl
  have historyKept := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_incoming,_extension,ports,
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
  obtain ⟨_kept,hi14,_rest⟩ := parity
  have hwide : 24<L := by
    by_cases h24 : L=24
    · have hs := base.admissible_I.2.2.2.1 9 (by omega)
      rw [h24] at hs
      simp only [Nat.reduceSub] at hs
      rw [hi9,hi14] at hs
      omega
    omega
  exact original_eight_twelve_impossible tau W F t tI L N M V K0 W0 v
    gFinal final i h g f e a p c s segment0 frame time0 historyKept
    hi7 hi8 hi9 hi12 hi13 hwide
    (fun m hm16 hm22 => (run m hm16 hm22).2.2.2.2)
    he8 hER he12


theorem original_firstp_nine_run_twenty_two_eight_nontwelve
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
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s)
    ) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunTwentyTwoEightNontwelveHistory tau W
          ((tau-19)-2) tI U N P V R S v g i h q f e a p c s) := by
  have previous := original_firstp_nine_run_twenty_two_eight_nonthree
    tau W F P V R S v g final p c s segment0 old
  obtain ⟨linked,e,a,U,N,saved⟩ := previous
  have retained := saved
  have earlier := saved.1.1.1.1.1.1.1
  rcases earlier with ⟨⟨⟨⟨⟨ht,_hage,_htime,frame,_eighth,_successor⟩,_prior⟩,_below⟩,_mode⟩,_low⟩
  refine ⟨linked,e,a,U,N,retained,?_⟩
  intro tI i h q f history hi7 hi8 hi9 hi12 hi13
  exact original_nine_run_twenty_two_eight_nontwelve
    tau W F ((tau-19)-2) tI U N P V R S v g final i h q f e a p c s
    segment0 frame (by omega) history hi7 hi8 hi9 hi12 hi13

end CapActualFirstHitNineRunTwentyTwoEightTwelveExclusion

#print axioms CapActualFirstHitNineRunTwentyTwoEightTwelveExclusion.original_nine_run_twenty_two_eight_nontwelve
#print axioms CapActualFirstHitNineRunTwentyTwoEightTwelveExclusion.original_firstp_nine_run_twenty_two_eight_nontwelve
