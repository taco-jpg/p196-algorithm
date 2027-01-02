import Lean
import P196.CapActualFirstHitNineRunTwentyTwoEightSurvivorRows
import P196.CapActualOriginalSeventeenSixteenNineBufferObstruction

/-!
Connected original-time refinement of the same first selected k22/E22eight
survivors. E24eighteen is excluded in all three retained E23one/nine/ten
rows; E23nine also excludes E24eleven/seventeen. The exact three growing
maps supply C23sixteen and either C24nine or C24atleastfifteen. Both
existing original C obstructions are reused, with their full original
FirstHit, same-C frame, and t+21=tau premises.

The source-nine A23=9 route retains its actual reverse carry explicitly.
The whole prior result and the same selected witness are retained.
No kernel execution or admission is claimed.
-/
namespace CapActualFirstHitNineRunTwentyTwoEightSurvivorNextRestriction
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

open CapActualFirstHitNineRunTwentyTwoEightSurvivorRows
open CapActualOriginalSeventeenSixteenHighBufferObstruction
open CapActualOriginalSeventeenSixteenNineBufferObstruction

private theorem eight_contact_prefix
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
    (hE22 : E 22=8) :
    (∀ j, 12≤j → j<22 → C j=18) ∧
      C 22=17 ∧ A 22=17 ∧ P 22=17 ∧ carry E 22=0 := by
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
  exact ⟨hC,hC22,hA22,hP22,hl22⟩

private theorem growing_seventeen_nine_ten_row
    (q r : Nat → Nat) (L N : Nat)
    (ha : Admissible L q) (hwidth : L+1=N)
    (hmode : carry q L=1)
    (hmap : ∀ j, j<N → nextColumns q L j=r j)
    (hL : 24<L) (h22 : q 22=17) (h23 : q 23=9) (h24 : q 24=10) :
    r 23=8 ∧ r 24=1 := by
  have hb22 := carry_bounded q L ha.2.2.1 22 (by omega)
  have hf23 : carry q 23=1 := by
    change (q 22+carry q 22)/10=1
    rw [h22]
    omega
  have hf24 : carry q 24=1 := by
    change (q 23+carry q 23)/10=1
    simp only [h23,hf23,Nat.reduceAdd,Nat.reduceDiv]
  have hb25 := (eThreeSevenFolded% port_bit) q L 25 ha
  have hr24 := (eThreeSevenFolded% reverse_frame) q L 24 ha (by omega)
  have hd24 : (10+carry q (L-25))/10=1 := by omega
  have hback24 : carry q (L-24)=1 := by
    simpa only [Nat.reduceAdd,h24,SevenColumn.carry,hd24] using hr24.symm
  have hr23 := (eThreeSevenFolded% reverse_frame) q L 23 ha (by omega)
  have hback23 : carry q (L-23)=1 := by
    simpa only [Nat.reduceAdd,h23,hback24,SevenColumn.carry,
      Nat.reduceAdd,Nat.reduceDiv] using hr23.symm
  have he23 := (eThreeSevenFolded% growing_emission) q L 23 ha
    (by omega) (by decide) hmode
  rw [hmap 23 (by omega)] at he23
  have h23out : r 23=8 := by
    simpa only [Nat.reduceSub,h23,h22,hf23,hback23,SevenColumn.lowDigit,
      Nat.reduceAdd,Nat.reduceMod] using he23
  have he24 := (eThreeSevenFolded% growing_emission) q L 24 ha
    (by omega) (by decide) hmode
  rw [hmap 24 (by omega)] at he24
  have h24out : r 24=1 := by
    simpa only [Nat.reduceSub,h24,h23,hf24,hback24,SevenColumn.lowDigit,
      Nat.reduceAdd,Nat.reduceMod] using he24
  exact ⟨h23out,h24out⟩

private theorem one_ten_eighteen_buffer
    (E A P C : Nat → Nat) (L N M V : Nat)
    (haE : Admissible L E) (haA : Admissible N A) (haP : Admissible M P)
    (hEA : L+1=N) (hAP : N+1=M) (hPC : M+1=V)
    (hmE : carry E L=1) (hmA : carry A N=1) (hmP : carry P M=1)
    (mapEA : ∀ j, j<N → nextColumns E L j=A j)
    (mapAP : ∀ j, j<M → nextColumns A N j=P j)
    (mapPC : ∀ j, j<V → nextColumns P M j=C j)
    (hL : 24<L) (hA22 : A 22=17) (hP22 : P 22=17)
    (hE22 : E 22=8) (hE23 : E 23=1 ∨ E 23=10) (hE24 : E 24=18) :
    C 23=16 ∧ C 24=9 := by
  have hE23ne : E 23≠9 := by omega
  have hw23 : digitWeight (E 23)=1 := by
    rcases hE23 with h1 | h10
    · simp only [h1,digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd]
    · simp only [h10,digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd]
  have hA23 : A 23=9 := by
    have he := ordinary_adjacent_emission E L 22 haE hmE
      (by omega) (by rw [hE22]; decide)
      (by simpa only [Nat.reduceAdd] using hE23ne)
    rw [mapEA (22+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hE22,hw23,digitWeight,
      Nat.reduceMod,Nat.reduceDiv] using he
  have hA24 : A 24=10 := by
    have he := ordinary_adjacent_emission E L 23 haE hmE
      hL hE23ne
      (by simpa only [Nat.reduceAdd,hE24] using (show (18:Nat)≠9 by decide))
    rw [mapEA (23+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hE24,hw23,digitWeight,
      Nat.reduceMod,Nat.reduceDiv] using he
  obtain ⟨hP23,hP24⟩ := growing_seventeen_nine_ten_row A P N M
    haA hAP hmA mapAP (by omega) hA22 hA23 hA24
  have hC23 : C 23=16 := by
    have he := ordinary_adjacent_emission P M 22 haP hmP
      (by omega) (by rw [hP22]; decide)
      (by simpa only [Nat.reduceAdd,hP23] using (show (8:Nat)≠9 by decide))
    rw [mapPC (22+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hP22,hP23,digitWeight,
      Nat.reduceMod,Nat.reduceDiv] using he
  have hC24 : C 24=9 := by
    have he := ordinary_adjacent_emission P M 23 haP hmP
      (by omega) (by rw [hP23]; decide)
      (by simpa only [Nat.reduceAdd,hP24] using (show (1:Nat)≠9 by decide))
    rw [mapPC (23+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hP23,hP24,digitWeight,
      Nat.reduceMod,Nat.reduceDiv] using he
  exact ⟨hC23,hC24⟩

private theorem nine_large_buffer
    (E A P C : Nat → Nat) (L N M V : Nat)
    (haE : Admissible L E) (haA : Admissible N A) (haP : Admissible M P)
    (hEA : L+1=N) (hAP : N+1=M) (hPC : M+1=V)
    (hmE : carry E L=1) (hmA : carry A N=1) (hmP : carry P M=1)
    (mapEA : ∀ j, j<N → nextColumns E L j=A j)
    (mapAP : ∀ j, j<M → nextColumns A N j=P j)
    (mapPC : ∀ j, j<V → nextColumns P M j=C j)
    (hL : 24<L) (hA22 : A 22=17) (hP22 : P 22=17)
    (hl22 : carry E 22=0) (hE22 : E 22=8) (hE23 : E 23=9)
    (hE24 : E 24=11 ∨ E 24=17 ∨ E 24=18) :
    C 23=16 ∧ (C 24=9 ∨ 15≤C 24) := by
  have hl23 : carry E 23=0 := by
    change (E 22+carry E 22)/10=0
    simp only [hE22,hl22,Nat.reduceAdd,Nat.reduceDiv]
  have hl24 : carry E 24=0 := by
    change (E 23+carry E 23)/10=0
    simp only [hE23,hl23,Nat.reduceAdd,Nat.reduceDiv]
  have hb25 := (eThreeSevenFolded% port_bit) E L 25 haE
  have hlow24 : 10≤E 24 := by omega
  have hhigh24 : E 24≤18 := by omega
  have hd24 : (E 24+carry E (L-25))/10=1 := by omega
  have hr24 := (eThreeSevenFolded% reverse_frame) E L 24 haE (by omega)
  have hback24 : carry E (L-24)=1 := by
    simpa only [Nat.reduceAdd,SevenColumn.carry,hd24] using hr24.symm
  have hr23 := (eThreeSevenFolded% reverse_frame) E L 23 haE (by omega)
  have hback23 : carry E (L-23)=1 := by
    simpa only [Nat.reduceAdd,hE23,hback24,SevenColumn.carry,
      Nat.reduceAdd,Nat.reduceDiv] using hr23.symm
  have hA23 : A 23=18 := by
    have he := (eThreeSevenFolded% growing_emission) E L 23 haE
      (by omega) (by decide) hmE
    rw [mapEA 23 (by omega)] at he
    simpa only [Nat.reduceSub,hE23,hE22,hl23,hback23,SevenColumn.lowDigit,
      Nat.reduceAdd,Nat.reduceMod] using he
  have hA24 : A 24=E 24%10 := by
    have he := (eThreeSevenFolded% growing_emission) E L 24 haE
      (by omega) (by decide) hmE
    rw [mapEA 24 (by omega)] at he
    simpa only [Nat.reduceSub,hE23,hl24,hback24,SevenColumn.lowDigit,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he
  have hA24cases : A 24=1 ∨ A 24=7 ∨ A 24=8 := by
    rcases hE24 with h11 | h17 | h18
    · exact Or.inl (by simpa only [h11,Nat.reduceMod] using hA24)
    · exact Or.inr (Or.inl (by simpa only [h17,Nat.reduceMod] using hA24))
    · exact Or.inr (Or.inr (by simpa only [h18,Nat.reduceMod] using hA24))
  have hA24ne : A 24≠9 := by omega
  have hP23 : P 23=17 := by
    have he := ordinary_adjacent_emission A N 22 haA hmA
      (by omega) (by rw [hA22]; decide)
      (by simpa only [Nat.reduceAdd,hA23] using (show (18:Nat)≠9 by decide))
    rw [mapAP (22+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hA22,hA23,digitWeight,
      Nat.reduceMod,Nat.reduceDiv] using he
  have hP24eq := ordinary_adjacent_emission A N 23 haA hmA
    (by omega) (by rw [hA23]; decide)
    (by simpa only [Nat.reduceAdd] using hA24ne)
  rw [mapAP (23+1) (by omega)] at hP24eq
  have hP24cases : P 24=10 ∨ P 24=16 ∨ P 24=17 := by
    rcases hA24cases with h1 | h7 | h8
    · exact Or.inl (by simpa only [Nat.reduceAdd,hA23,h1,digitWeight,
        Nat.reduceMod,Nat.reduceDiv] using hP24eq)
    · exact Or.inr (Or.inl (by simpa only [Nat.reduceAdd,hA23,h7,digitWeight,
        Nat.reduceMod,Nat.reduceDiv] using hP24eq))
    · exact Or.inr (Or.inr (by simpa only [Nat.reduceAdd,hA23,h8,digitWeight,
        Nat.reduceMod,Nat.reduceDiv] using hP24eq))
  have hP24ne : P 24≠9 := by omega
  have hC23 : C 23=16 := by
    have he := ordinary_adjacent_emission P M 22 haP hmP
      (by omega) (by rw [hP22]; decide)
      (by simpa only [Nat.reduceAdd,hP23] using (show (17:Nat)≠9 by decide))
    rw [mapPC (22+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hP22,hP23,digitWeight,
      Nat.reduceMod,Nat.reduceDiv] using he
  have hC24eq := ordinary_adjacent_emission P M 23 haP hmP
    (by omega) (by rw [hP23]; decide)
    (by simpa only [Nat.reduceAdd] using hP24ne)
  rw [mapPC (23+1) (by omega)] at hC24eq
  have hC24cases : C 24=9 ∨ C 24=15 ∨ C 24=16 := by
    rcases hP24cases with h10 | h16 | h17
    · exact Or.inl (by simpa only [Nat.reduceAdd,hP23,h10,digitWeight,
        Nat.reduceMod,Nat.reduceDiv] using hC24eq)
    · exact Or.inr (Or.inl (by simpa only [Nat.reduceAdd,hP23,h16,digitWeight,
        Nat.reduceMod,Nat.reduceDiv] using hC24eq))
    · exact Or.inr (Or.inr (by simpa only [Nat.reduceAdd,hP23,h17,digitWeight,
        Nat.reduceMod,Nat.reduceDiv] using hC24eq))
  exact ⟨hC23,by omega⟩

theorem original_eight_survivor_next_impossible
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
    (hE23 : columnSum e L 23=1 ∨ columnSum e L 23=9 ∨ columnSum e L 23=10)
    (hbad : columnSum e L 24=18 ∨
      (columnSum e L 23=9 ∧ (columnSum e L 24=11 ∨ columnSum e L 24=17))) : False := by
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
  obtain ⟨hCblock,hC22,hA22,hP22,hl22⟩ := eight_contact_prefix
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    L N M V base.admissible_E base.admissible_A base.admissible_P
    frame.width_EA frame.width_AP frame.width_PC
    frame.mode_E frame.mode_A frame.mode_P frame.map_EA frame.map_AP frame.map_PC
    hinside hA12 hP12 hC12 hEback hErun hE22
  have hboundary : columnSum c V 23=16 ∧
      (columnSum c V 24=9 ∨ 15≤columnSum c V 24) := by
    by_cases hnine : columnSum e L 23=9
    · have hvalues : columnSum e L 24=11 ∨
          columnSum e L 24=17 ∨ columnSum e L 24=18 := by
        rcases hbad with h18 | ⟨_h9,h11 | h17⟩
        · exact Or.inr (Or.inr h18)
        · exact Or.inl h11
        · exact Or.inr (Or.inl h17)
      exact nine_large_buffer
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
        L N M V base.admissible_E base.admissible_A base.admissible_P
        frame.width_EA frame.width_AP frame.width_PC
        frame.mode_E frame.mode_A frame.mode_P frame.map_EA frame.map_AP frame.map_PC
        hinside hA22 hP22 hl22 hE22 hnine hvalues
    · have honeTen : columnSum e L 23=1 ∨ columnSum e L 23=10 := by
        rcases hE23 with h1 | h9 | h10
        · exact Or.inl h1
        · exact False.elim (hnine h9)
        · exact Or.inr h10
      have h18 : columnSum e L 24=18 := by
        rcases hbad with h18 | ⟨h9,_values⟩
        · exact h18
        · exact False.elim (hnine h9)
      obtain ⟨hc23,hc24⟩ := one_ten_eighteen_buffer
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
        L N M V base.admissible_E base.admissible_A base.admissible_P
        frame.width_EA frame.width_AP frame.width_PC
        frame.mode_E frame.mode_A frame.mode_P frame.map_EA frame.map_AP frame.map_PC
        hinside hA22 hP22 hE22 honeTen h18
      exact ⟨hc23,Or.inl hc24⟩
  have hV : 25<V := by
    have hw1 := frame.width_EA
    have hw2 := frame.width_AP
    have hw3 := frame.width_PC
    omega
  rcases hboundary with ⟨hC23,hC24 | hC24⟩
  · exact original_seventeen_sixteen_nine_buffer_impossible tau W F t V W0
      gFinal final c s segment0 same time0 hV
      hC10 hC11 hCblock hC22 hC23 hC24
  · exact original_seventeen_sixteen_high_buffer_impossible tau W F t V W0
      gFinal final c s segment0 same time0 hV
      hC10 hC11 hCblock hC22 hC23 hC24

def OriginalNineRunTwentyTwoEightSurvivorNextHistory
    (tau W t tI L N M V K0 W0 v : Nat)
    (gFinal i h g f e a p c s : Nat → Nat) : Prop :=
  OriginalNineRunTwentyTwoEightSurvivorHistory
    tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s ∧
  ∃ k, (((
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
        DecimalDigits.carry (columnSum g L) (L-24)=0 ∧ DecimalDigits.carry (columnSum f L) (L-24)=0)))) ∧
    (k=22 → columnSum e L 22=8 →
      columnSum e L 24≤17 ∧
      (columnSum e L 23=9 →
        columnSum e L 24≠11 ∧ columnSum e L 24≠17))

theorem original_nine_run_twenty_two_eight_survivor_next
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
    OriginalNineRunTwentyTwoEightSurvivorNextHistory tau W t tI L N M V K0 W0 v gFinal i h g f e a p c s := by
  have old := original_nine_run_twenty_two_eight_survivors
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13
  obtain ⟨k,saved⟩ := old.2
  have retained := saved
  have selected := saved.1.1.1.1.1.1.1.1.1.1.1.1.1
  rcases selected with ⟨_hk16,_hkL,_hexit,_hIL,_hHL,_hGL,_hFL,
    _hIR,_hHR,_hGR,_hFR,hER,run,_even,_contact13,_contact14,_contact12⟩
  refine ⟨old,k,retained,?_⟩
  intro hk he8
  rcases hk with rfl
  obtain ⟨hwide,_hi24,rows⟩ := retained.2 rfl he8
  have heCases : columnSum e L 23=1 ∨
      columnSum e L 23=9 ∨ columnSum e L 23=10 := by
    rcases rows with h1 | h9 | h10
    · exact Or.inl h1.1
    · exact Or.inr (Or.inl h9.1)
    · exact Or.inr (Or.inr h10.1)
  have impossible :
      (columnSum e L 24=18 ∨
        (columnSum e L 23=9 ∧ (columnSum e L 24=11 ∨ columnSum e L 24=17))) →
      False := by
    intro hbad
    exact original_eight_survivor_next_impossible
      tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
      segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 (by omega)
      (fun m hm16 hm22 => (run m hm16 hm22).2.2.2.2)
      he8 hER heCases hbad
  obtain ⟨_j,_S,_q,_K,_ba,_bb,_bc,_bd,_be,_bf,_bg,_bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_incoming,_extension,ports,_tail⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have hE24bound : columnSum e L 24<19 :=
    base.admissible_E.2.2.1 24 (by omega)
  have hnot18 : columnSum e L 24≠18 := by
    intro h18
    exact impossible (Or.inl h18)
  constructor
  · omega
  · intro h9
    constructor
    · intro h11
      exact impossible (Or.inr ⟨h9,Or.inl h11⟩)
    · intro h17
      exact impossible (Or.inr ⟨h9,Or.inr h17⟩)

#print axioms CapActualFirstHitNineRunTwentyTwoEightSurvivorNextRestriction.original_eight_survivor_next_impossible
#print axioms CapActualFirstHitNineRunTwentyTwoEightSurvivorNextRestriction.original_nine_run_twenty_two_eight_survivor_next

end CapActualFirstHitNineRunTwentyTwoEightSurvivorNextRestriction
