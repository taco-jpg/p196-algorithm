import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourRestriction
import P196.CapActualFirstHitNineRunTwentyTwoContactObstruction

/-!
The SAME later k21/I21=4 history cannot retain E22=9. Its identical original
E16..22 nine interval and reverse port split E23 into zero and positive.
The zero case uses the existing E0 original-time obstruction; the positive
case uses the accepted three-growing-map buffer and original-time callback.
Thus the retained I22=7 row is impossible, leaving I22=6 and E22<=8.
The entire previous actual result and every original witness remain first.
Accepted transport and original-time proofs retain their prior credit.
No earlier GrowingLow or shifted FirstHit segment is introduced.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourSixRestriction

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
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196OneGrowthFirstHitNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "twentyOneFourPositiveTransport%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyTwoContactMode
    (`CapActualFirstHitNineRunTwentyTwoContactMode ++ n.getId)))

macro "twentyOneFourPositivePrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyTwoContactObstruction
    (`CapActualFirstHitNineRunTwentyTwoContactObstruction ++ n.getId)))

private theorem original_nine_through_twenty_two_impossible
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : Actual196C2BOneJZeroFirstGrowingEighthActual.FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hinside : 24<L)
    (run : ∀ m, 16≤m → m<23 → columnSum e L m=9)
    (hEback : DecimalDigits.carry (columnSum e L) (L-23)=0) : False := by
  by_cases hzero : columnSum e L 23=0
  · exact Actual196OriginalTwentyThreeZeroEightBufferObstruction.original_twenty_three_zero_buffer_impossible
      tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
      segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hinside run hEback hzero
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
    exact run m (by omega) hmk
  have hpositive : 1≤columnSum e L 23 := by omega
  obtain ⟨hCblock,hCright⟩ := (twentyOneFourPositiveTransport% contact_twenty_two_buffer)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    L N M V base.admissible_E base.admissible_A base.admissible_P
    frame.width_EA frame.width_AP frame.width_PC
    frame.mode_E frame.mode_A frame.mode_P frame.map_EA frame.map_AP frame.map_PC
    hinside hA12 hP12 hC12 hEback hErun hpositive
  exact (twentyOneFourPositivePrior% original_twenty_two_buffer_impossible)
    tau W F t V W0 gFinal final c s segment0 same time0
    (by
      have hw1 := frame.width_EA
      have hw2 := frame.width_AP
      have hw3 := frame.width_PC
      omega) hC10 hC11 hCblock hCright


theorem original_sixteen_thirteen_seven_twenty_one_four_six_restriction
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : Actual196C2BOneJZeroFirstGrowingEighthActual.FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13) :
((((((((((    ((((((((
   (
(
FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    (columnSum i L 17=7 ∨ columnSum i L 17=8 ∨ columnSum i L 17=9) ∧
    (columnSum i L 17=8 →
      columnSum h L 17=17 ∧ columnSum g L 17=14 ∧
      columnSum f L 17=9 ∧ columnSum e L 17=9 ∧
      DecimalDigits.carry (columnSum i L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum h L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-18)=0 ∧
      columnSum i L 18=4 ∧ columnSum h L 18=9 ∧
      columnSum g L 18=9 ∧ columnSum f L 18=9 ∧ columnSum e L 18=9 ∧
      DecimalDigits.carry (columnSum i L) (L-19)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-19)=0)
    ) ∧
    (columnSum i L 17=7 →
      columnSum h L 17=15 ∧ columnSum g L 17=10+DecimalDigits.carry (columnSum h L) (L-18) ∧
      columnSum f L 17=1+2*DecimalDigits.carry (columnSum h L) (L-18)+DecimalDigits.carry (columnSum g L) (L-18) ∧
      columnSum e L 17=3+4*DecimalDigits.carry (columnSum h L) (L-18)+2*DecimalDigits.carry (columnSum g L) (L-18)+
        DecimalDigits.carry (columnSum f L) (L-18) ∧
      DecimalDigits.carry (columnSum i L) (L-18)=0 ∧ columnSum i L 18≤9 ∧
      (DecimalDigits.carry (columnSum h L) (L-18)=1 → DecimalDigits.carry (columnSum g L) (L-18)=1 →
        DecimalDigits.carry (columnSum f L) (L-18)=0 ∧ DecimalDigits.carry (columnSum e L) (L-18)=0))
    ) ∧
    (columnSum i L 17=7 → DecimalDigits.carry (columnSum h L) (L-18)=1 →
      DecimalDigits.carry (columnSum g L) (L-18)=1 → columnSum i L 18=7)
    ) ∧
    (columnSum i L 17=7 → columnSum i L 18≤7)) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum i L 18=7 ∧ DecimalDigits.carry (columnSum h L) (L-18)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-18)=1 ∧ DecimalDigits.carry (columnSum f L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-18)=0 ∧
      (columnSum e L 18=9 →
        columnSum h L 18=15 ∧ columnSum g L 18=11 ∧ columnSum f L 18=4 ∧
        DecimalDigits.carry (columnSum i L) (L-19)=1 ∧ DecimalDigits.carry (columnSum h L) (L-19)=0 ∧
        DecimalDigits.carry (columnSum g L) (L-19)=1 ∧ DecimalDigits.carry (columnSum f L) (L-19)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-19)=0 ∧ columnSum i L 19=13))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      21<L ∧ columnSum i L 20=9 ∧ columnSum h L 20=9 ∧ columnSum g L 20=9 ∧ columnSum f L 20=9 ∧
      DecimalDigits.carry (columnSum i L) (L-21)=0 ∧ DecimalDigits.carry (columnSum h L) (L-21)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-21)=0 ∧ DecimalDigits.carry (columnSum f L) (L-21)=1 ∧
      DecimalDigits.carry (columnSum e L) (L-21)=0)) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      (columnSum i L 21=4 ∨ columnSum i L 21=5 ∨ columnSum i L 21=6 ∨ columnSum i L 21=9) ∧
      (columnSum e L 21=9 →
        (columnSum i L 21=4 ∧ columnSum h L 21=9 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=5 ∧ columnSum h L 21=12 ∧ columnSum g L 21=4 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=1 ∧ DecimalDigits.carry (columnSum h L) (L-22)=0 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=6 ∧ columnSum h L 21=13 ∧ columnSum g L 21=6 ∧ columnSum f L 21=14 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=0 ∧ DecimalDigits.carry (columnSum g L) (L-22)=1 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=6 ∧ columnSum h L 21=14 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=1 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=9 ∧ columnSum h L 21=9 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0)))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∀ k, 21≤k → k+1<L →
        (∀ m, 20≤m → m<k → columnSum i L m=9) → columnSum i L k≠9 →
        k%2=1 ∧ (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧ (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧ DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧ DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧ DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧ DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧ columnSum f L m=9 ∧ columnSum e L m=9))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧
          columnSum g L m=9 ∧ columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=2 →
          columnSum i L 24=9 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=0 ∧ columnSum f L 24=0 ∧ columnSum e L 24=1 ∧
          (columnSum i L 25=9 ∨ columnSum i L 25=14 ∨ columnSum i L 25=15) ∧
          (columnSum i L 25=15 → DecimalDigits.carry (columnSum i L) (L-26)=0) ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=2 →
          columnSum i L 24=9 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=0 ∧ columnSum f L 24=0 ∧ columnSum e L 24=1 ∧
          (columnSum i L 25=9 ∨ columnSum i L 25=14 ∨ columnSum i L 25=15) ∧
          (columnSum i L 25=15 → DecimalDigits.carry (columnSum i L) (L-26)=0) ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23≤1))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=2 →
          columnSum i L 24=9 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=0 ∧ columnSum f L 24=0 ∧ columnSum e L 24=1 ∧
          (columnSum i L 25=9 ∨ columnSum i L 25=14 ∨ columnSum i L 25=15) ∧
          (columnSum i L 25=15 → DecimalDigits.carry (columnSum i L) (L-26)=0) ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23≤1) ∧
        (k=23 → columnSum i L 23=5 → columnSum i L 24=9 →
          columnSum e L 23=0 ∧ columnSum e L 24=9 ∧
          columnSum h L 24=9 ∧ columnSum g L 24=9 ∧ columnSum f L 24=9 ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=2 →
          columnSum i L 24=9 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=0 ∧ columnSum f L 24=0 ∧ columnSum e L 24=1 ∧
          (columnSum i L 25=9 ∨ columnSum i L 25=14 ∨ columnSum i L 25=15) ∧
          (columnSum i L 25=15 → DecimalDigits.carry (columnSum i L) (L-26)=0) ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23≤1) ∧
        (k=23 → columnSum i L 23=5 → columnSum i L 24=9 →
          columnSum e L 23=0 ∧ columnSum e L 24=9 ∧
          columnSum h L 24=9 ∧ columnSum g L 24=9 ∧ columnSum f L 24=9 ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=0))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=2 →
          columnSum i L 24=9 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=0 ∧ columnSum f L 24=0 ∧ columnSum e L 24=1 ∧
          (columnSum i L 25=9 ∨ columnSum i L 25=14 ∨ columnSum i L 25=15) ∧
          (columnSum i L 25=15 → DecimalDigits.carry (columnSum i L) (L-26)=0) ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23≤1) ∧
        (k=23 → columnSum i L 23=5 → columnSum i L 24=9 →
          columnSum e L 23=0 ∧ columnSum e L 24=9 ∧
          columnSum h L 24=9 ∧ columnSum g L 24=9 ∧ columnSum f L 24=9 ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=0) ∧
        k=21)) ∧
    (columnSum i L 17=7 →
      columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      columnSum i L 21=4 →
      25<L ∧
      columnSum h L 21=9 ∧ columnSum g L 21=9 ∧
      columnSum f L 21=9 ∧ columnSum e L 21=9 ∧
      DecimalDigits.carry (columnSum i L) (L-22)=0 ∧
      DecimalDigits.carry (columnSum h L) (L-22)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-22)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-22)=1 ∧
      DecimalDigits.carry (columnSum e L) (L-22)=0 ∧
      (columnSum i L 22=6 ∨ columnSum i L 22=7) ∧
      (columnSum i L 22=7 →
        columnSum h L 22=14 ∧ columnSum g L 22=9 ∧
        columnSum f L 22=9 ∧ columnSum e L 22=9 ∧
        DecimalDigits.carry (columnSum i L) (L-23)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-23)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-23)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-23)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-23)=0))) ∧
    (columnSum i L 17=7 →
      columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      columnSum i L 21=4 →
      columnSum i L 22=6 ∧ columnSum e L 22≤8) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourRestriction.original_sixteen_thirteen_seven_twenty_one_four_restriction
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20 hi21
  obtain ⟨hwide,_hh21,_hg21,_hf21,he21,_hIR22,_hHR22,_hGR22,_hFR22,hER22,
    choices,caseSeven⟩ := old.2 hi17 he17 he18 he19 he20 hi21
  have historyKept := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
  have base := twelve.previous.previous.previous.previous.previous_ninth.previous_ports.previous_remaining.previous.previous.1
  have he16 : columnSum e L 16=9 := by
    have first :=
      Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact.refine_fourteen_ten_nine_run_twelve_contact
        R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
        (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
    obtain ⟨_kept,_hi14,_hj14,_hh14,_hg14,_hf14,_he14,
      _hi15,_hh15,_hg15,_hf15,_he15,
      _hir16,_hhr16,_hgr16,_hfr16,_her16,_h16L,_choices,
      k0,hk016,_hk0L,_values0,_il0,_hl0,_gl0,_fl0,
      _ir0,_hr0,_gr0,_fr0,_er0,run0,_even0,contact13,_contact14,_contact12⟩ := first
    have hfirst : k0=16 := by
      by_cases heq : k0=16
      · exact heq
      · have hnine := (run0 16 (by decide) (by omega)).1
        omega
    subst k0
    exact (contact13 hi16).2.2.2.1
  have hreverse := (eThreeSevenFolded% reverse_frame)
    (columnSum e L) L 22 base.admissible_E (by omega)
  simp only [Nat.reduceAdd,hER22] at hreverse
  have hEbound : columnSum e L 22≤9 := by
    have hquot := hreverse
    simp only [SevenColumn.carry] at hquot
    omega
  have hEnine : columnSum e L 22≠9 := by
    intro he22
    have hER23 : DecimalDigits.carry (columnSum e L) (L-23)=0 := by
      have hquot := hreverse
      simp only [he22,SevenColumn.carry] at hquot
      omega
    have interval : ∀ m, 16≤m → m<23 → columnSum e L m=9 := by
      intro m hm hm23
      by_cases h16 : m=16
      · simpa only [h16] using he16
      by_cases h17 : m=17
      · simpa only [h17] using he17
      by_cases h18 : m=18
      · simpa only [h18] using he18
      by_cases h19 : m=19
      · simpa only [h19] using he19
      by_cases h20 : m=20
      · simpa only [h20] using he20
      by_cases h21 : m=21
      · simpa only [h21] using he21
      have h22 : m=22 := by omega
      simpa only [h22] using he22
    exact original_nine_through_twenty_two_impossible
      tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
      segment0 frame time0 historyKept hi7 hi8 hi9 hi12 hi13 (by omega) interval hER23
  have hi22 : columnSum i L 22=6 := by
    rcases choices with h6 | h7
    · exact h6
    · have he22 := (caseSeven h7).2.2.2.1
      exact False.elim (hEnine he22)
  exact ⟨hi22,by omega⟩


end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourSixRestriction

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourSixRestriction.original_sixteen_thirteen_seven_twenty_one_four_six_restriction
