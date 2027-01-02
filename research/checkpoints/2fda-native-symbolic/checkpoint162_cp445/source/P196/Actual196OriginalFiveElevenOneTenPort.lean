import Lean
import P196.Actual196OriginalOneTenExitBuffer
import P196.Actual196OriginalTwelveSevenThirteenObstruction

/-! A new selected-branch corollary on the SAME original first-hit history.
The complete ThreeExitExclusion preparatory proof is retained, with only the
one-or-ten width guard and the new correlated buffer/actual obstruction join.
All existing parent results remain available in their original modules. -/
namespace Actual196OriginalFiveElevenOneTenPort
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open Actual196OneGrowthFirstHitNine
open Actual196OneGrowthFirstHitWord

open OverflowCarryNormalization CarryHistory
open SevenColumnKernel.PalindromeBridge
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneSameCOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
open CapActualFirstHitNineRunLengthBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


theorem original_five_eleven_one_ten_port
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : Actual196C2BOneJZeroFirstGrowingEighthActual.FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13)
    (hi17 : columnSum i L 17=7) (he17 : columnSum e L 17=9)
    (he18 : columnSum e L 18=9) (he19 : columnSum e L 19=9)
    (he20 : columnSum e L 20=9) (hi21 : columnSum i L 21=5)
    (he21 : columnSum e L 21=9) (he22three : columnSum e L 22=3)
    (he23sixteen : columnSum e L 23=16)
    (he24guard : columnSum e L 24=1 ∨ columnSum e L 24=10) :
    DecimalDigits.carry (columnSum p M) (M-25)=1 ∧
    columnSum c V 24=14 ∧ columnSum c V 25≤9 := by
  have haE : Admissible L (columnSum e L) :=
    canonical_admissible _ _ _ frame.previous.1
  have high := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFiveElevenThreeHighExit.original_sixteen_thirteen_seven_twenty_one_five_eleven_three_high_exit
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  have priorOld := high.1.1.1.1
  obtain ⟨k,hk21,_hkL,_hodd,_hvalues,_hIL,_hHL,_hGL,_hFL,
    _hIR,_hHR,_hGR,_hFR,_hER,run,_positions,_prior,_onlyEleven,restriction⟩ :=
    priorOld.2 hi17 he17 he18 he19 he20
  have hk : k=21 := by
    by_cases heq : k=21
    · exact heq
    · have hnine := (run 21 (by decide) (by omega)).1
      omega
  subst k
  have hwide : 25<L := (restriction rfl hi21 he21).1
  have hEprefix := frame.previous.2.2.2.1
  have hEone : columnSum e L 1=13 := by
    have h := congrArg (fun u : List Nat => u.getD 1 0) hEprefix
    change columnSum e L 1=13 at h
    exact h
  have h26L : 26<L := by
    by_cases hL26 : L=26
    · have hm := haE.2.2.2.1 24 (by omega)
      rw [show L-1-24=1 by omega,hEone] at hm
      rcases he24guard with hone | hten <;> omega
    · omega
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
  have contact := refine_fourteen_ten_nine_run_twelve_contact
    R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
  obtain ⟨_saved,_i14,_j14,_h14,_g14,_f14,_e14,
    _i15,_h15,_g15,_f15,_e15,_ir16,_hr16,_gr16,_fr16,_er16,
    _wide,_cases,k,hk16,_hkL,_hkcases,_ilk,_hlk,_glk,_flk,
    _irk,_hrk,_grk,_frk,_erk,run,_even,contact13,_contact14,_contact12⟩ := contact
  have hk : k=16 := by
    by_cases heq : k=16
    · exact heq
    · have hnine := (run 16 (by omega) (by omega)).1
      omega
  subst k
  have hE16 : columnSum e L 16=9 := (contact13 hi16).2.2.2.1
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
    by_cases h16 : m=16
    · simpa only [h16] using hE16
    by_cases h17 : m=17
    · simpa only [h17] using he17
    by_cases h18 : m=18
    · simpa only [h18] using he18
    by_cases h19 : m=19
    · simpa only [h19] using he19
    by_cases h20 : m=20
    · simpa only [h20] using he20
    have h21 : m=21 := by omega
    simpa only [h21] using he21
  have seed := Actual196OriginalOneTenExitBuffer.one_ten_exit_buffer
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    L N M V base.admissible_E base.admissible_A base.admissible_P
    frame.width_EA frame.width_AP frame.width_PC
    frame.mode_E frame.mode_A frame.mode_P frame.map_EA frame.map_AP frame.map_PC
    h26L hA12 hP12 hC12 hErun he22three he23sixteen he24guard
  obtain ⟨hblock,hC22,hC23,_hP24,_hP25,hC24corr,hC25high,hC25low⟩ := seed
  have h29V : 29<V := by
    have hEA := frame.width_EA
    have hAP := frame.width_AP
    have hPC := frame.width_PC
    omega
  have hb := carry_bounded (columnSum p M) M base.admissible_P.2.2.1 (M-25) (by omega)
  have hone : DecimalDigits.carry (columnSum p M) (M-25)=1 := by
    by_cases hone0 : DecimalDigits.carry (columnSum p M) (M-25)=1
    · exact hone0
    · have hz : DecimalDigits.carry (columnSum p M) (M-25)=0 := by omega
      have hC24 : columnSum c V 24=13 := by omega
      have hC25 := hC25high hC24
      exact False.elim (Actual196OriginalTwelveSevenThirteenObstruction.original_twelve_seven_thirteen_impossible
        tau W F t V W0 gFinal final c s segment0 same time0 h29V
        hC10 hC11 (by intro j hj hk; exact hblock j hj (by omega))
        hC22 hC23 hC24 (by omega))
  have hC24 : columnSum c V 24=14 := by omega
  exact ⟨hone,hC24,hC25low hC24⟩

#print axioms Actual196OriginalFiveElevenOneTenPort.original_five_eleven_one_ten_port

end Actual196OriginalFiveElevenOneTenPort
