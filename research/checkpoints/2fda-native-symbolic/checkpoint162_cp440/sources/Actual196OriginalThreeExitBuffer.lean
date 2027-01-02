import Lean
import P196.Actual196OriginalFiveElevenZeroExitBuffer

/-! Same three growing maps, extended to E24zero, E24eighteen and the
actual E24nine reverse-one case. Every E25 value remains permitted. -/
namespace Actual196OriginalThreeExitBuffer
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

theorem three_value_exit_buffer
    (E A P C : Nat → Nat) (L N M V : Nat)
    (haE : Admissible L E) (haA : Admissible N A) (haP : Admissible M P)
    (hEA : L+1=N) (hAP : N+1=M) (hPC : M+1=V)
    (hmE : carry E L=1) (hmA : carry A N=1) (hmP : carry P M=1)
    (mapEA : ∀ j, j<N → nextColumns E L j=A j)
    (mapAP : ∀ j, j<M → nextColumns A N j=P j)
    (mapPC : ∀ j, j<V → nextColumns P M j=C j)
    (hL : 26<L) (hA12 : A 12=18) (hP12 : P 12=18) (hC12 : C 12=18)
    (h9 : ∀ j, 12≤j → j<22 → E j=9)
    (h22 : E 22=3) (h23 : E 23=16) (h24 : E 24=0 ∨ E 24=18 ∨ (E 24=9 ∧ carry E (L-25)=1)) :
    (∀ j, 12≤j → j<22 → C j=18) ∧
    C 22=12 ∧ C 23=7 ∧ C 24=12 ∧ 9≤C 25 := by
  have hback : carry E (L-22)=0 := by
    have hb := carry_bounded E L haE.2.2.1 (L-1-22) (by omega)
    have he := (folded_carry_transition E L 22 (by omega) haE.2.2.2.1).2
    rw [h22] at he
    omega
  have hA := (topExitLengthPrior% nine_interval_to_eighteen) E A L N 22
    haE hEA hmE mapEA (by decide) (by omega) hA12 hback h9
  have hP := (topExitLengthPrior% growing_eighteen_interval) A P N M 22
    haA hAP hmA mapAP (by omega) hP12 hA
  have hC := (topExitLengthPrior% growing_eighteen_interval) P C M V 22
    haP hPC hmP mapPC (by omega) hC12 hP
  have hforward21 : carry E 21=0 := by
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
    · have hone : carry E 21=1 := by omega
      rw [hone] at he
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      omega
  have hforward22 : carry E 22=0 := by
    change (E 21+carry E 21)/10=0
    rw [h9 21 (by decide) (by decide),hforward21]
  have hmirror := haE.2.2.2.1 21 (by omega)
  have hmirrorIndex : L-1-21=L-22 := by omega
  rw [hmirrorIndex] at hmirror
  have heA := folded_emission_overflow E L 22 (by omega) hmE
  rw [mapEA 22 (by omega),hforward22,extended,if_pos (by omega),output,
    hback,← hmirror,h9 21 (by decide) (by decide),h22] at heA
  have hA22 : A 22=12 := by
    simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using heA
  have hA23 : A 23=10 := by
    have he := ordinary_adjacent_emission E L 22 haE hmE
      (by omega) (by rw [h22]; decide)
      (by simpa only [Nat.reduceAdd,h23] using (show (16:Nat)≠9 by decide))
    rw [mapEA (22+1) (by omega)] at he
    simpa only [Nat.reduceAdd,h22,h23,
      digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hA24 : A 24=7 ∨ A 24=16 := by
    have hl := carry_bounded E L haE.2.2.1 23 (by omega)
    have hf : carry E 24=1 := by
      change (E 23+carry E 23)/10=1
      rw [h23]
      omega
    have hr := carry_bounded E L haE.2.2.1 (L-25) (by omega)
    have hc := (folded_carry_transition E L 24 (by omega) haE.2.2.2.1).2
    rw [show L-1-24=L-25 by omega] at hc
    have he := (eThreeSevenFolded% growing_emission) E L 24 haE
      (by omega) (by decide) hmE
    rw [mapEA 24 (by omega)] at he
    simp only [Nat.reduceSub,SevenColumn.lowDigit,h23,hf] at he
    rcases h24 with hzero | height | ⟨hnine,hback⟩
    · left
      omega
    · right
      omega
    · left
      omega
  have hP22 : P 22=12 := by
    have he := ordinary_adjacent_emission A N 21 haA hmA
      (by omega) (by rw [hA 21 (by decide) (by decide)]; decide)
      (by simpa only [Nat.reduceAdd,hA22] using (show (12:Nat)≠9 by decide))
    rw [mapAP (21+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hA 21 (by decide) (by decide),hA22,
      digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hP23 : P 23=4 := by
    have he := ordinary_adjacent_emission A N 22 haA hmA
      (by omega) (by rw [hA22]; decide)
      (by simpa only [Nat.reduceAdd,hA23] using (show (10:Nat)≠9 by decide))
    rw [mapAP (22+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hA22,hA23,
      digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hP24 : P 24=8 := by
    have hnine : A (23+1)≠9 := by
      simp only [Nat.reduceAdd]
      omega
    have he := ordinary_adjacent_emission A N 23 haA hmA
      (by omega) (by rw [hA23]; decide) hnine
    rw [mapAP (23+1) (by omega)] at he
    rcases hA24 with hseven | hsixteen
    · simpa only [Nat.reduceAdd,hA23,hseven,
        digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
    · simpa only [Nat.reduceAdd,hA23,hsixteen,
        digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hP25 : 6≤P 25 ∧ P 25≤17 := by
    have hl := carry_bounded A N haA.2.2.1 24 (by omega)
    have hf : carry A 25=(A 24+carry A 24)/10 := rfl
    have hr := carry_bounded A N haA.2.2.1 (N-26) (by omega)
    have hc := (folded_carry_transition A N 25 (by omega) haA.2.2.2.1).2
    rw [show N-1-25=N-26 by omega] at hc
    have he := (eThreeSevenFolded% growing_emission) A N 25 haA
      (by omega) (by decide) hmA
    rw [mapAP 25 (by omega)] at he
    simp only [Nat.reduceSub,SevenColumn.lowDigit] at he
    have hb := haA.2.2.1 25 (by omega)
    rcases hA24 with hseven | hsixteen
    · constructor <;> omega
    · constructor <;> omega
  have hC22 : C 22=12 := by
    have he := ordinary_adjacent_emission P M 21 haP hmP
      (by omega) (by rw [hP 21 (by decide) (by decide)]; decide)
      (by simpa only [Nat.reduceAdd,hP22] using (show (12:Nat)≠9 by decide))
    rw [mapPC (21+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hP 21 (by decide) (by decide),hP22,
      digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hC23 : C 23=7 := by
    have he := ordinary_adjacent_emission P M 22 haP hmP
      (by omega) (by rw [hP22]; decide)
      (by simpa only [Nat.reduceAdd,hP23] using (show (4:Nat)≠9 by decide))
    rw [mapPC (22+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hP22,hP23,
      digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hC24 : C 24=12 := by
    have he := ordinary_adjacent_emission P M 23 haP hmP
      (by omega) (by rw [hP23]; decide)
      (by simpa only [Nat.reduceAdd,hP24] using (show (8:Nat)≠9 by decide))
    rw [mapPC (23+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hP23,hP24,
      digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hC25 : 9≤C 25 := by
    have hl := carry_bounded P M haP.2.2.1 24 (by omega)
    have hf : carry P 25=0 := by
      change (P 24+carry P 24)/10=0
      rw [hP24]
      omega
    have hr := carry_bounded P M haP.2.2.1 (M-26) (by omega)
    have hc := (folded_carry_transition P M 25 (by omega) haP.2.2.2.1).2
    rw [show M-1-25=M-26 by omega] at hc
    have he := (eThreeSevenFolded% growing_emission) P M 25 haP
      (by omega) (by decide) hmP
    rw [mapPC 25 (by omega)] at he
    simp only [Nat.reduceSub,SevenColumn.lowDigit,hP24,hf,Nat.add_zero,Nat.zero_add] at he
    omega
  exact ⟨hC,hC22,hC23,hC24,hC25⟩

#print axioms Actual196OriginalThreeExitBuffer.three_value_exit_buffer

end Actual196OriginalThreeExitBuffer
