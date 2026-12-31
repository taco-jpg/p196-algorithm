import Lean
import P196.Actual196C2BOneHighSeventhTerminalEight

/-!
The SAME original successor frame with C6=9,C7=14,C8=8 cannot have S5=8.
All five words, full maps, modes and original terminal alternatives remain
explicit. The actual adapter transports only the needed columns between
the two canonical descriptions of the SAME actual C.
Accepted folded emissions and fixed-prefix carry extraction are reused.
-/
namespace Actual196C2BOneFourteenEightTerminalObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneHighSeventhTerminalEight
open Actual196FirstGrowingFifteenEThreePortsCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem fourteen_seventh_width
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hc7 : C 7=14) : 8<V := by
  have hmin := history.width
  have hc0 : C 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) history.prefix_C
  have hne : V≠8 := by
    intro heq
    have hsym := history.admissible_C.2.2.2.1 0 (by omega)
    simp only [heq,Nat.reduceSub] at hsym
    omega
  omega

theorem original_fourteen_eight_impossible
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hc6 : C 6=9) (hc7 : C 7=14) (hc8 : C 8=8)
    (hs5 : S 5=8) : False := by
  have hV := fourteen_seventh_width V W C B D R S history hc7
  have hVW := history.width_RS
  obtain ⟨hc5,hcl5,hcl6,hbl5,hdl5,hrl5,hr4⟩ :=
    (highSeventhEightPending% fixed_prefix_lower_carries) V W C B D R S history
  have hCr6 := (eThreeFolded% reverse_frame) C V 6 history.admissible_C (by omega)
  have hCr8 := (eThreeFolded% reverse_frame) C V 8 history.admissible_C hV
  simp only [Nat.reduceAdd] at hCr6 hCr8
  rw [hc6,history.back_C_six] at hCr6
  rw [hc8] at hCr8
  have hcbit7 := (eThreeFolded% port_bit) C V 7 history.admissible_C
  have hcbit9 := (eThreeFolded% port_bit) C V 9 history.admissible_C
  have hcb7 : DecimalDigits.carry C (V-7)=1 := by
    unfold SevenColumn.carry at hCr6
    omega
  have hcb8 : DecimalDigits.carry C (V-8)=0 := by
    unfold SevenColumn.carry at hCr8
    omega
  have hcl7 : DecimalDigits.carry C 7=0 := by
    change (C 6+DecimalDigits.carry C 6)/10=0
    rw [hc6,hcl6]
  have hB5 := (eThreeFolded% nongrowing_emission) C V 5
    history.admissible_C (by omega) history.mode_C
  have hB6 := (eThreeFolded% nongrowing_emission) C V 6
    history.admissible_C (by omega) history.mode_C
  have hB7 := (eThreeFolded% nongrowing_emission) C V 7
    history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB5 hB6 hB7
  rw [history.map_CB 5 (by omega),hc5,hcl5,history.back_C_six] at hB5
  rw [history.map_CB 6 (by omega),hc6,hcl6,hcb7] at hB6
  rw [history.map_CB 7 (by omega),hc7,hcl7,hcb8] at hB7
  have hb5 : B 5=15 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hB5
  have hb6 : B 6=9 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hB6
  have hb7 : B 7=8 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hB7
  have hBr7 := (eThreeFolded% reverse_frame) B V 7 history.admissible_B (by omega)
  have hBr6 := (eThreeFolded% reverse_frame) B V 6 history.admissible_B (by omega)
  simp only [Nat.reduceAdd] at hBr7 hBr6
  rw [hb7] at hBr7
  have hbbit8 := (eThreeFolded% port_bit) B V 8 history.admissible_B
  have hbb7 : DecimalDigits.carry B (V-7)=0 := by
    unfold SevenColumn.carry at hBr7
    omega
  rw [hb6,hbb7] at hBr6
  have hbb6 : DecimalDigits.carry B (V-6)=0 := by
    simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hBr6.symm
  have hD5 := (eThreeFolded% nongrowing_emission) B V 5
    history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD5
  rw [history.map_BD 5 (by omega),hb5,hbl5,hbb6] at hD5
  have hd5 : D 5=11 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hD5
  have hR5 := (eThreeFolded% nongrowing_emission) D V 5
    history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hR5
  rw [history.map_DR 5 (by omega),hd5,hdl5] at hR5
  have hdb6 := (eThreeFolded% port_bit) D V 6 history.admissible_D
  have hr5 : R 5≤3 := by
    unfold SevenColumn.lowDigit at hR5
    omega
  have hRr5 := (eThreeFolded% reverse_frame) R V 5 history.admissible_R (by omega)
  simp only [Nat.reduceAdd] at hRr5
  have hrbit6 := (eThreeFolded% port_bit) R V 6 history.admissible_R
  have hrb5 : DecimalDigits.carry R (V-5)=0 := by
    unfold SevenColumn.carry at hRr5
    omega
  have hS5 := (eThreeFolded% growing_emission) R V 5
    history.admissible_R (by omega) (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS5
  rw [history.map_RS 5 (by omega),hrl5,hr4,hrb5,hs5] at hS5
  unfold SevenColumn.lowDigit at hS5
  omega

theorem actual_fourteen_eight_impossible
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) (hc6 : columnSum c V 6=9)
    (hc7 : columnSum c V 7=14) (hc8 : columnSum c V 8=8)
    (hs5 : columnSum s W 5=8) : False := by
  obtain ⟨_hKV,_hsactual,terminal,b,d,r,_hcactual,_hbactual,_hdactual,
    _hractual,hcolumns,history⟩ :=
    original_fifth_same_c_successor_frame
      t L N M V K W v e a p c s actual original hv
  have hwidth := history.width
  have ht6 : columnSum terminal V 6=9 := by
    rw [hcolumns 6 (by omega)]
    exact hc6
  have ht7 : columnSum terminal V 7=14 := by
    rw [hcolumns 7 (by omega)]
    exact hc7
  have hV := fourteen_seventh_width V W
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W) history ht7
  have ht8 : columnSum terminal V 8=8 := by
    rw [hcolumns 8 hV]
    exact hc8
  exact original_fourteen_eight_impossible V W
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W) history ht6 ht7 ht8 hs5

#print axioms original_fourteen_eight_impossible
#print axioms actual_fourteen_eight_impossible
end Actual196C2BOneFourteenEightTerminalObstruction
