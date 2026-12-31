import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightSuccessor

/-!
A terminal-twelve successor frame cannot have zero in its next column.
The exact accepted prefix-field extraction is reused without copying its proof.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveNextPositive
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeSevenCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeTwelvePrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeEightSuccessor
    (`Actual196FirstGrowingFifteenEThreeEightSuccessor ++ n.getId)))

private theorem nonzero_positive
    (c : Nat) (hc : c≠0) : 1≤c := by omega

private theorem twelve_zero_adjacent_reverse_zero
    (b8 b9 d8 d9 bl9 c9 c10 b9r b10r d9r d10r b8r d8r : Nat)
    (hc10 : c10<2) (hb10 : b10r<2) (hd10 : d10r<2)
    (hCr9 : SevenColumn.carry 0 c10=c9)
    (hB8 : b8=lowDigit 12 0+lowDigit 12 c9)
    (hBl9 : bl9=SevenColumn.carry b8 1)
    (hB9 : b9=lowDigit 0 1+lowDigit 0 c10)
    (hBr8 : SevenColumn.carry b8 b9r=b8r)
    (hBr9 : SevenColumn.carry b9 b10r=b9r)
    (hD8 : d8=lowDigit b8 1+lowDigit b8 b9r)
    (hD9 : d9=lowDigit b9 bl9+lowDigit b9 b10r)
    (hDr8 : SevenColumn.carry d8 d9r=d8r)
    (hDr9 : SevenColumn.carry d9 d10r=d9r) :
    b8r=0 ∧ d8r=0 := by
  have hc9 : c9=0 := hCr9.symm.trans
    ((eThreeEightAccepted% small_column_carry) 0 c10 (by decide) hc10)
  have hb8 : b8=4 := by
    simpa only [hc9,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB8
  have hbl9 : bl9=0 := by
    rw [hb8] at hBl9
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hBl9
  have hCdigit := (eThreeEightAccepted% small_column_digit) 0 c10 (by omega)
  have hb9 : b9=1+c10 := by
    rw [hCdigit] at hB9
    simpa only [lowDigit,Nat.zero_add,Nat.reduceAdd,Nat.reduceMod] using hB9
  have hb9u : b9≤8 := by omega
  have hb9zero : b9r=0 := hBr9.symm.trans
    ((eThreeEightAccepted% small_column_carry) b9 b10r hb9u hb10)
  have hd8 : d8=9 := by
    simpa only [hb8,hb9zero,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD8
  have hb9left := (eThreeEightAccepted% small_column_digit) b9 0 (by omega)
  have hb9right := (eThreeEightAccepted% small_column_digit) b9 b10r (by omega)
  rw [hbl9,hb9left,hb9right] at hD9
  have hd9u : d9≤8 := by omega
  have hd9zero : d9r=0 := hDr9.symm.trans
    ((eThreeEightAccepted% small_column_carry) d9 d10r hd9u hd10)
  rw [hb8,hb9zero] at hBr8
  rw [hd8,hd9zero] at hDr8
  constructor
  · simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hBr8.symm
  · simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hDr8.symm

theorem original_nine_nine_twelve_next_positive
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 9<V) (hc6 : C 6=9) (hc7 : C 7=9) (hc8 : C 8=12) :
    1≤C 9 := by
  apply nonzero_positive (C 9)
  intro hc9
  have h8V : 8<V := Nat.lt_trans (by decide : 8<9) hwidth
  have old := (eThreeTwelvePrior% nine_nine_successor_eighth_fields)
    V W C B D R S history h8V hc6 hc7
  have hcl8 := (eThreeTwelvePrior% NineNineSuccessorEighthFields.lower_C_eight) old
  have hbl8 := (eThreeTwelvePrior% NineNineSuccessorEighthFields.lower_B_eight) old
  have hcl9 : DecimalDigits.carry C 9=1 := by
    change SevenColumn.carry (C 8) (DecimalDigits.carry C 8)=1
    rw [hc8,hcl8]
    all_goals decide +kernel
  have hbl9 : DecimalDigits.carry B 9=SevenColumn.carry (B 8) 1 := by
    change SevenColumn.carry (B 8) (DecimalDigits.carry B 8)=_
    rw [hbl8]
  have hB8 := (eThreeSevenFolded% nongrowing_emission) C V 8
    history.admissible_C h8V history.mode_C
  have hB9 := (eThreeSevenFolded% nongrowing_emission) C V 9
    history.admissible_C hwidth history.mode_C
  have hD8 := (eThreeSevenFolded% nongrowing_emission) B V 8
    history.admissible_B h8V history.mode_B
  have hD9 := (eThreeSevenFolded% nongrowing_emission) B V 9
    history.admissible_B hwidth history.mode_B
  simp only [Nat.reduceAdd] at hB8 hB9 hD8 hD9
  rw [history.map_CB 8 h8V,hc8,hcl8] at hB8
  rw [history.map_CB 9 hwidth,hc9,hcl9] at hB9
  rw [history.map_BD 8 h8V,hbl8] at hD8
  rw [history.map_BD 9 hwidth] at hD9
  have hCr9 := (eThreeSevenFolded% reverse_frame) C V 9 history.admissible_C hwidth
  have hBr8 := (eThreeSevenFolded% reverse_frame) B V 8 history.admissible_B h8V
  have hBr9 := (eThreeSevenFolded% reverse_frame) B V 9 history.admissible_B hwidth
  have hDr8 := (eThreeSevenFolded% reverse_frame) D V 8 history.admissible_D h8V
  have hDr9 := (eThreeSevenFolded% reverse_frame) D V 9 history.admissible_D hwidth
  simp only [Nat.reduceAdd] at hCr9 hBr8 hBr9 hDr8 hDr9
  rw [hc9] at hCr9
  obtain ⟨hb8zero,hd8zero⟩ := twelve_zero_adjacent_reverse_zero
    (B 8) (B 9) (D 8) (D 9) (DecimalDigits.carry B 9)
    (DecimalDigits.carry C (V-9)) (DecimalDigits.carry C (V-10))
    (DecimalDigits.carry B (V-9)) (DecimalDigits.carry B (V-10))
    (DecimalDigits.carry D (V-9)) (DecimalDigits.carry D (V-10))
    (DecimalDigits.carry B (V-8)) (DecimalDigits.carry D (V-8))
    ((eThreeSevenFolded% port_bit) C V 10 history.admissible_C)
    ((eThreeSevenFolded% port_bit) B V 10 history.admissible_B)
    ((eThreeSevenFolded% port_bit) D V 10 history.admissible_D)
    hCr9 hB8 hbl9 hB9 hBr8 hBr9 hD8 hD9 hDr8 hDr9
  have hb6zero : DecimalDigits.carry B (V-6)=0 :=
    ((eThreeTwelvePrior% NineNineSuccessorEighthFields.b_reverse_six_eight) old).trans hb8zero
  have hd6zero : DecimalDigits.carry D (V-6)=0 :=
    ((eThreeTwelvePrior% NineNineSuccessorEighthFields.d_reverse_six_eight)
      old hb8zero).trans hd8zero
  rcases (eThreeTwelvePrior% NineNineSuccessorEighthFields.successor_cases) old with hseven | height
  · exact Nat.one_ne_zero (hseven.2.1.symm.trans hd6zero)
  · exact Nat.one_ne_zero (height.1.symm.trans hb6zero)

#print axioms original_nine_nine_twelve_next_positive

end Actual196FirstGrowingFifteenEThreeTwelveNextPositive
