import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightCoupling
import P196.Actual196C2BOneJZeroPositiveBoundaryCoupling
import P196.Actual196C2BOneEarlierFifthSuccessorScalar

/-!
The selected ninth coefficient is constrained by the SAME original successor
frame. Accepted earlier-fifth scalar cases are reused directly. The extraction
of fixed prefix carry values follows the accepted positive-boundary adapter,
with zero independent credit for that fixed-prefix normalization.
-/
namespace Actual196FirstGrowingFifteenEThreeEightSuccessor
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneEarlierFifthSuccessorScalar
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem fixed_prefix_lower_carries
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S) :
    C 5=7 ∧ DecimalDigits.carry C 5=0 ∧ DecimalDigits.carry C 6=0 ∧
      DecimalDigits.carry B 5=1 ∧ DecimalDigits.carry D 5=0 ∧
      DecimalDigits.carry R 5=0 ∧ R 4=4 := by
  have hc0 : C 0=1 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 0 0) history.prefix_C
    change C 0=1 at hp
    exact hp
  have hc1 : C 1=4 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 1 0) history.prefix_C
    change C 1=4 at hp
    exact hp
  have hc2 : C 2=7 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 2 0) history.prefix_C
    change C 2=7 at hp
    exact hp
  have hc3 : C 3=4 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 3 0) history.prefix_C
    change C 3=4 at hp
    exact hp
  have hc4 : C 4=5 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 4 0) history.prefix_C
    change C 4=5 at hp
    exact hp
  have hc5 : C 5=7 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 5 0) history.prefix_C
    change C 5=7 at hp
    exact hp
  have hb0 : B 0=2 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 0 0) history.prefix_B
    change B 0=2 at hp
    exact hp
  have hb1 : B 1=8 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 1 0) history.prefix_B
    change B 1=8 at hp
    exact hp
  have hb2 : B 2=14 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 2 0) history.prefix_B
    change B 2=14 at hp
    exact hp
  have hb3 : B 3=8 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 3 0) history.prefix_B
    change B 3=8 at hp
    exact hp
  have hb4 : B 4=10 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 4 0) history.prefix_B
    change B 4=10 at hp
    exact hp
  have hd0 : D 0=4 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 0 0) history.prefix_D
    change D 0=4 at hp
    exact hp
  have hd1 : D 1=17 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 1 0) history.prefix_D
    change D 1=17 at hp
    exact hp
  have hd2 : D 2=8 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 2 0) history.prefix_D
    change D 2=8 at hp
    exact hp
  have hd3 : D 3=18 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 3 0) history.prefix_D
    change D 3=18 at hp
    exact hp
  have hd4 : D 4=1 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 4 0) history.prefix_D
    change D 4=1 at hp
    exact hp
  have hr0 : R 0=9 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 0 0) history.prefix_R
    change R 0=9 at hp
    exact hp
  have hr1 : R 1=14 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 1 0) history.prefix_R
    change R 1=14 at hp
    exact hp
  have hr2 : R 2=18 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 2 0) history.prefix_R
    change R 2=18 at hp
    exact hp
  have hr3 : R 3=16 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 3 0) history.prefix_R
    change R 3=16 at hp
    exact hp
  have hr4 : R 4=4 := by
    have hp := congrArg (fun xs : List Nat => xs.getD 4 0) history.prefix_R
    change R 4=4 at hp
    exact hp
  have hcl5 : DecimalDigits.carry C 5=0 := by
    simp only [DecimalDigits.carry,hc0,hc1,hc2,hc3,hc4,Nat.reduceAdd,Nat.reduceDiv]
  have hcl6 : DecimalDigits.carry C 6=0 := by
    change (C 5+DecimalDigits.carry C 5)/10=0
    rw [hc5,hcl5]
  have hbl5 : DecimalDigits.carry B 5=1 := by
    simp only [DecimalDigits.carry,hb0,hb1,hb2,hb3,hb4,Nat.reduceAdd,Nat.reduceDiv]
  have hdl5 : DecimalDigits.carry D 5=0 := by
    simp only [DecimalDigits.carry,hd0,hd1,hd2,hd3,hd4,Nat.reduceAdd,Nat.reduceDiv]
  have hrl5 : DecimalDigits.carry R 5=0 := by
    simp only [DecimalDigits.carry,hr0,hr1,hr2,hr3,hr4,Nat.reduceAdd,Nat.reduceDiv]
  exact ⟨hc5,hcl5,hcl6,hbl5,hdl5,hrl5,hr4⟩

private theorem fifth_output_reverse_one
    (b d r : Nat) (hb : b<2) (hr : r<2)
    (hem : d=SevenColumn.lowDigit 15 1+SevenColumn.lowDigit 15 b) :
    SevenColumn.carry d r=1 := by
  have hd := (eThreeEightAccepted% high_column_digit) 15 b
    (by decide) (by decide) hb
  rw [hd] at hem
  simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
  have hlo : 10≤d := by omega
  have hhi : d≤18 := by omega
  exact (eThreeEightAccepted% high_column_carry) d r hlo hhi hr

private structure NineNineSuccessorEighthFields
    (V : Nat) (C B D R S : Nat → Nat) : Prop where
  lower_C_eight : DecimalDigits.carry C 8=0
  lower_B_eight : DecimalDigits.carry B 8=1
  b_six : B 6=9
  b_seven : B 7=9
  b_reverse_six_eight :
    DecimalDigits.carry B (V-6)=DecimalDigits.carry B (V-8)
  d_reverse_six_eight :
    DecimalDigits.carry B (V-8)=0 →
      DecimalDigits.carry D (V-6)=DecimalDigits.carry D (V-8)
  successor_cases :
    (DecimalDigits.carry B (V-6)=0 ∧ DecimalDigits.carry D (V-6)=1 ∧
      R 5=3 ∧ S 5=7) ∨
    (DecimalDigits.carry B (V-6)=1 ∧ DecimalDigits.carry D (V-6)=0 ∧
      R 5=4 ∧ S 5=8)

private theorem nine_nine_successor_eighth_fields
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 8<V) (hc6 : C 6=9) (hc7 : C 7=9) :
    NineNineSuccessorEighthFields V C B D R S := by
  have h5V : 5<V := Nat.lt_trans (by decide : 5<8) hwidth
  have h6V : 6<V := Nat.lt_trans (by decide : 6<8) hwidth
  have h7V : 7<V := Nat.lt_trans (by decide : 7<8) hwidth
  have h5W : 5<W := by
    have h := history.width_RS
    omega
  obtain ⟨hc5,hcl5,hcl6,hbl5,hdl5,hrl5,hr4⟩ :=
    fixed_prefix_lower_carries V W C B D R S history
  have hC7bit := (eThreeSevenFolded% port_bit) C V 7 history.admissible_C
  have hC8bit := (eThreeSevenFolded% port_bit) C V 8 history.admissible_C
  have hCr6 := (eThreeSevenFolded% reverse_frame) C V 6 history.admissible_C h6V
  simp only [Nat.reduceAdd] at hCr6
  rw [hc6,history.back_C_six] at hCr6
  have hCback7 : DecimalDigits.carry C (V-7)=1 :=
    ((eThreeEightAccepted% nine_column_carry)
      (DecimalDigits.carry C (V-7)) hC7bit).symm.trans hCr6
  have hCr7 := (eThreeSevenFolded% reverse_frame) C V 7 history.admissible_C h7V
  simp only [Nat.reduceAdd] at hCr7
  rw [hc7,hCback7] at hCr7
  have hCback8 : DecimalDigits.carry C (V-8)=1 :=
    ((eThreeEightAccepted% nine_column_carry)
      (DecimalDigits.carry C (V-8)) hC8bit).symm.trans hCr7
  have hcl7 : DecimalDigits.carry C 7=0 := by
    change (C 6+DecimalDigits.carry C 6)/10=0
    rw [hc6,hcl6]
  have hcl8 : DecimalDigits.carry C 8=0 := by
    change (C 7+DecimalDigits.carry C 7)/10=0
    rw [hc7,hcl7]
  have hB5 := (eThreeSevenFolded% nongrowing_emission) C V 5
    history.admissible_C h5V history.mode_C
  simp only [Nat.reduceAdd] at hB5
  rw [history.map_CB 5 h5V,hc5,hcl5,history.back_C_six] at hB5
  have hb5 : B 5=15 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB5
  have hB6 := (eThreeSevenFolded% nongrowing_emission) C V 6
    history.admissible_C h6V history.mode_C
  simp only [Nat.reduceAdd] at hB6
  rw [history.map_CB 6 h6V,hc6,hcl6,hCback7] at hB6
  have hb6 : B 6=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB6
  have hB7 := (eThreeSevenFolded% nongrowing_emission) C V 7
    history.admissible_C h7V history.mode_C
  simp only [Nat.reduceAdd] at hB7
  rw [history.map_CB 7 h7V,hc7,hcl7,hCback8] at hB7
  have hb7 : B 7=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB7
  have hbl6 : DecimalDigits.carry B 6=1 := by
    change (B 5+DecimalDigits.carry B 5)/10=1
    rw [hb5,hbl5]
  have hbl7 : DecimalDigits.carry B 7=1 := by
    change (B 6+DecimalDigits.carry B 6)/10=1
    rw [hb6,hbl6]
  have hbl8 : DecimalDigits.carry B 8=1 := by
    change (B 7+DecimalDigits.carry B 7)/10=1
    rw [hb7,hbl7]
  have hBr6 := (eThreeSevenFolded% reverse_frame) B V 6 history.admissible_B h6V
  have hBr7 := (eThreeSevenFolded% reverse_frame) B V 7 history.admissible_B h7V
  simp only [Nat.reduceAdd] at hBr6 hBr7
  rw [hb6,(eThreeEightAccepted% nine_column_carry)
    (DecimalDigits.carry B (V-7))
    ((eThreeSevenFolded% port_bit) B V 7 history.admissible_B)] at hBr6
  rw [hb7,(eThreeEightAccepted% nine_column_carry)
    (DecimalDigits.carry B (V-8))
    ((eThreeSevenFolded% port_bit) B V 8 history.admissible_B)] at hBr7
  have hb68 : DecimalDigits.carry B (V-6)=DecimalDigits.carry B (V-8) :=
    hBr6.symm.trans hBr7.symm
  have hD5 := (eThreeSevenFolded% nongrowing_emission) B V 5
    history.admissible_B h5V history.mode_B
  simp only [Nat.reduceAdd] at hD5
  rw [history.map_BD 5 h5V,hb5,hbl5] at hD5
  have hD6 := (eThreeSevenFolded% nongrowing_emission) B V 6
    history.admissible_B h6V history.mode_B
  simp only [Nat.reduceAdd] at hD6
  rw [history.map_BD 6 h6V,hb6,hbl6] at hD6
  have hD7 := (eThreeSevenFolded% nongrowing_emission) B V 7
    history.admissible_B h7V history.mode_B
  simp only [Nat.reduceAdd] at hD7
  rw [history.map_BD 7 h7V,hb7,hbl7] at hD7
  have hd68 : DecimalDigits.carry B (V-8)=0 →
      DecimalDigits.carry D (V-6)=DecimalDigits.carry D (V-8) := by
    intro hb8zero
    have hb7zero : DecimalDigits.carry B (V-7)=0 := hBr7.symm.trans hb8zero
    have hd6 : D 6=9 := by
      simpa only [hb7zero,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD6
    have hd7 : D 7=9 := by
      simpa only [hb8zero,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD7
    have hDr6 := (eThreeSevenFolded% reverse_frame) D V 6 history.admissible_D h6V
    have hDr7 := (eThreeSevenFolded% reverse_frame) D V 7 history.admissible_D h7V
    simp only [Nat.reduceAdd] at hDr6 hDr7
    rw [hd6,(eThreeEightAccepted% nine_column_carry)
      (DecimalDigits.carry D (V-7))
      ((eThreeSevenFolded% port_bit) D V 7 history.admissible_D)] at hDr6
    rw [hd7,(eThreeEightAccepted% nine_column_carry)
      (DecimalDigits.carry D (V-8))
      ((eThreeSevenFolded% port_bit) D V 8 history.admissible_D)] at hDr7
    exact hDr6.symm.trans hDr7.symm
  have hR5 := (eThreeSevenFolded% nongrowing_emission) D V 5
    history.admissible_D h5V history.mode_D
  simp only [Nat.reduceAdd] at hR5
  rw [history.map_DR 5 h5V,hdl5] at hR5
  have hRr5 := (eThreeSevenFolded% reverse_frame) R V 5 history.admissible_R h5V
  simp only [Nat.reduceAdd] at hRr5
  have hS5 := (eThreeSevenFolded% growing_emission) R V 5
    history.admissible_R h5V (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS5
  rw [history.map_RS 5 h5W,hrl5,hr4] at hS5
  have hBbit6 := (eThreeSevenFolded% port_bit) B V 6 history.admissible_B
  have hDbit6 := (eThreeSevenFolded% port_bit) D V 6 history.admissible_D
  have hRbit6 := (eThreeSevenFolded% port_bit) R V 6 history.admissible_R
  have hDback := fifth_output_reverse_one
    (DecimalDigits.carry B (V-6)) (D 5) (DecimalDigits.carry D (V-6))
    hBbit6 hDbit6 hD5
  obtain ⟨_hCback,_hRback,hcases⟩ := earlier_fifth_successor_cases
    1 (DecimalDigits.carry B (V-6)) (DecimalDigits.carry D (V-6))
    (DecimalDigits.carry R (V-6)) (B 5) (D 5) (R 5)
    (DecimalDigits.carry R (V-5)) (S 5)
    (by decide) hBbit6 hDbit6 hRbit6 hB5
    (by simpa only [hb5] using hD5)
    hDback hR5 hRr5 hS5 history.terminal_sixth
  exact ⟨hcl8,hbl8,hb6,hb7,hb68,hd68,hcases⟩

private theorem middle_eighth_impossible
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (fields : NineNineSuccessorEighthFields V C B D R S)
    (hwidth : 8<V) (hc8 : C 8=10 ∨ C 8=11) : False := by
  have hB8 := (eThreeSevenFolded% nongrowing_emission) C V 8
    history.admissible_C hwidth history.mode_C
  simp only [Nat.reduceAdd] at hB8
  rw [history.map_CB 8 hwidth,fields.lower_C_eight] at hB8
  have hD8 := (eThreeSevenFolded% nongrowing_emission) B V 8
    history.admissible_B hwidth history.mode_B
  simp only [Nat.reduceAdd] at hD8
  rw [history.map_BD 8 hwidth,fields.lower_B_eight] at hD8
  have hBr8 := (eThreeSevenFolded% reverse_frame) B V 8 history.admissible_B hwidth
  have hDr8 := (eThreeSevenFolded% reverse_frame) D V 8 history.admissible_D hwidth
  simp only [Nat.reduceAdd] at hBr8 hDr8
  obtain ⟨hb8,hd8⟩ := middle_two_nongrowing_reverse_zero
    (C 8) (B 8) (D 8) (DecimalDigits.carry C (V-9))
    (DecimalDigits.carry B (V-9)) (DecimalDigits.carry D (V-9))
    (DecimalDigits.carry B (V-8)) (DecimalDigits.carry D (V-8))
    hc8
    ((eThreeSevenFolded% port_bit) C V 9 history.admissible_C)
    ((eThreeSevenFolded% port_bit) B V 9 history.admissible_B)
    ((eThreeSevenFolded% port_bit) D V 9 history.admissible_D)
    hB8 hBr8 hD8 hDr8
  have hb6 : DecimalDigits.carry B (V-6)=0 := fields.b_reverse_six_eight.trans hb8
  have hd6 : DecimalDigits.carry D (V-6)=0 := (fields.d_reverse_six_eight hb8).trans hd8
  rcases fields.successor_cases with hc | hc
  · exact Nat.one_ne_zero (hc.2.1.symm.trans hd6)
  · exact Nat.one_ne_zero (hc.1.symm.trans hb6)

private theorem twelve_eighth_terminal_seven
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (fields : NineNineSuccessorEighthFields V C B D R S)
    (hwidth : 8<V) (hc8 : C 8=12) : S 5=7 := by
  have hB8 := (eThreeSevenFolded% nongrowing_emission) C V 8
    history.admissible_C hwidth history.mode_C
  simp only [Nat.reduceAdd] at hB8
  rw [history.map_CB 8 hwidth,fields.lower_C_eight] at hB8
  have hBr8 := (eThreeSevenFolded% reverse_frame) B V 8 history.admissible_B hwidth
  simp only [Nat.reduceAdd] at hBr8
  have hb8 := ten_twelve_nongrowing_reverse_zero (C 8) (B 8)
    (DecimalDigits.carry C (V-9)) (DecimalDigits.carry B (V-9))
    (DecimalDigits.carry B (V-8))
    (by simpa only [hc8] using (by decide : 10≤12))
    (by simpa only [hc8] using (by decide : 12≤12))
    ((eThreeSevenFolded% port_bit) C V 9 history.admissible_C)
    ((eThreeSevenFolded% port_bit) B V 9 history.admissible_B) hB8 hBr8
  have hb6 : DecimalDigits.carry B (V-6)=0 := fields.b_reverse_six_eight.trans hb8
  rcases fields.successor_cases with hc | hc
  · exact hc.2.2.2
  · exact False.elim (Nat.one_ne_zero (hc.1.symm.trans hb6))

private theorem nine_to_twelve_cases (c : Nat) (hlo : 9≤c) (hhi : c≤12) :
    c=9 ∨ c=10 ∨ c=11 ∨ c=12 := by omega

theorem original_nine_nine_eighth_cases
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 8<V) (hc6 : C 6=9) (hc7 : C 7=9)
    (hc8lo : 9≤C 8) (hc8hi : C 8≤12) :
    C 8=9 ∨ (C 8=12 ∧ S 5=7) := by
  have fields := nine_nine_successor_eighth_fields V W C B D R S history hwidth hc6 hc7
  rcases nine_to_twelve_cases (C 8) hc8lo hc8hi with hc9 | hc10 | hc11 | hc12
  · exact Or.inl hc9
  · exact False.elim (middle_eighth_impossible V W C B D R S history fields
      hwidth (Or.inl hc10))
  · exact False.elim (middle_eighth_impossible V W C B D R S history fields
      hwidth (Or.inr hc11))
  · exact Or.inr ⟨hc12,twelve_eighth_terminal_seven V W C B D R S history fields
      hwidth hc12⟩

theorem fifteen_e_three_eight_successor_cases
    (K J L N M V W v : Nat) (q j I H G F E A P C B D R S : Nat → Nat)
    (a b c d e f g h : Nat)
    (ports : FifteenEThreeEightFrame K J L N M V v q j I H G F E A P C
      a b c d e f g h)
    (successors : OriginalJZeroSuccessorFrame V W C B D R S) :
    FifteenEThreeEightFrame K J L N M V v q j I H G F E A P C a b c d e f g h ∧
      OriginalJZeroSuccessorFrame V W C B D R S ∧
      (C 8=9 ∨ (C 8=12 ∧ S 5=7)) := by
  exact ⟨ports,successors,original_nine_nine_eighth_cases V W C B D R S
    successors ports.width_eighth ports.c_six ports.c_seven
    ports.c_eight_lower ports.c_eight_upper⟩

#print axioms original_nine_nine_eighth_cases
#print axioms fifteen_e_three_eight_successor_cases
end Actual196FirstGrowingFifteenEThreeEightSuccessor
