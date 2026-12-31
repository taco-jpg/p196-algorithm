import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightFollowingCoupling
import P196.Actual196FirstGrowingFifteenEThreeEightSuccessor

/-!
The SAME original C/B/D/R/S chain extends its retained run of nines by
one column. Existing fixed-prefix and fifth-output fields are referenced
from their defining module. The two selected eighth alternatives remain.
-/
namespace Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightCoupling
open Actual196FirstGrowingFifteenEThreeEightSuccessor
open Actual196FirstGrowingFifteenEThreeEightFollowingCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeFollowingSuccessorPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeEightSuccessor
    (`Actual196FirstGrowingFifteenEThreeEightSuccessor ++ n.getId)))

private structure NineSuccessorFollowingFields
    (V : Nat) (C B D T U : Nat → Nat) : Prop where
  lower_C_nine : DecimalDigits.carry C 9=0
  lower_B_nine : DecimalDigits.carry B 9=1
  b_reverse_six_nine :
    DecimalDigits.carry B (V-6)=DecimalDigits.carry B (V-9)
  d_reverse_six_nine :
    DecimalDigits.carry B (V-9)=0 →
      DecimalDigits.carry D (V-6)=DecimalDigits.carry D (V-9)
  successor_cases :
    (DecimalDigits.carry B (V-6)=0 ∧ DecimalDigits.carry D (V-6)=1 ∧
      T 5=3 ∧ U 5=7) ∨
    (DecimalDigits.carry B (V-6)=1 ∧ DecimalDigits.carry D (V-6)=0 ∧
      T 5=4 ∧ U 5=8)

private theorem nine_successor_following_fields
    (V W : Nat) (C B D T U : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D T U)
    (hwidth : 9<V) (hc6 : C 6=9) (hc7 : C 7=9) (hc8 : C 8=9)
    (hcb8 : DecimalDigits.carry C (V-8)=1) :
    NineSuccessorFollowingFields V C B D T U := by
  have h8V : 8<V := Nat.lt_trans (by decide : 8<9) hwidth
  have old := (eThreeFollowingSuccessorPrior% nine_nine_successor_eighth_fields)
    V W C B D T U history h8V hc6 hc7
  have hcl8 := (eThreeFollowingSuccessorPrior% NineNineSuccessorEighthFields.lower_C_eight) old
  have hbl8 := (eThreeFollowingSuccessorPrior% NineNineSuccessorEighthFields.lower_B_eight) old
  have hCr8 := (eThreeSevenFolded% reverse_frame) C V 8 history.admissible_C h8V
  simp only [Nat.reduceAdd] at hCr8
  rw [hc8,hcb8] at hCr8
  have hCb9 : DecimalDigits.carry C (V-9)=1 :=
    ((eThreeEightAccepted% nine_column_carry) (DecimalDigits.carry C (V-9))
      ((eThreeSevenFolded% port_bit) C V 9 history.admissible_C)).symm.trans hCr8
  have hB8 := (eThreeSevenFolded% nongrowing_emission) C V 8
    history.admissible_C h8V history.mode_C
  simp only [Nat.reduceAdd] at hB8
  rw [history.map_CB 8 h8V,hc8,hcl8,hCb9] at hB8
  have hb8 : B 8=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB8
  have hcl9 : DecimalDigits.carry C 9=0 := by
    change SevenColumn.carry (C 8) (DecimalDigits.carry C 8)=0
    rw [hc8,hcl8]
    decide +kernel
  have hbl9 : DecimalDigits.carry B 9=1 := by
    change SevenColumn.carry (B 8) (DecimalDigits.carry B 8)=1
    rw [hb8,hbl8]
    decide +kernel
  have hBr8 := (eThreeSevenFolded% reverse_frame) B V 8 history.admissible_B h8V
  simp only [Nat.reduceAdd] at hBr8
  rw [hb8,(eThreeEightAccepted% nine_column_carry) (DecimalDigits.carry B (V-9))
    ((eThreeSevenFolded% port_bit) B V 9 history.admissible_B)] at hBr8
  have hb69 : DecimalDigits.carry B (V-6)=DecimalDigits.carry B (V-9) :=
    ((eThreeFollowingSuccessorPrior% NineNineSuccessorEighthFields.b_reverse_six_eight) old).trans
      hBr8.symm
  have hd69 : DecimalDigits.carry B (V-9)=0 →
      DecimalDigits.carry D (V-6)=DecimalDigits.carry D (V-9) := by
    intro hb9zero
    have hb8zero : DecimalDigits.carry B (V-8)=0 := hBr8.symm.trans hb9zero
    have hD8 := (eThreeSevenFolded% nongrowing_emission) B V 8
      history.admissible_B h8V history.mode_B
    simp only [Nat.reduceAdd] at hD8
    rw [history.map_BD 8 h8V,hb8,hbl8,hb9zero] at hD8
    have hd8 : D 8=9 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD8
    have hDr8 := (eThreeSevenFolded% reverse_frame) D V 8 history.admissible_D h8V
    simp only [Nat.reduceAdd] at hDr8
    rw [hd8,(eThreeEightAccepted% nine_column_carry) (DecimalDigits.carry D (V-9))
      ((eThreeSevenFolded% port_bit) D V 9 history.admissible_D)] at hDr8
    exact ((eThreeFollowingSuccessorPrior% NineNineSuccessorEighthFields.d_reverse_six_eight)
      old hb8zero).trans hDr8.symm
  exact ⟨hcl9,hbl9,hb69,hd69,
    (eThreeFollowingSuccessorPrior% NineNineSuccessorEighthFields.successor_cases) old⟩

private theorem middle_ninth_impossible
    (V W : Nat) (C B D T U : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D T U)
    (fields : NineSuccessorFollowingFields V C B D T U)
    (hwidth : 9<V) (hc9 : C 9=10 ∨ C 9=11) : False := by
  have hB9 := (eThreeSevenFolded% nongrowing_emission) C V 9
    history.admissible_C hwidth history.mode_C
  have hD9 := (eThreeSevenFolded% nongrowing_emission) B V 9
    history.admissible_B hwidth history.mode_B
  have hBr9 := (eThreeSevenFolded% reverse_frame) B V 9 history.admissible_B hwidth
  have hDr9 := (eThreeSevenFolded% reverse_frame) D V 9 history.admissible_D hwidth
  simp only [Nat.reduceAdd] at hB9 hD9 hBr9 hDr9
  rw [history.map_CB 9 hwidth,fields.lower_C_nine] at hB9
  rw [history.map_BD 9 hwidth,fields.lower_B_nine] at hD9
  obtain ⟨hb9,hd9⟩ := middle_two_nongrowing_reverse_zero
    (C 9) (B 9) (D 9) (DecimalDigits.carry C (V-10))
    (DecimalDigits.carry B (V-10)) (DecimalDigits.carry D (V-10))
    (DecimalDigits.carry B (V-9)) (DecimalDigits.carry D (V-9))
    hc9
    ((eThreeSevenFolded% port_bit) C V 10 history.admissible_C)
    ((eThreeSevenFolded% port_bit) B V 10 history.admissible_B)
    ((eThreeSevenFolded% port_bit) D V 10 history.admissible_D)
    hB9 hBr9 hD9 hDr9
  have hb6 : DecimalDigits.carry B (V-6)=0 := fields.b_reverse_six_nine.trans hb9
  have hd6 : DecimalDigits.carry D (V-6)=0 := (fields.d_reverse_six_nine hb9).trans hd9
  rcases fields.successor_cases with hseven | height
  · exact Nat.one_ne_zero (hseven.2.1.symm.trans hd6)
  · exact Nat.one_ne_zero (height.1.symm.trans hb6)

private theorem nine_to_eleven_cases (c : Nat) (hlo : 9≤c) (hhi : c≤11) :
    c=9 ∨ c=10 ∨ c=11 := by omega

private theorem nine_terminal_values (F E A P C G FR : Nat)
    (hF : F=1+G) (hE : E=2*F+1+FR)
    (hA : A=E+10) (hP : P=E+7) (hC : C=E+5) (hc : C=9) :
    F=1 ∧ E=4 ∧ A=14 ∧ P=11 ∧ G=0 ∧ FR=1 := by omega

private theorem original_two_nines_back_eight
    (V W : Nat) (C B D T U : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D T U)
    (hwidth : 9<V) (hc6 : C 6=9) (hc7 : C 7=9) :
    DecimalDigits.carry C (V-8)=1 := by
  have h6V : 6<V := Nat.lt_trans (by decide : 6<9) hwidth
  have h7V : 7<V := Nat.lt_trans (by decide : 7<9) hwidth
  have hCr6 := (eThreeSevenFolded% reverse_frame) C V 6 history.admissible_C h6V
  have hCr7 := (eThreeSevenFolded% reverse_frame) C V 7 history.admissible_C h7V
  simp only [Nat.reduceAdd] at hCr6 hCr7
  rw [hc6,history.back_C_six] at hCr6
  have hCb7 : DecimalDigits.carry C (V-7)=1 :=
    ((eThreeEightAccepted% nine_column_carry) (DecimalDigits.carry C (V-7))
      ((eThreeSevenFolded% port_bit) C V 7 history.admissible_C)).symm.trans hCr6
  rw [hc7,hCb7] at hCr7
  exact ((eThreeEightAccepted% nine_column_carry) (DecimalDigits.carry C (V-8))
    ((eThreeSevenFolded% port_bit) C V 8 history.admissible_C)).symm.trans hCr7

theorem original_nine_nine_nine_following
    (V W : Nat) (C B D T U : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D T U)
    (hwidth : 9<V) (hc6 : C 6=9) (hc7 : C 7=9) (hc8 : C 8=9)
    (hc9lo : 9≤C 9) (hc9hi : C 9≤11) : C 9=9 := by
  have hcb8 := original_two_nines_back_eight V W C B D T U history hwidth hc6 hc7
  have fields := nine_successor_following_fields
    V W C B D T U history hwidth hc6 hc7 hc8 hcb8
  rcases nine_to_eleven_cases (C 9) hc9lo hc9hi with hnine | hten | heleven
  · exact hnine
  · exact False.elim (middle_ninth_impossible V W C B D T U
      history fields hwidth (Or.inl hten))
  · exact False.elim (middle_ninth_impossible V W C B D T U
      history fields hwidth (Or.inr heleven))

structure FifteenEThreeEightFollowingSuccessorFrame
    (R K S L N M V W v : Nat) (r q j I H G F E A P C B D T U : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat) : Prop where
  previous : FifteenEThreeEightFollowingFrame R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n
  same_successors : OriginalJZeroSuccessorFrame V W C B D T U
  terminal_nine : C 8=9 →
    F 9=1 ∧ E 9=4 ∧ A 9=14 ∧ P 9=11 ∧ C 9=9 ∧
      DecimalDigits.carry G (L-10)=0 ∧ DecimalDigits.carry F (L-10)=1
  terminal_twelve : C 8=12 → U 5=7

theorem fifteen_e_three_eight_following_successor_frame
    (R K S L N M V W v : Nat) (r q j I H G F E A P C B D T U : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (following : FifteenEThreeEightFollowingFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (successors : OriginalJZeroSuccessorFrame V W C B D T U) :
    FifteenEThreeEightFollowingSuccessorFrame R K S L N M V W v
      r q j I H G F E A P C B D T U a b c d e f g h x y z v0 w n := by
  have eight := following.previous_eighth
  obtain ⟨_h9K,_h9S,_h9L,_h9N,_h9M,h9V⟩ := following.following_widths
  refine ⟨following,successors,?_,?_⟩
  · intro hc8
    obtain ⟨hFshape,_hflo,_hfhi,_helo,_hehi,hFE,hEA,hAP,hPC,hclo,hchi⟩ :=
      following.nine_following hc8
    have hc9 : C 9=9 := original_nine_nine_nine_following
      V W C B D T U successors h9V eight.c_six eight.c_seven hc8 hclo hchi
    obtain ⟨hF,hE,hA,hP,hG,hFR⟩ := nine_terminal_values
      (F 9) (E 9) (A 9) (P 9) (C 9)
      (DecimalDigits.carry G (L-10)) (DecimalDigits.carry F (L-10))
      hFshape hFE hEA hAP hPC hc9
    exact ⟨hF,hE,hA,hP,hc9,hG,hFR⟩
  · intro hc12
    have hcases := original_nine_nine_eighth_cases V W C B D T U
      successors eight.width_eighth eight.c_six eight.c_seven
      eight.c_eight_lower eight.c_eight_upper
    rcases hcases with hnine | htwelve
    · have hbad : (9:Nat)=12 := hnine.symm.trans hc12
      cases hbad
    · exact htwelve.2

#print axioms original_nine_nine_nine_following
#print axioms fifteen_e_three_eight_following_successor_frame

end Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor
