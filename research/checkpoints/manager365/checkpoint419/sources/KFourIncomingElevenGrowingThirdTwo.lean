import P196.Direct196Nongrowth.KFourIncomingElevenForward

/-!
A four-column contradiction on the SAME growing-earlier incoming11 arm.
The three original nongrowing rows and the preceding growing map supply
every cut. No center induction, extra prefix lookup, or arbitrary-row
replacement is used. Flat2/12 and the growing post-third2 arm remain.
SOURCE_ONLY_UNCOMPILED; no native execution or new admission.
-/
namespace Direct196Nongrowth.KFourIncomingElevenGrowingThirdTwo

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenEarlierThird
open Direct196Nongrowth.KFourIncomingElevenForward

set_option autoImplicit false
set_option Elab.async false

private theorem terminal_one_reset
    (q a b z : Nat → Nat) (L : Nat)
    (terminal : LargeSecondTerminalAt q a b z L)
    (room : 3 ≤ L) (second : q 1 = 3) (one : q 2 = 1) :
    a 2 = 2 ∧ b 2 = 4 ∧ carry q (L - 3) = 0 ∧
      carry a (L - 3) = 0 ∧ carry b (L - 3) = 0 := by
  have qa := terminal.admissible.1
  have aa := terminal.admissible.2.1
  have ba := terminal.admissible.2.2
  have qBit := carry_bounded q L qa.2.2.1 (L - 3) (by omega)
  have aBit := carry_bounded a L aa.2.2.1 (L - 3) (by omega)
  have bBit := carry_bounded b L ba.2.2.1 (L - 3) (by omega)
  have qLowTwo : carry q 2 = 0 := terminal.ordinary.2.1
  have aLowTwo : carry a 2 = 0 := terminal.ordinary.2.2.2.1
  have bLowTwo : carry b 2 = 1 := by
    rcases terminal.from_three second with first | secondCase | thirdCase
    · exact first.2.2.1
    · exact secondCase.2.2.1
    · exact thirdCase.2.2.1
  have index : L - 1 - 2 = L - 3 := by omega
  have qCell := folded_carry_transition q L 2 (by omega) qa.2.2.2.1
  have qOrdinary := qCell.1
  have qReflected := qCell.2
  rw [index] at qReflected
  have qLow : carry q 3 = 0 := by omega
  have qHigh : carry q (L - 2) = 0 := by omega
  have qEmission := next_column_no_overflow q L 2 (by omega)
    qa.2.2.2.1 terminal.zero.1
  rw [index, ← terminal.rows.1] at qEmission
  have aRange : 2 ≤ a 2 ∧ a 2 ≤ 3 := by omega
  have aCell := folded_carry_transition a L 2 (by omega) aa.2.2.2.1
  have aOrdinary := aCell.1
  have aReflected := aCell.2
  rw [index] at aReflected
  have aLow : carry a 3 = 0 := by omega
  have aHigh : carry a (L - 2) = 0 := by omega
  have aEmission := next_column_no_overflow a L 2 (by omega)
    aa.2.2.2.1 terminal.zero.2.1
  rw [index, ← terminal.rows.2.1] at aEmission
  have bRange : 4 ≤ b 2 ∧ b 2 ≤ 7 := by omega
  have bCell := folded_carry_transition b L 2 (by omega) ba.2.2.2.1
  have bOrdinary := bCell.1
  have bReflected := bCell.2
  rw [index] at bReflected
  have bLow : carry b 3 = 0 := by omega
  have bHigh : carry b (L - 2) = 0 := by omega
  have bEmission := next_column_no_overflow b L 2 (by omega)
    ba.2.2.2.1 terminal.zero.2.2
  rw [index, terminal.rows.2.2 2 (by omega)] at bEmission
  have zLow := terminal.current_low 2 (by omega)
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem growing_one_reset_impossible
    (g q a b z : Nat → Nat) (W L : Nat)
    (ga : Admissible W g)
    (terminal : LargeSecondTerminalAt q a b z L)
    (room : 4 ≤ W) (width : W + 1 = L)
    (ending : carry g W = 1)
    (columns : ∀ i, i < L → nextColumns g W i = q i)
    (second : q 1 = 3) (one : q 2 = 1)
    (gNine : g 2 = 9) (gLow : carry g 3 = 1)
    (gBack : carry g (W - 3) = 0) : False := by
  have roomL : 5 ≤ L := by omega
  obtain ⟨_aTwo, _bFour, qBack, aBack, _bBack⟩ :=
    terminal_one_reset q a b z L terminal (by omega) second one
  have qa := terminal.admissible.1
  have aa := terminal.admissible.2.1
  have gIndex : W - 1 - 3 = W - 4 := by omega
  have qIndex : L - 1 - 3 = L - 4 := by omega
  have gCell := folded_carry_transition g W 3 (by omega) ga.2.2.2.1
  have gReflected := gCell.2
  rw [gIndex] at gReflected
  have gSmall : g 3 ≤ 9 := by omega
  have qCell := folded_carry_transition q L 3 (by omega) qa.2.2.2.1
  have qOrdinary := qCell.1
  have qReflected := qCell.2
  rw [qIndex] at qReflected
  have qSmall : q 3 ≤ 9 := by omega
  have growing := RunAncestry.next_overflow_pos g W 3 ga ending
    (by decide) (by omega)
  rw [columns 3 (by omega)] at growing
  simp only [Nat.reduceSub, gNine, gLow, gBack, Nat.add_zero,
    Nat.reduceMod] at growing
  have gThree : g 3 = 9 := by omega
  have qThree : q 3 = 9 := by omega
  have qInner : carry q (L - 4) = 0 := by omega
  have qLowTwo : carry q 2 = 0 := terminal.ordinary.2.1
  have qLowThree : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [one, qLowTwo]
  have qLowFour : carry q 4 = 0 := by omega
  have flat := next_column_no_overflow q L 3 (by omega)
    qa.2.2.2.1 terminal.zero.1
  rw [qIndex, ← terminal.rows.1] at flat
  have aThree : a 3 = 18 := by omega
  have aReflected := (folded_carry_transition a L 3 (by omega)
    aa.2.2.2.1).2
  rw [qIndex] at aReflected
  omega

def IncomingElevenForwardResidualAt
    (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  IncomingElevenResidualAt t L W d e g ∧
      ((columnSum g W 1 = 0 ∨ columnSum g W 1 = 1 ∨
        columnSum g W 1 = 2 ∨ columnSum g W 1 = 9) ∨
       ∃ (h p : Nat → Nat) (U K : Nat),
        LargeSecondHistoryAt t L W e g h U ∧
        LargeSecondTerminalAt (columnSum e L)
          (nextColumns (columnSum e L) L)
          (nextColumns (nextColumns (columnSum e L) L) L)
          (columnSum d L) L ∧
        LargeSecondThirdAt L W U d e g h ∧
        LargeSecondEarlierAt t U h p K ∧
        (columnSum g W 1 = 11 →
          IncomingElevenForwardAt t L W U K d e g h p))

structure IncomingElevenGrowingThirdTwoAt
    (t L W U K : Nat) (d e g h p : Nat → Nat) : Prop where
  forward : IncomingElevenForwardAt t L W U K d e g h p
  growing : carry (columnSum p K) K = 1 →
    (5 ≤ W ∧ 6 ≤ L ∧ columnSum h U 2 = 9 ∧
      columnSum g W 2 = 9 ∧ columnSum e L 2 = 2 ∧
      carry (columnSum g W) (W - 2) = 1 ∧
      carry (columnSum g W) (W - 3) = 1)

/-- The original growing-earlier record supplies all room before the
four-column contradiction. No stronger selector or clock is requested. -/
theorem actual_incoming_eleven_growing_third_two
    (t L W U K : Nat) (d e g h p : Nat → Nat)
    (given : StrongFourFirstHit t L W d e g)
    (history : LargeSecondHistoryAt t L W e g h U)
    (terminal : LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L)
    (forward : IncomingElevenForwardAt t L W U K d e g h p) :
    (StrongFourFirstHit t L W d e g ∧
      LargeSecondHistoryAt t L W e g h U ∧
      LargeSecondTerminalAt (columnSum e L)
        (nextColumns (columnSum e L) L)
        (nextColumns (nextColumns (columnSum e L) L) L)
        (columnSum d L) L ∧
      IncomingElevenForwardAt t L W U K d e g h p) ∧
    IncomingElevenGrowingThirdTwoAt t L W U K d e g h p := by
  let qG := columnSum g W
  let qE := columnSum e L
  let a := nextColumns qE L
  let b := nextColumns a L
  have ga : Admissible W qG :=
    NormalizationBridge.canonical_admissible _ _ _ given.incoming
  refine ⟨⟨given, history, terminal, forward⟩,
    { forward := forward, growing := ?_ }⟩
  intro endOne
  have roomAndNine : 5 ≤ W ∧ 6 ≤ L ∧ columnSum h U 2 = 9 := by
    have roomK := forward.previous.room
    have sameWidth := history.same_width
    have grownWidth := given.incoming_width
    rcases forward.remaining with flat | growing
    · have endZero := flat.2.1
      omega
    · obtain ⟨width, _ending, _head, _zero, _eighteen,
        _low1, _low2, _low3, _high1, _high2, hNine⟩ := growing
      exact ⟨by omega, by omega, hNine⟩
  obtain ⟨roomW, roomL, hNine⟩ := roomAndNine
  obtain ⟨_hLow, _hHigh, gNine, gCorrelated, postEquation⟩ :=
    forward.third.at_nine hNine
  have gBit := carry_bounded qG W ga.2.2.1 (W - 3) (by omega)
  have eThree : qE 1 = 3 := by
    have incoming := forward.third.incoming
    rcases history.correlated with ten | eleven
    · have incompatible := ten.1
      omega
    · exact eleven.2.2
  have gLowTwo : carry qG 2 = 1 := history.incoming_ordinary.2
  have gOrdinary := (folded_carry_transition qG W 2 (by omega)
    ga.2.2.2.1).1
  have gLowThree : carry qG 3 = 1 := by omega
  have postTwo : qE 2 = 2 := by
    by_cases one : qE 2 = 1
    · have gBack : carry qG (W - 3) = 0 := by omega
      exact False.elim (growing_one_reset_impossible
        qG qE a b (columnSum d L) W L ga terminal (by omega)
        given.incoming_width given.incoming_carry
        given.incoming_columns eThree one gNine gLowThree gBack)
    · omega
  exact ⟨roomW, roomL, hNine, gNine, postTwo, by omega, by omega⟩

theorem refine_supplied_kfour_incoming_eleven_growing_third_two
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (W : Nat) (e g : Nat → Nat)
    (hzero : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hcarry : carry (columnSum g W) W = 1)
    (hlater : ∀ u, t - 4 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0)
    (hentry : IncomingEntryProfiledRun t L 4 W d e g) :
    IncomingElevenForwardResidualAt t L W d e g ∧
      ((columnSum g W 1 = 0 ∨ columnSum g W 1 = 1 ∨
        columnSum g W 1 = 2 ∨ columnSum g W 1 = 9) ∨
       ∃ (h p : Nat → Nat) (U K : Nat),
        LargeSecondHistoryAt t L W e g h U ∧
        LargeSecondTerminalAt (columnSum e L)
          (nextColumns (columnSum e L) L)
          (nextColumns (nextColumns (columnSum e L) L) L)
          (columnSum d L) L ∧
        LargeSecondThirdAt L W U d e g h ∧
        LargeSecondEarlierAt t U h p K ∧
        (columnSum g W 1 = 11 →
          IncomingElevenGrowingThirdTwoAt t L W U K d e g h p)) := by
  have whole : IncomingElevenForwardResidualAt t L W d e g :=
    refine_supplied_kfour_incoming_eleven_forward t L d ht hcan hfirst hpal
      W e g hzero hlow hg hcarry hlater hentry
  refine ⟨whole, ?_⟩
  rcases whole.2 with small | large
  · exact Or.inl small
  · obtain ⟨h, p, U, K, history, terminal, third, previous, refined⟩ := large
    refine Or.inr ⟨h, p, U, K, history, terminal, third, previous, ?_⟩
    intro eleven
    exact (actual_incoming_eleven_growing_third_two t L W U K d e g h p
      (hentry.strong.four rfl) history terminal (refined eleven)).2

#print axioms IncomingElevenForwardResidualAt
#print axioms IncomingElevenGrowingThirdTwoAt
#print axioms actual_incoming_eleven_growing_third_two
#print axioms refine_supplied_kfour_incoming_eleven_growing_third_two

end Direct196Nongrowth.KFourIncomingElevenGrowingThirdTwo
