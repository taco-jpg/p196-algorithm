import P196.Direct196Nongrowth.KFourIncomingLargeSecondEarlier

/-!
Incoming11 separates from the conditional t-5 third3 ancestry route.
The SAME actual t-6 row has a flat2/12 third at least14, a growing14/0
third9 or18 with its genuine coefficient9 carry aliases, or a
growing14/9 third18. Both growing alternatives force the first of the
three incoming11 terminal second-column families. The flat alternative
and both complete incoming10/11 modes remain open.
SOURCE_ONLY_UNCOMPILED. No native execution or new admission.
-/
namespace Direct196Nongrowth.KFourIncomingElevenEarlierThird

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier

set_option autoImplicit false
set_option Elab.async false

def EarlierResidualAt
    (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  LargeThirdResidualAt t L W d e g ∧
    ((columnSum g W 1 = 0 ∨ columnSum g W 1 = 1 ∨
      columnSum g W 1 = 2 ∨ columnSum g W 1 = 9) ∨
     ∃ (h p : Nat → Nat) (U K : Nat),
      LargeSecondHistoryAt t L W e g h U ∧
      LargeSecondTerminalAt (columnSum e L)
        (nextColumns (columnSum e L) L)
        (nextColumns (nextColumns (columnSum e L) L) L)
        (columnSum d L) L ∧
      LargeSecondThirdAt L W U d e g h ∧
      LargeSecondEarlierAt t U h p K)

structure IncomingElevenEarlierThirdAt
    (L W U K : Nat) (d e g h p : Nat → Nat) : Prop where
  incoming : columnSum g W 1 = 11
  previous_lower : 9 ≤ columnSum h U 2
  previous_not_three : columnSum h U 2 ≠ 3
  predecessor_quotients :
    carry (columnSum p K) 3 =
      (columnSum p K 2 + carry (columnSum p K) 2) / 10 ∧
    carry (columnSum p K) (K - 2) =
      (columnSum p K 2 + carry (columnSum p K) (K - 3)) / 10
  flat : carry (columnSum p K) K = 0 →
    (14 ≤ columnSum p K 2 ∧ columnSum p K 2 ≤ 18 ∧
      carry (columnSum p K) 3 = 1 ∧
      columnSum h U 2 + 19 =
        2 * columnSum p K 2 + carry (columnSum p K) (K - 3))
  zero : columnSum p K 1 = 0 →
    ((columnSum p K 2 = 9 ∧ carry (columnSum p K) 3 = 0 ∧
       carry (columnSum p K) (K - 2) = 0 ∧
       carry (columnSum p K) (K - 3) = 0 ∧ columnSum h U 2 = 9) ∨
     (columnSum p K 2 = 9 ∧ carry (columnSum p K) 3 = 0 ∧
       carry (columnSum p K) (K - 2) = 1 ∧
       carry (columnSum p K) (K - 3) = 1 ∧ columnSum h U 2 = 10) ∨
     (columnSum p K 2 = 18 ∧ carry (columnSum p K) 3 = 1 ∧
       carry (columnSum p K) (K - 2) = 1 ∧ columnSum h U 2 = 9))
  nine : columnSum p K 1 = 9 →
    (columnSum p K 2 = 18 ∧ carry (columnSum p K) 3 = 1 ∧
      carry (columnSum p K) (K - 2) = 1 ∧ columnSum h U 2 = 9)
  at_nine : columnSum h U 2 = 9 →
    (carry (columnSum h U) 3 = 0 ∧
      carry (columnSum h U) (U - 3) = 1 ∧
      columnSum g W 2 = 9 ∧
      carry (columnSum g W) (W - 2) = carry (columnSum g W) (W - 3) ∧
      columnSum e L 2 = 1 + carry (columnSum g W) (W - 3))
  at_ten : columnSum h U 2 = 10 →
    (carry (columnSum h U) 3 = 1 ∧
      columnSum g W 2 = carry (columnSum h U) (U - 3) ∧
      carry (columnSum g W) (W - 2) = 0 ∧
      columnSum e L 2 = 2 + carry (columnSum h U) (U - 3))
  growing_terminal : carry (columnSum p K) K = 1 →
    (1 ≤ columnSum e L 2 ∧ columnSum e L 2 ≤ 3 ∧
      nextColumns (columnSum e L) L 1 = 6 ∧
      nextColumns (nextColumns (columnSum e L) L) L 1 = 12 ∧
      carry (nextColumns (nextColumns (columnSum e L) L) L) 2 = 1 ∧
      columnSum d L 1 =
        4 + carry (nextColumns (nextColumns (columnSum e L) L) L) (L - 2))

private theorem small_third_first_terminal
    (q a b z : Nat → Nat) (L : Nat)
    (terminal : LargeSecondTerminalAt q a b z L)
    (room : 3 ≤ L) (second : q 1 = 3) (small : q 2 ≤ 3) :
    a 1 = 6 ∧ b 1 = 12 ∧ carry b 2 = 1 ∧
      z 1 = 4 + carry b (L - 2) := by
  have qa := terminal.admissible.1
  have aa := terminal.admissible.2.1
  have qBit := carry_bounded q L qa.2.2.1 (L - 3) (by omega)
  have aBit := carry_bounded a L aa.2.2.1 (L - 3) (by omega)
  have low2 : carry q 2 = 0 := terminal.ordinary.2.1
  have index : L - 1 - 2 = L - 3 := by omega
  have qTransition := folded_carry_transition q L 2 (by omega) qa.2.2.2.1
  have qOrdinary : carry q 3 = q 2 / 10 := by
    simpa only [Nat.reduceAdd, low2, Nat.add_zero] using qTransition.1
  have qReflected : carry q (L - 2) = (q 2 + carry q (L - 3)) / 10 := by
    simpa only [index] using qTransition.2
  have qLow : carry q 3 = 0 := by omega
  have qHigh : carry q (L - 2) = 0 := by omega
  have qEmission := next_column_no_overflow q L 2 (by omega)
    qa.2.2.2.1 terminal.zero.1
  rw [index, ← terminal.rows.1] at qEmission
  have aSmall : a 2 ≤ 7 := by omega
  have aReflected := (folded_carry_transition a L 2 (by omega) aa.2.2.2.1).2
  rw [index] at aReflected
  have aHigh : carry a (L - 2) = 0 := by omega
  have firstEquation := terminal.equations.1
  have secondEquation := terminal.equations.2.1
  have aSix : a 1 = 6 := by omega
  have bTwelve : b 1 = 12 := by omega
  have bLowOne : carry b 1 = 0 := terminal.ordinary.2.2.2.2
  have bLowTwo : carry b 2 = 1 := by
    change (b 1 + carry b 1) / 10 = 1
    rw [bTwelve, bLowOne]
  have finalEquation := terminal.equations.2.2
  exact ⟨aSix, bTwelve, bLowTwo, by omega⟩

theorem actual_incoming_eleven_earlier_third
    (t L W U K : Nat) (d e g h p : Nat → Nat)
    (_ht : 110 ≤ t) (given : StrongFourFirstHit t L W d e g)
    (history : LargeSecondHistoryAt t L W e g h U)
    (terminal : LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L)
    (third : LargeSecondThirdAt L W U d e g h)
    (previous : LargeSecondEarlierAt t U h p K)
    (eleven : columnSum g W 1 = 11) :
    (StrongFourFirstHit t L W d e g ∧
      LargeSecondHistoryAt t L W e g h U ∧
      LargeSecondTerminalAt (columnSum e L)
        (nextColumns (columnSum e L) L)
        (nextColumns (nextColumns (columnSum e L) L) L)
        (columnSum d L) L ∧
      LargeSecondThirdAt L W U d e g h ∧
      LargeSecondEarlierAt t U h p K) ∧
    IncomingElevenEarlierThirdAt L W U K d e g h p := by
  let qP := columnSum p K
  let qH := columnSum h U
  let qG := columnSum g W
  let qE := columnSum e L
  let a := nextColumns qE L
  let b := nextColumns a L
  have pa : Admissible K qP :=
    NormalizationBridge.canonical_admissible _ _ _ previous.canonical
  have ha : Admissible U qH :=
    NormalizationBridge.canonical_admissible _ _ _ history.original.1
  have ga : Admissible W qG :=
    NormalizationBridge.canonical_admissible _ _ _ given.incoming
  have roomK : 3 ≤ K := by have := previous.room; omega
  have roomU : 3 ≤ U := third.room.1
  have roomW : 3 ≤ W := third.room.2.1
  have roomL : 3 ≤ L := third.room.2.2
  have pBound := pa.2.2.1 2 (by omega)
  have pBit := carry_bounded qP K pa.2.2.1 (K - 3) (by omega)
  have pCurrent := carry_bounded qP K pa.2.2.1 (K - 2) (by omega)
  have hBit := carry_bounded qH U ha.2.2.1 (U - 3) (by omega)
  have gBit := carry_bounded qG W ga.2.2.1 (W - 3) (by omega)
  have pIndex : K - 1 - 2 = K - 3 := by omega
  have pCell := folded_carry_transition qP K 2 (by omega) pa.2.2.2.1
  have pOrdinary : carry qP 3 = (qP 2 + carry qP 2) / 10 := by
    simpa only [Nat.reduceAdd] using pCell.1
  have pReflected : carry qP (K - 2) =
      (qP 2 + carry qP (K - 3)) / 10 := by
    simpa only [pIndex] using pCell.2
  have hCurrent : carry qH (U - 2) = 1 := by
    rcases history.correlated with ten | chosen <;> omega
  have eThree : qE 1 = 3 := by
    rcases history.correlated with ten | chosen <;> omega
  have hOrdinary : carry qH 3 = qH 2 / 10 := third.previous_quotients.1
  have hReflected : carry qH (U - 2) =
      (qH 2 + carry qH (U - 3)) / 10 := third.previous_quotients.2
  have hEmission : qG 2 +
      10 * (carry qH 3 + carry qH (U - 2)) =
      2 * qH 2 + carry qH (U - 3) := third.previous_emission
  have gReflected : carry qG (W - 2) =
      (qG 2 + carry qG (W - 3)) / 10 := third.incoming_reflected
  have post : qE 2 =
      (qG 2 + 1) % 10 + (qG 1 + carry qG (W - 2)) % 10 :=
    third.post_emission
  have hLower : 9 ≤ qH 2 := by omega
  have flatFacts : carry qP K = 0 →
      (14 ≤ qP 2 ∧ qP 2 ≤ 18 ∧ carry qP 3 = 1 ∧
        qH 2 + 19 = 2 * qP 2 + carry qP (K - 3)) := by
    intro endZero
    rcases previous.alternatives with flat | grow
    · rcases flat with ⟨_width, ending, _head, _second,
        _low1, low2, _back1, back2⟩
      have emitting := next_column_no_overflow qP K 2 (by omega)
        pa.2.2.2.1 ending
      rw [pIndex, previous.same_digits.columns 2 (by omega)] at emitting
      have lowThree : carry qP 3 = 1 := by omega
      exact ⟨by omega, pBound, lowThree, by omega⟩
    · have endOne : carry qP K = 1 := grow.2.1
      omega
  have zeroFacts : qP 1 = 0 →
      ((qP 2 = 9 ∧ carry qP 3 = 0 ∧ carry qP (K - 2) = 0 ∧
          carry qP (K - 3) = 0 ∧ qH 2 = 9) ∨
       (qP 2 = 9 ∧ carry qP 3 = 0 ∧ carry qP (K - 2) = 1 ∧
          carry qP (K - 3) = 1 ∧ qH 2 = 10) ∨
       (qP 2 = 18 ∧ carry qP 3 = 1 ∧ carry qP (K - 2) = 1 ∧ qH 2 = 9)) := by
    intro secondZero
    rcases previous.alternatives with flat | grow
    · have twelve : qP 1 = 12 := flat.2.2.2.1
      omega
    · rcases grow with ⟨_width, ending, _head, _low1, choices⟩
      rcases choices with zero | nine
      · rcases zero with ⟨_second, low2, _back1⟩
        have emitting := RunAncestry.next_overflow_pos qP K 2 pa ending
          (by decide) (by omega)
        simp only [Nat.reduceSub, low2, secondZero, Nat.add_zero,
          Nat.zero_add] at emitting
        rw [previous.same_digits.columns 2 (by omega)] at emitting
        by_cases pNine : qP 2 = 9
        · by_cases backZero : carry qP (K - 2) = 0
          · exact Or.inl ⟨pNine, by omega, backZero, by omega, by omega⟩
          · exact Or.inr (Or.inl
              ⟨pNine, by omega, by omega, by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)
      · have secondNine : qP 1 = 9 := nine.1
        omega
  have nineFacts : qP 1 = 9 →
      (qP 2 = 18 ∧ carry qP 3 = 1 ∧
        carry qP (K - 2) = 1 ∧ qH 2 = 9) := by
    intro secondNine
    rcases previous.alternatives with flat | grow
    · have twelve : qP 1 = 12 := flat.2.2.2.1
      omega
    · rcases grow with ⟨_width, ending, _head, _low1, choices⟩
      rcases choices with zero | nine
      · have secondZero : qP 1 = 0 := zero.1
        omega
      · rcases nine with ⟨_second, low2, _back1, back2⟩
        have emitting := RunAncestry.next_overflow_pos qP K 2 pa ending
          (by decide) (by omega)
        simp only [Nat.reduceSub, low2, secondNine, back2, Nat.reduceAdd] at emitting
        rw [previous.same_digits.columns 2 (by omega)] at emitting
        exact ⟨by omega, by omega, back2, by omega⟩
  have atNine : qH 2 = 9 →
      (carry qH 3 = 0 ∧ carry qH (U - 3) = 1 ∧ qG 2 = 9 ∧
        carry qG (W - 2) = carry qG (W - 3) ∧
        qE 2 = 1 + carry qG (W - 3)) := by
    intro value
    have ordinary : carry qH 3 = 0 := by omega
    have reflected : carry qH (U - 3) = 1 := by omega
    have image : qG 2 = 9 := by omega
    exact ⟨ordinary, reflected, image, by omega, by omega⟩
  have atTen : qH 2 = 10 →
      (carry qH 3 = 1 ∧ qG 2 = carry qH (U - 3) ∧
        carry qG (W - 2) = 0 ∧ qE 2 = 2 + carry qH (U - 3)) := by
    intro value
    have ordinary : carry qH 3 = 1 := by omega
    have image : qG 2 = carry qH (U - 3) := by omega
    exact ⟨ordinary, image, by omega, by omega⟩
  have growingTerminal : carry qP K = 1 →
      (1 ≤ qE 2 ∧ qE 2 ≤ 3 ∧ a 1 = 6 ∧ b 1 = 12 ∧
        carry b 2 = 1 ∧ columnSum d L 1 = 4 + carry b (L - 2)) := by
    intro endOne
    have hCases : qH 2 = 9 ∨ qH 2 = 10 := by
      rcases previous.alternatives with flat | grow
      · have endZero : carry qP K = 0 := flat.2.1
        omega
      · rcases grow.2.2.2.2 with zero | nine
        · rcases zeroFacts zero.1 with first | second | thirdCase
          · exact Or.inl first.2.2.2.2
          · exact Or.inr second.2.2.2.2
          · exact Or.inl thirdCase.2.2.2
        · exact Or.inl (nineFacts nine.1).2.2.2
    have postRange : 1 ≤ qE 2 ∧ qE 2 ≤ 3 := by
      rcases hCases with nine | ten
      · obtain ⟨_low, _reflected, _image, _next, postEq⟩ := atNine nine
        omega
      · obtain ⟨_low, _image, _next, postEq⟩ := atTen ten
        omega
    have joined := small_third_first_terminal qE a b (columnSum d L) L
      terminal roomL eThree postRange.2
    exact ⟨postRange.1, postRange.2, joined⟩
  refine ⟨⟨given, history, terminal, third, previous⟩, ?_⟩
  exact {
    incoming := eleven
    previous_lower := hLower
    previous_not_three := by omega
    predecessor_quotients := ⟨pOrdinary, pReflected⟩
    flat := flatFacts
    zero := zeroFacts
    nine := nineFacts
    at_nine := atNine
    at_ten := atTen
    growing_terminal := growingTerminal
  }

theorem refine_supplied_kfour_incoming_eleven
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
    EarlierResidualAt t L W d e g ∧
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
          IncomingElevenEarlierThirdAt L W U K d e g h p)) := by
  have whole : EarlierResidualAt t L W d e g :=
    refine_supplied_kfour_large_earlier t L d ht hcan hfirst hpal
      W e g hzero hlow hg hcarry hlater hentry
  refine ⟨whole, ?_⟩
  rcases whole.2 with small | large
  · exact Or.inl small
  · obtain ⟨h, p, U, K, history, terminal, third, previous⟩ := large
    refine Or.inr ⟨h, p, U, K, history, terminal, third, previous, ?_⟩
    intro eleven
    exact (actual_incoming_eleven_earlier_third t L W U K d e g h p ht
      (hentry.strong.four rfl) history terminal third previous eleven).2

#print axioms EarlierResidualAt
#print axioms IncomingElevenEarlierThirdAt
#print axioms actual_incoming_eleven_earlier_third
#print axioms refine_supplied_kfour_incoming_eleven

end Direct196Nongrowth.KFourIncomingElevenEarlierThird
