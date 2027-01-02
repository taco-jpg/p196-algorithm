import P196.Direct196Nongrowth.KFourIncomingElevenEarlierThird
import P196.Direct196Overflow.ForwardPrefix

/-!
Exactly three lookups in the unchanged original FwdW3 tree.  The actual
canonical predecessor is the retained row at t-6, with age derived from
110 <= t.  Incoming11's growing14/9/18 and growing14/0/9 modes are removed;
growing14/0/18 and flat2/12 remain.  Incoming10 and small0/1/2/9 are retained.

The three DATA paths use A124W3Tree and A124W3Data001, not Data000.
The third lookup returns some0; this does not establish actual occurrence.
SOURCE_ONLY_UNCOMPILED. No native execution or new admission.
-/
namespace Direct196Nongrowth.KFourIncomingElevenForward

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection SevenColumn.Certificate
open Agent124.CodeCert Agent124.Forward
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenEarlierThird

set_option autoImplicit false
set_option Elab.async false

def IncomingElevenResidualAt
    (t L W : Nat) (d e g : Nat → Nat) : Prop :=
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
          IncomingElevenEarlierThirdAt L W U K d e g h p))

/-- Two absent keys and the one retained key, in the original invariant. -/
theorem incoming_eleven_previous_lookups :
    lookupC Agent124.FwdW3.fset (wordCode [14,9,18]) = none ∧
    lookupC Agent124.FwdW3.fset (wordCode [14,0,9]) = none ∧
    lookupC Agent124.FwdW3.fset (wordCode [14,0,18]) = some 0 := by
  exact ⟨rfl, rfl, rfl⟩

structure IncomingElevenForwardAt
    (t L W U K : Nat) (d e g h p : Nat → Nat) : Prop where
  previous : LargeSecondEarlierAt t U h p K
  third : IncomingElevenEarlierThirdAt L W U K d e g h p
  late_age : 100 ≤ t - 6
  prefix_mem : Mem Agent124.FwdW3.fset (wordPrefix (columnSum p K) 3)
  remaining :
    (U = K ∧ carry (columnSum p K) K = 0 ∧
      columnSum p K 0 = 2 ∧ columnSum p K 1 = 12 ∧
      carry (columnSum p K) 1 = 0 ∧ carry (columnSum p K) 2 = 1 ∧
      carry (columnSum p K) (K - 1) = 1 ∧
      carry (columnSum p K) (K - 2) = 1 ∧
      14 ≤ columnSum p K 2 ∧ columnSum p K 2 ≤ 18 ∧
      carry (columnSum p K) 3 = 1 ∧
      columnSum h U 2 + 19 =
        2 * columnSum p K 2 + carry (columnSum p K) (K - 3)) ∨
    (U = K + 1 ∧ carry (columnSum p K) K = 1 ∧
      columnSum p K 0 = 14 ∧ columnSum p K 1 = 0 ∧
      columnSum p K 2 = 18 ∧
      carry (columnSum p K) 1 = 1 ∧ carry (columnSum p K) 2 = 0 ∧
      carry (columnSum p K) 3 = 1 ∧
      carry (columnSum p K) (K - 1) = 0 ∧
      carry (columnSum p K) (K - 2) = 1 ∧ columnSum h U 2 = 9)

/-- Reuse the actual late-prefix invariant on the SAME canonical t-6 row. -/
theorem actual_incoming_eleven_forward
    (t L W U K : Nat) (d e g h p : Nat → Nat)
    (ht : 110 ≤ t)
    (previous : LargeSecondEarlierAt t U h p K)
    (third : IncomingElevenEarlierThirdAt L W U K d e g h p) :
    IncomingElevenForwardAt t L W U K d e g h p := by
  let qP := columnSum p K
  have late : 100 ≤ t - 6 := by omega
  have member := Direct196Overflow.ForwardPrefix.late_prefix_mem
    (t - 6) K p previous.canonical late
  have noNine : ¬ (qP 0 = 14 ∧ qP 1 = 9 ∧ qP 2 = 18) := by
    rintro ⟨head, second, thirdValue⟩
    have projected : wordPrefix qP 3 = [14,9,18] := by
      change [qP 0, qP 1, qP 2] = [14,9,18]
      rw [head, second, thirdValue]
    have impossible := member.2
    change Mem Agent124.FwdW3.fset (wordPrefix qP 3) at impossible
    unfold Mem at impossible
    rw [projected, incoming_eleven_previous_lookups.1] at impossible
    exact Bool.false_ne_true impossible
  have noZeroNine : ¬ (qP 0 = 14 ∧ qP 1 = 0 ∧ qP 2 = 9) := by
    rintro ⟨head, second, thirdValue⟩
    have projected : wordPrefix qP 3 = [14,0,9] := by
      change [qP 0, qP 1, qP 2] = [14,0,9]
      rw [head, second, thirdValue]
    have impossible := member.2
    change Mem Agent124.FwdW3.fset (wordPrefix qP 3) at impossible
    unfold Mem at impossible
    rw [projected, incoming_eleven_previous_lookups.2.1] at impossible
    exact Bool.false_ne_true impossible
  refine {
    previous := previous
    third := third
    late_age := late
    prefix_mem := member.2
    remaining := ?_
  }
  rcases previous.alternatives with flat | growing
  · obtain ⟨width, ending, head, second, low1, low2, high1, high2⟩ := flat
    obtain ⟨lower, upper, low3, shared⟩ := third.flat ending
    exact Or.inl ⟨width, ending, head, second, low1, low2, high1, high2,
      lower, upper, low3, shared⟩
  · obtain ⟨width, ending, head, low1, choices⟩ := growing
    rcases choices with zero | nine
    · obtain ⟨second, low2, high1⟩ := zero
      rcases third.zero second with first | secondCase | thirdCase
      · exact False.elim (noZeroNine ⟨head, second, first.1⟩)
      · exact False.elim (noZeroNine ⟨head, second, secondCase.1⟩)
      · obtain ⟨thirdValue, low3, high2, hNine⟩ := thirdCase
        exact Or.inr ⟨width, ending, head, second, thirdValue,
          low1, low2, low3, high1, high2, hNine⟩
    · have thirdValue := (third.nine nine.1).1
      exact False.elim (noNine ⟨head, nine.1, thirdValue⟩)

theorem refine_supplied_kfour_incoming_eleven_forward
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
          IncomingElevenForwardAt t L W U K d e g h p)) := by
  have whole : IncomingElevenResidualAt t L W d e g :=
    refine_supplied_kfour_incoming_eleven t L d ht hcan hfirst hpal
      W e g hzero hlow hg hcarry hlater hentry
  refine ⟨whole, ?_⟩
  rcases whole.2 with small | large
  · exact Or.inl small
  · obtain ⟨h, p, U, K, history, terminal, third, previous, refined⟩ := large
    refine Or.inr ⟨h, p, U, K, history, terminal, third, previous, ?_⟩
    intro eleven
    exact actual_incoming_eleven_forward t L W U K d e g h p ht
      previous (refined eleven)

#print axioms IncomingElevenResidualAt
#print axioms incoming_eleven_previous_lookups
#print axioms IncomingElevenForwardAt
#print axioms actual_incoming_eleven_forward
#print axioms refine_supplied_kfour_incoming_eleven_forward

end Direct196Nongrowth.KFourIncomingElevenForward
