import P196.Direct196Nongrowth.KFourCompletedWJointResidues
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
A physical suffix occurrence on the SAME original K4 row W at clock t-9.
Head12 forces its actual t-10 predecessor to have the same width and flat
output. On such a genuine image, an even paired coefficient forces equal
mirrored digits. The original first-hit hypothesis therefore supplies an
odd coefficient strictly before the center, in either width parity.

Only in the retained sigma1/tau0/xi1 mode is the first five-column word
entirely even; there the SAME odd occurrence lies at an index at least5.
This is a necessary actual-history restriction, not an alias exclusion.
SOURCE_ONLY_UNCOMPILED. No search, enumeration, or native execution.
-/
namespace Direct196Nongrowth.KFourCompletedWOddSuffix

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourFourteenAliasNineTransfer
open Direct196Nongrowth.KFourJointPhaseElevenTransport
open Direct196Nongrowth.KFourCompletedWJointResidues
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenSevenImage
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory

set_option autoImplicit false
set_option Elab.async false

/-- The actual predecessor, with its complete original digit/column map.
The width equality and flat mode are conclusions of the supplier. -/
structure ActualWFlatIncomingAt
    (t J : Nat) (z w : Nat → Nat) : Prop where
  canonical : Canonical (orbit 196 (t - 10)) z J
  numeric_edge : step (orbit 196 (t - 10)) = orbit 196 (t - 9)
  same_digits : SameIncomingDigits z w J J
  ending : carry (columnSum z J) J = 0
  digits : ∀ i, i < J → output (columnSum z J) i = w i

/-- Both incoming ports belong to the SAME source row. In particular the
reflected incoming port is J-1-i, not the outgoing port J-i. -/
private theorem flat_even_pair_equal
    (J i : Nat) (z w : Nat → Nat)
    (bounded : ∀ a, a < J → z a ≤ 9)
    (digits : ∀ a, a < J → output (columnSum z J) a = w a)
    (inside : i < J)
    (evenPair : columnSum w J i % 2 = 0) :
    carry (columnSum z J) i =
      carry (columnSum z J) (J - 1 - i) ∧
    w i = w (J - 1 - i) := by
  have mirroredInside : J - 1 - i < J := by omega
  have cb := carry_bounded (columnSum z J) J
    (columnSum_bounded z J bounded)
  have lowBit := cb i (by omega)
  have reflectedBit := cb (J - 1 - i) (by omega)
  have lowEquation := column_equation (columnSum z J) i
  have reflectedEquation :=
    column_equation (columnSum z J) (J - 1 - i)
  rw [digits i inside] at lowEquation
  rw [digits (J - 1 - i) mirroredInside,
    ← columnSum_symmetric z J i inside] at reflectedEquation
  have lowDigit : w i ≤ 9 := by
    rw [← digits i inside]
    exact output_bounded (columnSum z J) i
  have reflectedDigit : w (J - 1 - i) ≤ 9 := by
    rw [← digits (J - 1 - i) mirroredInside]
    exact output_bounded (columnSum z J) (J - 1 - i)
  have pairEven : (w i + w (J - 1 - i)) % 2 = 0 := by
    simpa only [columnSum, reflected] using evenPair
  have portsEqual : carry (columnSum z J) i =
      carry (columnSum z J) (J - 1 - i) := by
    omega
  exact ⟨portsEqual, by omega⟩

/-- No predecessor, width, or flat-mode premise is added to the actual
caller. A growing image would have outer paired coefficient at most10. -/
theorem actual_head_twelve_flat_incoming
    (t J : Nat) (w : Nat → Nat)
    (ht : 110 ≤ t)
    (canonical : Canonical (orbit 196 (t - 9)) w J)
    (head : columnSum w J 0 = 12) :
    ∃ z : Nat → Nat, ActualWFlatIncomingAt t J z w := by
  obtain ⟨z, R, before⟩ :=
    canonical_exists (orbit 196 (t - 10))
      (orbit_positive 196 (by decide) (t - 10))
  have time : t - 10 + 1 = t - 9 := by omega
  have edge : step (orbit 196 (t - 10)) = orbit 196 (t - 9) := by
    calc
      step (orbit 196 (t - 10)) = orbit 196 (t - 10 + 1) := rfl
      _ = orbit 196 (t - 9) := congrArg (orbit 196) time
  have incoming := canonical_step_digits
    (orbit 196 (t - 10)) (orbit 196 (t - 9)) R J z w
    before canonical edge
  rcases incoming.digits with flat | growing
  · obtain ⟨ending, width, digits⟩ := flat
    subst R
    exact ⟨z, before, edge, incoming, ending, digits⟩
  · obtain ⟨ending, width, digits⟩ := growing
    have top : w R = 1 := by
      have actualTop := digits R (by omega)
      simpa only [extended, Nat.lt_irrefl, if_false, ending] using
        actualTop.symm
    have outer : w 0 + w R = 12 := by
      simpa only [columnSum, reflected, width,
        Nat.add_sub_cancel, Nat.sub_zero] using head
    have lowDigit := canonical.2.1 0 (by omega)
    omega

/-- The odd occurrence is reflected into the strict left half. A genuine
odd-width center has coefficient twice its digit and cannot supply it. -/
theorem actual_flat_w_odd_pair
    (t J : Nat) (z w : Nat → Nat)
    (canonical : Canonical (orbit 196 (t - 9)) w J)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (incoming : ActualWFlatIncomingAt t J z w) :
    ∃ i : Nat, i < J / 2 ∧ columnSum w J i % 2 = 1 ∧
      carry (columnSum z J) i ≠
        carry (columnSum z J) (J - 1 - i) := by
  have somewhere : ∃ a : Nat, a < J ∧ columnSum w J a % 2 = 1 := by
    apply Classical.byContradiction
    intro absent
    have mirrors : ∀ a, a < J → w a = w (J - 1 - a) := by
      intro a ha
      have evenPair : columnSum w J a % 2 = 0 := by
        have modBound := Nat.mod_lt (columnSum w J a) (by decide : 0 < 2)
        have noOdd : columnSum w J a % 2 ≠ 1 := by
          intro odd
          exact absent ⟨a, ha, odd⟩
        omega
      exact (flat_even_pair_equal J a z w incoming.canonical.2.1
        incoming.digits ha evenPair).2
    have palindrome : Palindrome (value w J) :=
      (palindrome_value_iff w J canonical.2.1
        (Or.inr canonical.2.2.1)).2 mirrors
    rw [canonical.2.2.2] at palindrome
    exact hfirst (t - 9) (by omega) palindrome
  obtain ⟨a, ha, odd⟩ := somewhere
  have notCenter : a ≠ J - 1 - a := by
    intro center
    have evenAtCenter : columnSum w J a % 2 = 0 := by
      change (w a + w (J - 1 - a)) % 2 = 0
      rw [← center]
      omega
    omega
  have leftOdd : ∃ i : Nat, i < J / 2 ∧ columnSum w J i % 2 = 1 := by
    by_cases alreadyLeft : a < J / 2
    · exact ⟨a, alreadyLeft, odd⟩
    · have strictMirror : J - 1 - a < J / 2 := by
        have division := Nat.mod_add_div J 2
        have remainder := Nat.mod_lt J (by decide : 0 < 2)
        omega
      refine ⟨J - 1 - a, strictMirror, ?_⟩
      rw [← columnSum_symmetric w J a ha]
      exact odd
  obtain ⟨i, left, oddAt⟩ := leftOdd
  have inside : i < J := by omega
  have mirroredInside : J - 1 - i < J := by omega
  refine ⟨i, left, oddAt, ?_⟩
  intro portsEqual
  have digitsEqual : w i = w (J - 1 - i) := by
    rw [← incoming.digits i inside,
      ← incoming.digits (J - 1 - i) mirroredInside]
    simp only [output, ← columnSum_symmetric z J i inside, portsEqual]
  have pairEven : columnSum w J i % 2 = 0 := by
    change (w i + w (J - 1 - i)) % 2 = 0
    rw [← digitsEqual]
    omega
  omega

/-- The whole actual prefix and both genuine terminal parities remain.
The same selected odd index is in the suffix in the all-even prefix mode. -/
theorem actual_completed_w_odd_suffix
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (ht : 110 ≤ t)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (parity : CenterParity) (bits : CutInputs)
    (given : ActualWPrefixAt t L W U K J d e g h p u v w parity bits) :
    ActualWPrefixAt t L W U K J d e g h p u v w parity bits ∧
      ∃ (z : Nat → Nat) (i : Nat),
        ActualWFlatIncomingAt t J z w ∧
        i < J / 2 ∧ columnSum w J i % 2 = 1 ∧
        carry (columnSum z J) i ≠
          carry (columnSum z J) (J - 1 - i) ∧
        ((bits.sigma.val = 1 ∧ bits.tau.val = 0 ∧ bits.xi.val = 1) →
          5 ≤ i) := by
  obtain ⟨z, incoming⟩ := actual_head_twelve_flat_incoming t J w ht
    given.original.earlier.canonical given.head
  obtain ⟨i, left, odd, portsDiffer⟩ := actual_flat_w_odd_pair t J z w
    given.original.earlier.canonical hfirst incoming
  refine ⟨given, z, i, incoming, left, odd, portsDiffer, ?_⟩
  rintro ⟨sigma, tau, xi⟩
  have headEven : columnSum w J 0 = 12 := given.head
  have secondEven : columnSum w J 1 = 16 := by
    have eqn := given.second
    rw [sigma] at eqn
    omega
  have thirdEven : columnSum w J 2 = 2 := by
    have eqn := given.third
    rw [tau] at eqn
    omega
  have fourthEven : columnSum w J 3 = 10 := by
    have eqn := given.fourth
    rw [xi] at eqn
    omega
  have fifthEven : columnSum w J 4 = 8 := given.fifth
  by_cases inSuffix : 5 ≤ i
  · exact inSuffix
  have initialIndex : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases initialIndex with rfl | rfl | rfl | rfl | rfl <;> omega

/-- The unchanged original27 inputs supply the SAME u/v/w/J, whole315
history and modular conditions before the new physical occurrence.
No flat, predecessor, nonpalindrome, or center premise is added. -/
theorem actual_original16_w_odd_suffix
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
    (hentry : IncomingEntryProfiledRun t L 4 W d e g)
    (h p : Nat → Nat) (U K : Nat)
    (history : LargeSecondHistoryAt t L W e g h U)
    (terminal : LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L)
    (third : LargeSecondThirdAt L W U d e g h)
    (previous : LargeSecondEarlierAt t U h p K)
    (eleven : columnSum g W 1 = 11)
    (held : IncomingElevenTwelveHistoryAt t L W U K d e g h p)
    (endOne : carry (columnSum p K) K = 1) :
    IncomingElevenTwelveHistoryAt t L W U K d e g h p ∧
      ∃ (u v w : Nat → Nat) (J : Nat),
        SevenZeroNinePreviousAt t K p u ∧
        ThreeTenPreviousAt t K u v ∧
        columnSum v K 2 = 9 ∧ carry (columnSum v K) 3 = 1 ∧
        Agent124.Forward.Mem Agent124.FwdW3.fset
          (SevenColumnProjection.wordPrefix (columnSum u K) 3) ∧
        Agent124.Forward.Mem Agent124.FwdW3.fset
          (SevenColumnProjection.wordPrefix (columnSum v K) 3) ∧
        TwelveSevenSixteenPreviousAt t K v w J ∧
        JointActualAt t L W U K J d e g h p u v w ∧
        (∀ (parity : CenterParity),
          CompletedAliasNineAt (J / 2) parity
            (controlAt J (witnessWords L W U K J d e g h p u v w))
            (labelsAt (witnessWords L W U K J d e g h p u v w))
            (flagsAt (witnessWords L W U K J d e g h p u v w)) →
          ∃ bits : CutInputs,
            ActualWPrefixAt t L W U K J d e g h p u v w parity bits ∧
            FirstWJointConditions t J w bits ∧
            ∃ (z : Nat → Nat) (i : Nat),
              ActualWFlatIncomingAt t J z w ∧
              i < J / 2 ∧ columnSum w J i % 2 = 1 ∧
              carry (columnSum z J) i ≠
                carry (columnSum z J) (J - 1 - i) ∧
              ((bits.sigma.val = 1 ∧ bits.tau.val = 0 ∧
                bits.xi.val = 1) → 5 ≤ i)) := by
  obtain ⟨same, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, joint, branches⟩ :=
      actual_original16_first_w_conditions t L d ht hcan hfirst hpal W e g
        hzero hlow hg hcarry hlater hentry h p U K history terminal third
        previous eleven held endOne
  refine ⟨same, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint, ?_⟩
  intro parity alias
  obtain ⟨bits, suppliedPrefix, conditions⟩ := branches parity alias
  have physical := actual_completed_w_odd_suffix t L W U K J
    d e g h p u v w ht hfirst parity bits suppliedPrefix
  exact ⟨bits, physical.1, conditions, physical.2⟩

end Direct196Nongrowth.KFourCompletedWOddSuffix
