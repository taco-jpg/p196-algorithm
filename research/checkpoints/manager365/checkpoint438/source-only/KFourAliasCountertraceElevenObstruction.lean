import P196.Direct196Nongrowth.KFourAliasCountertraceActualConditions
import P196.Foundations.LychrelDigitSums

/-!
The fixed countertrace has a genuine late-history obstruction beyond width.
Its W pairs have alternating sum-10; its true center coefficient2 represents
one actual center digit1. Thus value W is2mod11. The existing original
eventual-divisibility theorem forces0mod11 at the SAME t-9 actual clock.
This excludes only the selected complete W pattern, not every finite trace.
No actual digits, alternative trace, search, or orbit witness are constructed.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourAliasCountertraceElevenObstruction

open DecimalDigits FoldedDecimal Lychrel196
open Direct196Nongrowth.KFourAliasNineResidueCountertrace
open Direct196Nongrowth.KFourAliasCountertraceActualConditions
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory

set_option autoImplicit false
set_option Elab.async false

/-- The twelve genuine W pairs of the selected fixed path.
The true center is supplied separately, as a column coefficient. -/
def counterWPair (i : Nat) : Nat :=
  if i = 0 then 12 else if i = 1 then 7 else if i = 2 then 2
  else (counterLabels i).w

def counterWColumns (i : Nat) : Nat :=
  if i < 12 then counterWPair i
  else if i = 12 then 2
  else if i < 25 then counterWPair (25 - 1 - i) else 0

/-- Pair residue1 is signed sum-10; the full column residue4 includes
the center coefficient2 exactly once. -/
theorem counter_w_fixed_residues :
    value counterWPair 12 % 11 = 1 ∧
      value counterWColumns 25 % 11 = 4 := by
  decide

/-- Full paired-column matching is independent of any choice of the digit
splits within those pairs. The true center digit is forced to1. -/
theorem counter_w_value_residue (w : Nat → Nat)
    (paired : ∀ i, i < 12 → columnSum w 25 i = counterWPair i)
    (center : columnSum w 25 12 = 2) :
    w 12 = 1 ∧ value w 25 % 11 = 2 := by
  have centerDigit : w 12 = 1 := by
    change w 12 + w 12 = 2 at center
    omega
  have columns : ∀ i, i < 25 → columnSum w 25 i = counterWColumns i := by
    intro i hi
    by_cases left : i < 12
    · simpa [counterWColumns, left] using paired i left
    by_cases atCenter : i = 12
    · subst i
      simpa [counterWColumns] using center
    · have mirrorLeft : 25 - 1 - i < 12 := by omega
      rw [columnSum_symmetric w 25 i hi, paired (25 - 1 - i) mirrorLeft]
      simp [counterWColumns, left, atCenter, hi]
  have fullValue := value_congr (columnSum w 25) counterWColumns 25 columns
  have columnsMod : value (columnSum w 25) 25 % 11 = 4 := by
    rw [fullValue]
    exact counter_w_fixed_residues.2
  have reflectedMod : value (reflected w 25) 25 % 11 = value w 25 % 11 := by
    have raw := congrArg (fun x : Nat => x % 11)
      (AstraModular.reflected_mod99 w 25)
    simpa [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] using raw
  have sum : value (columnSum w 25) 25 =
      value w 25 + value (reflected w 25) 25 :=
    value_add w (reflected w 25) 25
  rw [sum, Nat.add_mod, reflectedMod] at columnsMod
  refine ⟨centerDigit, ?_⟩
  have range := Nat.mod_lt (value w 25) (by decide : 0 < 11)
  omega

structure CounterWPatternAt (J : Nat) (w : Nat → Nat) : Prop where
  width : J = 25
  paired : ∀ i, i < 12 → columnSum w J i = counterWPair i
  center : columnSum w J 12 = 2

/-- The exact existing actual-orbit theorem, not a new residue assumption,
excludes this full fixed pattern from any clock at least6. -/
theorem canonical_counter_w_impossible
    (clock J : Nat) (w : Nat → Nat)
    (canonical : Canonical (orbit 196 clock) w J)
    (late : 6 ≤ clock) (matching : CounterWPatternAt J w) : False := by
  have width := matching.width
  have paired := matching.paired
  have center := matching.center
  rw [width] at canonical paired center
  have residue := (counter_w_value_residue w paired center).2
  rw [canonical.2.2.2] at residue
  have actual := AstraModular.orbit_mod11_eq_zero_of_six_le
    196 clock (by decide) late
  omega

/-- Same predecessor, every original map/cut field retained; clock room
comes from the original110 bound, not an additional caller hypothesis. -/
theorem actual_previous_counter_w_excluded
    (t K J : Nat) (v w : Nat → Nat) (time : 110 ≤ t)
    (previous : TwelveSevenSixteenPreviousAt t K v w J) :
    TwelveSevenSixteenPreviousAt t K v w J ∧ ¬ CounterWPatternAt J w := by
  refine ⟨previous, ?_⟩
  intro matching
  exact canonical_counter_w_impossible (t - 9) J w previous.canonical
    (by omega) matching

/-- Literal original16 plus its supplied branch remains first. The new
callback concerns only the SAME already supplied actual predecessor. -/
theorem actual_original16_counter_w_restriction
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
      (∀ (v w : Nat → Nat) (J : Nat),
        TwelveSevenSixteenPreviousAt t K v w J →
          TwelveSevenSixteenPreviousAt t K v w J ∧ ¬ CounterWPatternAt J w) := by
  refine ⟨held, ?_⟩
  intro v w J previousW
  exact actual_previous_counter_w_excluded t K J v w ht previousW

end Direct196Nongrowth.KFourAliasCountertraceElevenObstruction
