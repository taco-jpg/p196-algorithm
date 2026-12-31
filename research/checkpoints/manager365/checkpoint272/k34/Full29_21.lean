import P196.Direct196Nongrowth.KFourUnitFourK34Physical
import P196.Direct196Nongrowth.KFourUnitFourK34RawFrame
import P196.Direct196Nongrowth.KFourUnitFourK34ActualScope

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourK34Physical
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourEarlierImageCore
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourEarlierHighActual
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveQuartetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore
open Direct196Nongrowth.KFourUnitFourK34RawFrame

set_option autoImplicit false
set_option Elab.async false

example : Direct196Nongrowth.KFourUnitFourK34Physical.wordNumber = (fun t =>
  match t with
  | 0 => 3529520302582430000352952030258243
  | 1 => 6958040605174960000695804060517496
  | 2 => 13905191209260920001390519120926092
  | 3 => 42968093400770230004296809340077023
  | 4 => 75045097791639470007504509779163947
  | 5 => 149981295582180040014998129558218004
  | 6 => 550794151504079450055079415150407945
  | 7 => 1100498203019050000110049820301905000
  | 8 => 1105589233308450110110558923330845011
  | 9 => 2211069566607000220221106956660700022
  | 10 => 4411140233203011440441114023320301144
  | 11 => 8822170466407122880882217046640712288
  | _ => 0) := by
  rfl

example : Direct196Nongrowth.KFourUnitFourK34Physical.wordWidth = (fun t =>
  match t with
  | 0 => 34
  | 1 => 34
  | 2 => 35
  | 3 => 35
  | 4 => 35
  | 5 => 36
  | 6 => 36
  | 7 => 37
  | 8 => 37
  | 9 => 37
  | 10 => 37
  | 11 => 37
  | _ => 0) := by
  rfl

example (t i : Nat) : Direct196Nongrowth.KFourUnitFourK34Physical.wordDigits t i =
  match t with
  | 0 => ([3, 4, 2, 8, 5, 2, 0, 3, 0, 2, 5, 9, 2, 5, 3, 0, 0, 0, 0, 3, 4, 2, 8, 5, 2, 0, 3, 0, 2, 5, 9, 2, 5, 3] : List Nat).getD i 0
  | 1 => ([6, 9, 4, 7, 1, 5, 0, 6, 0, 4, 0, 8, 5, 9, 6, 0, 0, 0, 0, 6, 9, 4, 7, 1, 5, 0, 6, 0, 4, 0, 8, 5, 9, 6] : List Nat).getD i 0
  | 2 => ([2, 9, 0, 6, 2, 9, 0, 2, 1, 9, 1, 5, 0, 9, 3, 1, 0, 0, 0, 2, 9, 0, 6, 2, 9, 0, 2, 1, 9, 1, 5, 0, 9, 3, 1] : List Nat).getD i 0
  | 3 => ([3, 2, 0, 7, 7, 0, 0, 4, 3, 9, 0, 8, 6, 9, 2, 4, 0, 0, 0, 3, 2, 0, 7, 7, 0, 0, 4, 3, 9, 0, 8, 6, 9, 2, 4] : List Nat).getD i 0
  | 4 => ([7, 4, 9, 3, 6, 1, 9, 7, 7, 9, 0, 5, 4, 0, 5, 7, 0, 0, 0, 7, 4, 9, 3, 6, 1, 9, 7, 7, 9, 0, 5, 4, 0, 5, 7] : List Nat).getD i 0
  | 5 => ([4, 0, 0, 8, 1, 2, 8, 5, 5, 9, 2, 1, 8, 9, 9, 4, 1, 0, 0, 4, 0, 0, 8, 1, 2, 8, 5, 5, 9, 2, 1, 8, 9, 9, 4, 1] : List Nat).getD i 0
  | 6 => ([5, 4, 9, 7, 0, 4, 0, 5, 1, 5, 1, 4, 9, 7, 0, 5, 5, 0, 0, 5, 4, 9, 7, 0, 4, 0, 5, 1, 5, 1, 4, 9, 7, 0, 5, 5] : List Nat).getD i 0
  | 7 => ([0, 0, 0, 5, 0, 9, 1, 0, 3, 0, 2, 8, 9, 4, 0, 0, 1, 1, 0, 0, 0, 0, 5, 0, 9, 1, 0, 3, 0, 2, 8, 9, 4, 0, 0, 1, 1] : List Nat).getD i 0
  | 8 => ([1, 1, 0, 5, 4, 8, 0, 3, 3, 3, 2, 9, 8, 5, 5, 0, 1, 1, 0, 1, 1, 0, 5, 4, 8, 0, 3, 3, 3, 2, 9, 8, 5, 5, 0, 1, 1] : List Nat).getD i 0
  | 9 => ([2, 2, 0, 0, 0, 7, 0, 6, 6, 6, 5, 9, 6, 0, 1, 1, 2, 2, 0, 2, 2, 0, 0, 0, 7, 0, 6, 6, 6, 5, 9, 6, 0, 1, 1, 2, 2] : List Nat).getD i 0
  | 10 => ([4, 4, 1, 1, 0, 3, 0, 2, 3, 3, 2, 0, 4, 1, 1, 1, 4, 4, 0, 4, 4, 1, 1, 0, 3, 0, 2, 3, 3, 2, 0, 4, 1, 1, 1, 4, 4] : List Nat).getD i 0
  | 11 => ([8, 8, 2, 2, 1, 7, 0, 4, 6, 6, 4, 0, 7, 1, 2, 2, 8, 8, 0, 8, 8, 2, 2, 1, 7, 0, 4, 6, 6, 4, 0, 7, 1, 2, 2, 8, 8] : List Nat).getD i 0
  | _ => 0 := by
  rfl

example (t : Nat) : Direct196Nongrowth.KFourUnitFourK34Physical.wordRow t =
  columnSum (wordDigits t) (wordWidth t) := by
  rfl

example (t : Nat) (ht : t < 12) :
    Canonical (wordNumber t) (wordDigits t) (wordWidth t) := by
  exact Direct196Nongrowth.KFourUnitFourK34Physical.word_canonical t ht

example (t : Nat) (ht : t < 12) :
    Admissible (wordWidth t) (wordRow t) := by
  exact Direct196Nongrowth.KFourUnitFourK34Physical.word_admissible t ht

example (t : Nat) (ht : t < 11) :
    step (wordNumber t) = wordNumber (t + 1) := by
  exact Direct196Nongrowth.KFourUnitFourK34Physical.word_step t ht

example (t : Nat) (ht : t < 11) :
    nextWidth (wordRow t) (wordWidth t) = wordWidth (t + 1) := by
  exact Direct196Nongrowth.KFourUnitFourK34Physical.word_next_width t ht

example (t : Nat) (ht : t < 11) (i : Nat)
    (hi : i < wordWidth (t + 1)) :
    nextColumns (wordRow t) (wordWidth t) i = wordRow (t + 1) i := by
  exact Direct196Nongrowth.KFourUnitFourK34Physical.word_columns t ht i hi

example (t : Nat) (ht : t ≤ 11) :
    orbit (wordNumber 0) t = wordNumber t := by
  exact Direct196Nongrowth.KFourUnitFourK34Physical.word_orbit t ht

example :
    Palindrome (orbit (wordNumber 0) 11) ∧
      (∀ t, t < 11 → ¬ Palindrome (orbit (wordNumber 0) t)) := by
  exact Direct196Nongrowth.KFourUnitFourK34Physical.word_first_palindrome

example (t : Nat) (ht : t < 12) :
    wordNumber t % 11 = orbit 196 (102 + t) % 11 ∧
      wordNumber t % 9 = orbit 196 (102 + t) % 9 := by
  exact Direct196Nongrowth.KFourUnitFourK34Physical.word_clock_residues t ht

example :
    110 ≤ (112 : Nat) ∧ 112 + 2 ≤ 4 * wordWidth 1 ∧
      2 * wordWidth 1 + 2 ≤ 112 ∧ 28 ≤ wordWidth 1 ∧
      112 - 10 = 102 ∧ 112 - 9 = 103 ∧ 112 + 1 = 113 := by
  exact Direct196Nongrowth.KFourUnitFourK34Physical.word_age_clock

example (t : Nat) (ht : 110 ≤ t) :
    orbit 196 (t - 10) ≠ 352952030258243000352952030258243 := by
  exact Direct196Nongrowth.KFourUnitFourK34Physical.rejected_k33_not_late_orbit t ht

example :
    FourStepRows (wordRow 0) (wordRow 1) (wordRow 2)
      (wordRow 3) (wordRow 4) 34 := by
  exact Direct196Nongrowth.KFourUnitFourK34RawFrame.control_four_rows

example : LowWordContext (wordRow 7) 37 := by
  exact Direct196Nongrowth.KFourUnitFourK34RawFrame.control_final_low

example :
    CoupledRows (wordRow 4) (wordRow 5) (wordRow 6) (wordRow 7) 35 36 := by
  exact Direct196Nongrowth.KFourUnitFourK34RawFrame.control_coupled_rows

example : FirstHighCut (wordRow 0) 34 3 3 := by
  exact Direct196Nongrowth.KFourUnitFourK34RawFrame.control_first_high

example :
    SameIncomingDigits (wordDigits 0) (wordDigits 1) 34 34 ∧
    SameIncomingDigits (wordDigits 1) (wordDigits 2) 34 35 ∧
    EarlierPrefix (wordDigits 0) (wordDigits 1) 34 34 ∧
    PreviousPrefixCases (wordDigits 1) (wordDigits 2) 34 35 ∧
    CoupledEarlierThird (wordDigits 0) (wordDigits 1) (wordDigits 2) 34 34 35 ∧
    EarlierHighAlternatives (wordRow 0) (wordRow 1) (wordRow 2) 34 3 5 := by
  exact Direct196Nongrowth.KFourUnitFourK34RawFrame.control_earlier_prefix

example :
    RetainedIncomingPorts 36 35 35 35
      (wordDigits 5) (wordDigits 4) (wordDigits 2) (wordDigits 3) := by
  exact Direct196Nongrowth.KFourUnitFourK34RawFrame.control_incoming_ports

example :
    RetainedDepartureAt (wordRow 4) (wordRow 5) (wordRow 6)
      (wordRow 7) (wordRow 3) (wordRow 2) 35 36 3 5 := by
  exact Direct196Nongrowth.KFourUnitFourK34RawFrame.control_departure

example :
    SevenFiveFollowing (wordRow 4) (wordRow 5) (wordRow 6) (wordRow 7)
      35 36 3 5 := by
  exact Direct196Nongrowth.KFourUnitFourK34RawFrame.control_seven_following

example :
    LowerFourNextColumns (wordRow 1) (wordRow 2) (wordRow 3)
      (wordRow 4) (wordRow 5) (wordRow 6) (wordRow 7) 34 36 := by
  exact Direct196Nongrowth.KFourUnitFourK34RawFrame.control_eighteen_next

example :
    wordRow 1 1 = 18 ∧ wordRow 1 2 = 9 ∧
    wordRow 4 3 = 7 ∧ wordRow 7 1 = 1 ∧ wordRow 7 3 = 5 ∧
    wordRow 7 4 = 4 ∧ wordRow 7 5 = 18 ∧ wordRow 2 7 = 3 ∧
    wordRow 6 7 ≤ 17 ∧
    wordDigits 1 3 = wordRow 0 3 - 10 ∧
    wordDigits 1 (34 - 1 - 3) =
      wordRow 0 3 - 10 + carry (wordRow 0) (34 - 1 - 3) ∧
    wordRow 1 3 = 2 * (wordRow 0 3 - 10) +
      carry (wordRow 0) (34 - 1 - 3) ∧
    (wordRow 0 2 ≤ 8 ∧ carry (wordRow 0) (34 - 3 + 1) = 0 ∧
      wordRow 1 2 = 2 * wordRow 0 2 + 1) ∧
    wordRow 2 3 + 10 * (carry (wordRow 1) 4 + carry (wordRow 1) 32) =
      2 * (wordRow 0 3 - 10) + carry (wordRow 0) 30 +
      wordRow 1 2 + carry (wordRow 1) 3 + carry (wordRow 1) 31 ∧
    wordRow 5 0 = 5 ∧ wordRow 5 1 = 4 ∧ wordRow 5 2 = 9 ∧
    wordDigits 5 0 = 4 ∧ wordDigits 10 0 = 4 ∧
    wordRow 10 0 = 8 ∧ carry (wordRow 10) 37 = 0 := by
  exact Direct196Nongrowth.KFourUnitFourK34RawFrame.control_selected_ports

example :
    112 - 10 = (102 : Nat) ∧ 112 - 9 = 103 ∧
    112 - 8 = 104 ∧ 112 - 7 = 105 ∧ 112 - 6 = 106 ∧
    112 - 5 = 107 ∧ 112 - 4 = 108 ∧ 112 - 3 = 109 ∧
    112 - 2 = 110 ∧ 112 - 1 = 111 ∧ 112 + 0 = 112 ∧ 112 + 1 = 113 := by
  exact Direct196Nongrowth.KFourUnitFourK34RawFrame.control_clock_alignment

example : Direct196Nongrowth.KFourUnitFourK34RawFrame.FixedRawFrame ↔
  ((∀ n, n < 12 → Canonical (wordNumber n) (wordDigits n) (wordWidth n)) ∧
    (∀ n, n < 11 → step (wordNumber n) = wordNumber (n + 1)) ∧
    (∀ n, n < 11 →
      nextWidth (wordRow n) (wordWidth n) = wordWidth (n + 1) ∧
      (∀ i, i < wordWidth (n + 1) →
        nextColumns (wordRow n) (wordWidth n) i = wordRow (n + 1) i)) ∧
    (SameIncomingDigits (wordDigits 0) (wordDigits 1) 34 34 ∧
    SameIncomingDigits (wordDigits 1) (wordDigits 2) 34 35 ∧
    EarlierPrefix (wordDigits 0) (wordDigits 1) 34 34 ∧
    PreviousPrefixCases (wordDigits 1) (wordDigits 2) 34 35 ∧
    CoupledEarlierThird (wordDigits 0) (wordDigits 1) (wordDigits 2) 34 34 35 ∧
    EarlierHighAlternatives (wordRow 0) (wordRow 1) (wordRow 2) 34 3 5) ∧
    RetainedIncomingPorts 36 35 35 35
      (wordDigits 5) (wordDigits 4) (wordDigits 2) (wordDigits 3) ∧
    FourStepRows (wordRow 0) (wordRow 1) (wordRow 2)
      (wordRow 3) (wordRow 4) 34 ∧
    CoupledRows (wordRow 4) (wordRow 5) (wordRow 6) (wordRow 7) 35 36 ∧
    LowWordContext (wordRow 7) 37 ∧
    FirstHighCut (wordRow 0) 34 3 3 ∧
    RetainedDepartureAt (wordRow 4) (wordRow 5) (wordRow 6)
      (wordRow 7) (wordRow 3) (wordRow 2) 35 36 3 5 ∧
    SevenFiveFollowing (wordRow 4) (wordRow 5) (wordRow 6) (wordRow 7)
      35 36 3 5 ∧
    LowerFourNextColumns (wordRow 1) (wordRow 2) (wordRow 3)
      (wordRow 4) (wordRow 5) (wordRow 6) (wordRow 7) 34 36 ∧
    (wordRow 1 1 = 18 ∧ wordRow 1 2 = 9 ∧
    wordRow 4 3 = 7 ∧ wordRow 7 1 = 1 ∧ wordRow 7 3 = 5 ∧
    wordRow 7 4 = 4 ∧ wordRow 7 5 = 18 ∧ wordRow 2 7 = 3 ∧
    wordRow 6 7 ≤ 17 ∧
    wordDigits 1 3 = wordRow 0 3 - 10 ∧
    wordDigits 1 (34 - 1 - 3) =
      wordRow 0 3 - 10 + carry (wordRow 0) (34 - 1 - 3) ∧
    wordRow 1 3 = 2 * (wordRow 0 3 - 10) +
      carry (wordRow 0) (34 - 1 - 3) ∧
    (wordRow 0 2 ≤ 8 ∧ carry (wordRow 0) (34 - 3 + 1) = 0 ∧
      wordRow 1 2 = 2 * wordRow 0 2 + 1) ∧
    wordRow 2 3 + 10 * (carry (wordRow 1) 4 + carry (wordRow 1) 32) =
      2 * (wordRow 0 3 - 10) + carry (wordRow 0) 30 +
      wordRow 1 2 + carry (wordRow 1) 3 + carry (wordRow 1) 31 ∧
    wordRow 5 0 = 5 ∧ wordRow 5 1 = 4 ∧ wordRow 5 2 = 9 ∧
    wordDigits 5 0 = 4 ∧ wordDigits 10 0 = 4 ∧
    wordRow 10 0 = 8 ∧ carry (wordRow 10) 37 = 0) ∧
    (112 - 10 = (102 : Nat) ∧ 112 - 9 = 103 ∧
    112 - 8 = 104 ∧ 112 - 7 = 105 ∧ 112 - 6 = 106 ∧
    112 - 5 = 107 ∧ 112 - 4 = 108 ∧ 112 - 3 = 109 ∧
    112 - 2 = 110 ∧ 112 - 1 = 111 ∧ 112 + 0 = 112 ∧ 112 + 1 = 113) ∧
    (110 ≤ (112 : Nat) ∧ 112 + 2 ≤ 4 * wordWidth 1 ∧
      2 * wordWidth 1 + 2 ≤ 112 ∧ 28 ≤ wordWidth 1 ∧
      112 - 10 = 102 ∧ 112 - 9 = 103 ∧ 112 + 1 = 113) ∧
    (Palindrome (orbit (wordNumber 0) 11) ∧
      (∀ n, n < 11 → ¬ Palindrome (orbit (wordNumber 0) n))) ∧
    (∀ n, n < 12 →
      wordNumber n % 11 = orbit 196 (102 + n) % 11 ∧
      wordNumber n % 9 = orbit 196 (102 + n) % 9)) := by
  exact Iff.rfl

example : FixedRawFrame := by
  exact Direct196Nongrowth.KFourUnitFourK34RawFrame.fixed_raw_frame

example :
    FixedRawFrame ∧ wordRow 2 7 ≤ 4 ∧ 10 ≤ wordRow 7 5 ∧
      row3 (wordRow 7) 37 5 ≤ 9 := by
  exact Direct196Nongrowth.KFourUnitFourK34RawFrame.raw_low_z_control

#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.wordNumber
#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.wordWidth
#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.wordDigits
#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.wordRow
#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.word_canonical
#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.word_admissible
#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.word_step
#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.word_next_width
#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.word_columns
#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.word_orbit
#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.word_first_palindrome
#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.word_clock_residues
#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.word_age_clock
#print axioms Direct196Nongrowth.KFourUnitFourK34Physical.rejected_k33_not_late_orbit
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.control_four_rows
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.control_final_low
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.control_coupled_rows
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.control_first_high
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.control_earlier_prefix
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.control_incoming_ports
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.control_departure
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.control_seven_following
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.control_eighteen_next
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.control_selected_ports
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.control_clock_alignment
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.FixedRawFrame
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.fixed_raw_frame
#print axioms Direct196Nongrowth.KFourUnitFourK34RawFrame.raw_low_z_control

example :
    ¬ (Palindrome (orbit 196 (112 + 1)) ∧
      Canonical (orbit 196 (112 - 9)) (wordDigits 1) 34) := by
  exact Direct196Nongrowth.KFourUnitFourK34ActualScope.control_not_actual_first_hit

#print axioms Direct196Nongrowth.KFourUnitFourK34ActualScope.control_not_actual_first_hit
