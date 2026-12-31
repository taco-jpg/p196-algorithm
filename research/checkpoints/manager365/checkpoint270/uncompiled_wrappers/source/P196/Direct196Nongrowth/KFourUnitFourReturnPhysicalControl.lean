import P196.Foundations.LychrelDigitSums

/-!
One explicit nine-edge local ReturnEndpoint control.
SOURCE_ONLY_UNCOMPILED. All decimal values are a separate constructed
history. Clock114 is only a phase/width label; no equality with orbit196
is asserted. No fixed-width search or native evaluator was used.
-/
namespace Direct196Nongrowth.KFourUnitFourReturnPhysicalControl
open Lychrel196 DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

def fixedValue : Nat → Nat
  | 0 => 28133283516193619362144100133116380638060527223841
  | 1 => 42965556022277227723277200277242772277222065457023
  | 2 => 75041012044554455447554400554475544554444131013947
  | 3 => 149972025189000000004999901000049999999988152028004
  | 4 => 550792277078999999945000010999450000000969672307945
  | 5 => 1100495554047999999999999021000000000000840444605000
  | 6 => 1105559994528000000000000230999999999998245000545011
  | 7 => 2211009999956999999999990551000000000006500000100022
  | 8 => 4411020000012999999999992102000000000003099999101144
  | 9 => 8822039999915999999999994114999999999995199999302288
  | _ => 0

def fixedWidth : Nat → Nat
  | 0 => 50
  | 1 => 50
  | 2 => 50
  | 3 => 51
  | 4 => 51
  | 5 => 52
  | 6 => 52
  | 7 => 52
  | 8 => 52
  | 9 => 52
  | _ => 0

private def digits0 : Nat → Nat
  | 0 => 1
  | 1 => 4
  | 2 => 8
  | 3 => 3
  | 4 => 2
  | 5 => 2
  | 6 => 7
  | 7 => 2
  | 8 => 5
  | 9 => 0
  | 10 => 6
  | 11 => 0
  | 12 => 8
  | 13 => 3
  | 14 => 6
  | 15 => 0
  | 16 => 8
  | 17 => 3
  | 18 => 6
  | 19 => 1
  | 20 => 1
  | 21 => 3
  | 22 => 3
  | 23 => 1
  | 24 => 0
  | 25 => 0
  | 26 => 1
  | 27 => 4
  | 28 => 4
  | 29 => 1
  | 30 => 2
  | 31 => 6
  | 32 => 3
  | 33 => 9
  | 34 => 1
  | 35 => 6
  | 36 => 3
  | 37 => 9
  | 38 => 1
  | 39 => 6
  | 40 => 1
  | 41 => 5
  | 42 => 3
  | 43 => 8
  | 44 => 2
  | 45 => 3
  | 46 => 3
  | 47 => 1
  | 48 => 8
  | 49 => 2
  | _ => 0

private def digits1 : Nat → Nat
  | 0 => 3
  | 1 => 2
  | 2 => 0
  | 3 => 7
  | 4 => 5
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 0
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 7
  | 13 => 7
  | 14 => 2
  | 15 => 2
  | 16 => 7
  | 17 => 7
  | 18 => 2
  | 19 => 4
  | 20 => 2
  | 21 => 7
  | 22 => 7
  | 23 => 2
  | 24 => 0
  | 25 => 0
  | 26 => 2
  | 27 => 7
  | 28 => 7
  | 29 => 2
  | 30 => 3
  | 31 => 2
  | 32 => 7
  | 33 => 7
  | 34 => 2
  | 35 => 2
  | 36 => 7
  | 37 => 7
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 0
  | 42 => 6
  | 43 => 5
  | 44 => 5
  | 45 => 5
  | 46 => 6
  | 47 => 9
  | 48 => 2
  | 49 => 4
  | _ => 0

private def digits2 : Nat → Nat
  | 0 => 7
  | 1 => 4
  | 2 => 9
  | 3 => 3
  | 4 => 1
  | 5 => 0
  | 6 => 1
  | 7 => 3
  | 8 => 1
  | 9 => 4
  | 10 => 4
  | 11 => 4
  | 12 => 4
  | 13 => 5
  | 14 => 5
  | 15 => 4
  | 16 => 4
  | 17 => 5
  | 18 => 5
  | 19 => 7
  | 20 => 4
  | 21 => 4
  | 22 => 5
  | 23 => 5
  | 24 => 0
  | 25 => 0
  | 26 => 4
  | 27 => 4
  | 28 => 5
  | 29 => 5
  | 30 => 7
  | 31 => 4
  | 32 => 4
  | 33 => 5
  | 34 => 5
  | 35 => 4
  | 36 => 4
  | 37 => 5
  | 38 => 5
  | 39 => 4
  | 40 => 4
  | 41 => 0
  | 42 => 2
  | 43 => 1
  | 44 => 0
  | 45 => 1
  | 46 => 4
  | 47 => 0
  | 48 => 5
  | 49 => 7
  | _ => 0

private def digits3 : Nat → Nat
  | 0 => 4
  | 1 => 0
  | 2 => 0
  | 3 => 8
  | 4 => 2
  | 5 => 0
  | 6 => 2
  | 7 => 5
  | 8 => 1
  | 9 => 8
  | 10 => 8
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 9
  | 18 => 9
  | 19 => 4
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 1
  | 25 => 0
  | 26 => 9
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 4
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 9
  | 40 => 8
  | 41 => 1
  | 42 => 5
  | 43 => 2
  | 44 => 0
  | 45 => 2
  | 46 => 7
  | 47 => 9
  | 48 => 9
  | 49 => 4
  | 50 => 1
  | _ => 0

private def digits4 : Nat → Nat
  | 0 => 5
  | 1 => 4
  | 2 => 9
  | 3 => 7
  | 4 => 0
  | 5 => 3
  | 6 => 2
  | 7 => 7
  | 8 => 6
  | 9 => 9
  | 10 => 6
  | 11 => 9
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 5
  | 20 => 4
  | 21 => 9
  | 22 => 9
  | 23 => 9
  | 24 => 0
  | 25 => 1
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 5
  | 31 => 4
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 8
  | 40 => 7
  | 41 => 0
  | 42 => 7
  | 43 => 7
  | 44 => 2
  | 45 => 2
  | 46 => 9
  | 47 => 7
  | 48 => 0
  | 49 => 5
  | 50 => 5
  | _ => 0

private def digits5 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 5
  | 4 => 0
  | 5 => 6
  | 6 => 4
  | 7 => 4
  | 8 => 4
  | 9 => 0
  | 10 => 4
  | 11 => 8
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 1
  | 25 => 2
  | 26 => 0
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 9
  | 31 => 9
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 7
  | 40 => 4
  | 41 => 0
  | 42 => 4
  | 43 => 5
  | 44 => 5
  | 45 => 5
  | 46 => 9
  | 47 => 4
  | 48 => 0
  | 49 => 0
  | 50 => 1
  | 51 => 1
  | _ => 0

private def digits6 : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 5
  | 4 => 4
  | 5 => 5
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 5
  | 10 => 4
  | 11 => 2
  | 12 => 8
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 9
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 9
  | 23 => 9
  | 24 => 0
  | 25 => 3
  | 26 => 2
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 8
  | 40 => 2
  | 41 => 5
  | 42 => 4
  | 43 => 9
  | 44 => 9
  | 45 => 9
  | 46 => 5
  | 47 => 5
  | 48 => 5
  | 49 => 0
  | 50 => 1
  | 51 => 1
  | _ => 0

private def digits7 : Nat → Nat
  | 0 => 2
  | 1 => 2
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 5
  | 12 => 6
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 1
  | 25 => 5
  | 26 => 5
  | 27 => 0
  | 28 => 9
  | 29 => 9
  | 30 => 9
  | 31 => 9
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 6
  | 40 => 5
  | 41 => 9
  | 42 => 9
  | 43 => 9
  | 44 => 9
  | 45 => 9
  | 46 => 0
  | 47 => 0
  | 48 => 1
  | 49 => 1
  | 50 => 2
  | 51 => 2
  | _ => 0

private def digits8 : Nat → Nat
  | 0 => 4
  | 1 => 4
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 0
  | 12 => 3
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 2
  | 25 => 0
  | 26 => 1
  | 27 => 2
  | 28 => 9
  | 29 => 9
  | 30 => 9
  | 31 => 9
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 2
  | 40 => 1
  | 41 => 0
  | 42 => 0
  | 43 => 0
  | 44 => 0
  | 45 => 0
  | 46 => 2
  | 47 => 0
  | 48 => 1
  | 49 => 1
  | 50 => 4
  | 51 => 4
  | _ => 0

private def digits9 : Nat → Nat
  | 0 => 8
  | 1 => 8
  | 2 => 2
  | 3 => 2
  | 4 => 0
  | 5 => 3
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 1
  | 12 => 5
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 9
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 9
  | 23 => 9
  | 24 => 4
  | 25 => 1
  | 26 => 1
  | 27 => 4
  | 28 => 9
  | 29 => 9
  | 30 => 9
  | 31 => 9
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 5
  | 40 => 1
  | 41 => 9
  | 42 => 9
  | 43 => 9
  | 44 => 9
  | 45 => 9
  | 46 => 3
  | 47 => 0
  | 48 => 2
  | 49 => 2
  | 50 => 8
  | 51 => 8
  | _ => 0

def fixedDigits : Nat → Nat → Nat
  | 0 => digits0
  | 1 => digits1
  | 2 => digits2
  | 3 => digits3
  | 4 => digits4
  | 5 => digits5
  | 6 => digits6
  | 7 => digits7
  | 8 => digits8
  | 9 => digits9
  | _ => fun _ => 0

def fixedColumns (q : Nat) : Nat → Nat :=
  columnSum (fixedDigits q) (fixedWidth q)

/-- Literal TripleLowGuard expansion. The reflected inlet is L-1-i. -/
def ExpandedGuard (E F H : Nat → Nat) (L : Nat) : Prop :=
  ∀ i, i < L →
    let r := (4 * E i + 2 * (carry E i + carry E (L - 1 - i)) +
      (carry F i + carry F (L - 1 - i))) % 10
    (r = 9 ∧ 1 ≤ carry H i + carry H (L - 1 - i)) ∨
      (r ≠ 9 ∧ 2 * r + carry H i + carry H (L - 1 - i) ≤ 9)

/-- Complete finite numeric, digit, column, carry, width, residue and
local first-hit facts. There is intentionally no original196 equality. -/
structure PhysicalNineStepControl
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat) : Prop where
  canonical : ∀ q, q < 10 → Canonical (N q) (d q) (W q)
  exact_steps : ∀ q, q < 9 → step (N q) = N (q + 1)
  row_widths : W 0 = 50 ∧ W 1 = 50 ∧ W 2 = 50 ∧
    W 3 = 51 ∧ W 4 = 51 ∧
    W 5 = 52 ∧ W 6 = 52 ∧ W 7 = 52 ∧ W 8 = 52 ∧ W 9 = 52
  digit_joins : ∀ q, q < 9 → ∀ i, i < W (q + 1) →
    extended (columnSum (d q) (W q)) (W q) i = d (q + 1) i
  column_joins : ∀ q, q < 9 → ∀ i, i < W (q + 1) →
    nextColumns (columnSum (d q) (W q)) (W q) i =
      columnSum (d (q + 1)) (W (q + 1)) i
  exact_next_widths : ∀ q, q < 9 →
    nextWidth (columnSum (d q) (W q)) (W q) = W (q + 1)
  carry_modes : ∀ q, q < 9 →
    carry (columnSum (d q) (W q)) (W q) =
      (if q = 2 ∨ q = 4 then 1 else 0)
  no_early_palindrome : ∀ q, q ≤ 8 → ¬ Palindrome (orbit (N 0) q)
  terminal_value : orbit (N 0) 9 = N 9
  terminal_palindrome : Palindrome (N 9)
  earlier_high : 10 ≤ columnSum (d 5) (W 5) 5 ∧
    10 ≤ columnSum (d 6) (W 6) 3 ∧
    10 ≤ columnSum (d 7) (W 7) 11
  final_low : ∀ i, i < W 8 → columnSum (d 8) (W 8) i ≤ 9
  expanded_guard : ExpandedGuard (columnSum (d 5) (W 5))
    (columnSum (d 6) (W 6)) (columnSum (d 7) (W 7)) (W 5)
  actual_age_label : t = 114
  clock_widths : ∀ q, q < 10 →
    (t - 8 + q) + 11 ≤ 4 * W q ∧ 2 * W q ≤ (t - 8 + q) + 7
  finite_checkpoint_width : ∀ q, q < 10 → 47 ≤ W q
  necessary_phase : ∀ q, q < 10 →
    N q % 9 = (196 * 2 ^ (t - 8 + q)) % 9 ∧ N q % 11 = 0
  prefix_b : columnSum (d 3) (W 3) 0 = 5 ∧
    columnSum (d 3) (W 3) 1 = 4 ∧ columnSum (d 3) (W 3) 2 = 9
  prefix_g : columnSum (d 4) (W 4) 0 = 10 ∧
    columnSum (d 4) (W 4) 1 = 9 ∧ columnSum (d 4) (W 4) 2 = 9
  prefix_e : columnSum (d 5) (W 5) 0 = 1 ∧
    columnSum (d 5) (W 5) 1 = 1 ∧ columnSum (d 5) (W 5) 2 = 0
  prefix_a : columnSum (d 2) (W 2) 0 = 14 ∧
    columnSum (d 2) (W 2) 1 = 9 ∧ columnSum (d 2) (W 2) 2 = 9
  prefix_y : columnSum (d 1) (W 1) 0 = 7 ∧
    columnSum (d 1) (W 1) 1 = 4 ∧ columnSum (d 1) (W 1) 2 = 9
  prefix_z : columnSum (d 0) (W 0) 0 = 3 ∧
    columnSum (d 0) (W 0) 1 = 12 ∧ columnSum (d 0) (W 0) 2 = 9
  initial_digit_ports :
    d 3 0 = 4 ∧ d 3 (W 3 - 1) = 1 ∧ d 3 1 = 0 ∧ d 3 2 = 0 ∧
    d 3 (W 3 - 2) = 4 ∧ d 3 (W 3 - 3) = 9 ∧ d 3 (W 3 - 4) = 9 ∧
    d 2 0 = 7 ∧ d 2 (W 2 - 1) = 7 ∧ d 2 1 = 4 ∧
    d 2 (W 2 - 2) = 5 ∧ d 2 2 = 9 ∧ d 2 (W 2 - 3) = 0 ∧
    d 1 0 = 3 ∧ d 1 (W 1 - 1) = 4 ∧ d 1 1 = 2 ∧
    d 1 (W 1 - 2) = 2 ∧ d 1 2 = 0 ∧ d 1 (W 1 - 3) = 9
  initial_carry_ports :
    carry (columnSum (d 2) (W 2)) 1 = 1 ∧
    carry (columnSum (d 2) (W 2)) 2 = 1 ∧
    carry (columnSum (d 2) (W 2)) 3 = 1 ∧
    carry (columnSum (d 2) (W 2)) (W 2 - 1) = 0 ∧
    carry (columnSum (d 2) (W 2)) (W 2 - 2) = 0 ∧
    carry (columnSum (d 2) (W 2)) (W 2 - 3) = 0 ∧
    carry (columnSum (d 1) (W 1)) 1 = 0 ∧
    carry (columnSum (d 1) (W 1)) 2 = 0 ∧
    carry (columnSum (d 1) (W 1)) 3 = 0 ∧
    carry (columnSum (d 1) (W 1)) (W 1 - 1) = 0 ∧
    carry (columnSum (d 1) (W 1)) (W 1 - 2) = 1 ∧
    carry (columnSum (d 1) (W 1)) (W 1 - 3) = 1 ∧
    carry (columnSum (d 0) (W 0)) 1 = 0 ∧
    carry (columnSum (d 0) (W 0)) 2 = 1 ∧
    carry (columnSum (d 0) (W 0)) 3 = 1 ∧
    carry (columnSum (d 0) (W 0)) (W 0 - 1) = 1 ∧
    carry (columnSum (d 0) (W 0)) (W 0 - 2) = 0 ∧
    carry (columnSum (d 0) (W 0)) (W 0 - 3) = 0
  literal_first_nongrowing :
    carry (nextColumns (columnSum (d 5) (W 5)) (W 5)) (W 5) = 0
  literal_second_nongrowing :
    carry (nextColumns (nextColumns (columnSum (d 5) (W 5)) (W 5)) (W 5))
      (W 5) = 0
  literal_second : ∀ i, i < W 5 →
    nextColumns (nextColumns (columnSum (d 5) (W 5)) (W 5)) (W 5) i =
      columnSum (d 7) (W 7) i
  literal_third : ∀ i, i < W 5 →
    nextColumns (nextColumns (nextColumns (columnSum (d 5) (W 5)) (W 5))
      (W 5)) (W 5) i = columnSum (d 8) (W 8) i

private theorem canonical_0 :
    Canonical (fixedValue 0) (fixedDigits 0) (fixedWidth 0) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have h : ∀ i : Fin 50, fixedDigits 0 i ≤ 9 := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem canonical_1 :
    Canonical (fixedValue 1) (fixedDigits 1) (fixedWidth 1) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have h : ∀ i : Fin 50, fixedDigits 1 i ≤ 9 := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem canonical_2 :
    Canonical (fixedValue 2) (fixedDigits 2) (fixedWidth 2) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have h : ∀ i : Fin 50, fixedDigits 2 i ≤ 9 := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem canonical_3 :
    Canonical (fixedValue 3) (fixedDigits 3) (fixedWidth 3) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have h : ∀ i : Fin 51, fixedDigits 3 i ≤ 9 := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem canonical_4 :
    Canonical (fixedValue 4) (fixedDigits 4) (fixedWidth 4) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have h : ∀ i : Fin 51, fixedDigits 4 i ≤ 9 := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem canonical_5 :
    Canonical (fixedValue 5) (fixedDigits 5) (fixedWidth 5) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have h : ∀ i : Fin 52, fixedDigits 5 i ≤ 9 := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem canonical_6 :
    Canonical (fixedValue 6) (fixedDigits 6) (fixedWidth 6) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have h : ∀ i : Fin 52, fixedDigits 6 i ≤ 9 := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem canonical_7 :
    Canonical (fixedValue 7) (fixedDigits 7) (fixedWidth 7) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have h : ∀ i : Fin 52, fixedDigits 7 i ≤ 9 := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem canonical_8 :
    Canonical (fixedValue 8) (fixedDigits 8) (fixedWidth 8) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have h : ∀ i : Fin 52, fixedDigits 8 i ≤ 9 := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem canonical_9 :
    Canonical (fixedValue 9) (fixedDigits 9) (fixedWidth 9) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have h : ∀ i : Fin 52, fixedDigits 9 i ≤ 9 := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem digits_0_1 :
    ∀ i, i < fixedWidth 1 →
      extended (fixedColumns 0) (fixedWidth 0) i = fixedDigits 1 i := by
  have h : ∀ i : Fin 50,
      extended (fixedColumns 0) (fixedWidth 0) i = fixedDigits 1 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem columns_0_1 :
    ∀ i, i < fixedWidth 1 →
      nextColumns (fixedColumns 0) (fixedWidth 0) i = fixedColumns 1 i := by
  have h : ∀ i : Fin 50,
      nextColumns (fixedColumns 0) (fixedWidth 0) i = fixedColumns 1 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem mode_0 :
    carry (fixedColumns 0) (fixedWidth 0) = 0 := by decide

private theorem digits_1_2 :
    ∀ i, i < fixedWidth 2 →
      extended (fixedColumns 1) (fixedWidth 1) i = fixedDigits 2 i := by
  have h : ∀ i : Fin 50,
      extended (fixedColumns 1) (fixedWidth 1) i = fixedDigits 2 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem columns_1_2 :
    ∀ i, i < fixedWidth 2 →
      nextColumns (fixedColumns 1) (fixedWidth 1) i = fixedColumns 2 i := by
  have h : ∀ i : Fin 50,
      nextColumns (fixedColumns 1) (fixedWidth 1) i = fixedColumns 2 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem mode_1 :
    carry (fixedColumns 1) (fixedWidth 1) = 0 := by decide

private theorem digits_2_3 :
    ∀ i, i < fixedWidth 3 →
      extended (fixedColumns 2) (fixedWidth 2) i = fixedDigits 3 i := by
  have h : ∀ i : Fin 51,
      extended (fixedColumns 2) (fixedWidth 2) i = fixedDigits 3 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem columns_2_3 :
    ∀ i, i < fixedWidth 3 →
      nextColumns (fixedColumns 2) (fixedWidth 2) i = fixedColumns 3 i := by
  have h : ∀ i : Fin 51,
      nextColumns (fixedColumns 2) (fixedWidth 2) i = fixedColumns 3 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem mode_2 :
    carry (fixedColumns 2) (fixedWidth 2) = 1 := by decide

private theorem digits_3_4 :
    ∀ i, i < fixedWidth 4 →
      extended (fixedColumns 3) (fixedWidth 3) i = fixedDigits 4 i := by
  have h : ∀ i : Fin 51,
      extended (fixedColumns 3) (fixedWidth 3) i = fixedDigits 4 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem columns_3_4 :
    ∀ i, i < fixedWidth 4 →
      nextColumns (fixedColumns 3) (fixedWidth 3) i = fixedColumns 4 i := by
  have h : ∀ i : Fin 51,
      nextColumns (fixedColumns 3) (fixedWidth 3) i = fixedColumns 4 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem mode_3 :
    carry (fixedColumns 3) (fixedWidth 3) = 0 := by decide

private theorem digits_4_5 :
    ∀ i, i < fixedWidth 5 →
      extended (fixedColumns 4) (fixedWidth 4) i = fixedDigits 5 i := by
  have h : ∀ i : Fin 52,
      extended (fixedColumns 4) (fixedWidth 4) i = fixedDigits 5 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem columns_4_5 :
    ∀ i, i < fixedWidth 5 →
      nextColumns (fixedColumns 4) (fixedWidth 4) i = fixedColumns 5 i := by
  have h : ∀ i : Fin 52,
      nextColumns (fixedColumns 4) (fixedWidth 4) i = fixedColumns 5 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem mode_4 :
    carry (fixedColumns 4) (fixedWidth 4) = 1 := by decide

private theorem digits_5_6 :
    ∀ i, i < fixedWidth 6 →
      extended (fixedColumns 5) (fixedWidth 5) i = fixedDigits 6 i := by
  have h : ∀ i : Fin 52,
      extended (fixedColumns 5) (fixedWidth 5) i = fixedDigits 6 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem columns_5_6 :
    ∀ i, i < fixedWidth 6 →
      nextColumns (fixedColumns 5) (fixedWidth 5) i = fixedColumns 6 i := by
  have h : ∀ i : Fin 52,
      nextColumns (fixedColumns 5) (fixedWidth 5) i = fixedColumns 6 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem mode_5 :
    carry (fixedColumns 5) (fixedWidth 5) = 0 := by decide

private theorem digits_6_7 :
    ∀ i, i < fixedWidth 7 →
      extended (fixedColumns 6) (fixedWidth 6) i = fixedDigits 7 i := by
  have h : ∀ i : Fin 52,
      extended (fixedColumns 6) (fixedWidth 6) i = fixedDigits 7 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem columns_6_7 :
    ∀ i, i < fixedWidth 7 →
      nextColumns (fixedColumns 6) (fixedWidth 6) i = fixedColumns 7 i := by
  have h : ∀ i : Fin 52,
      nextColumns (fixedColumns 6) (fixedWidth 6) i = fixedColumns 7 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem mode_6 :
    carry (fixedColumns 6) (fixedWidth 6) = 0 := by decide

private theorem digits_7_8 :
    ∀ i, i < fixedWidth 8 →
      extended (fixedColumns 7) (fixedWidth 7) i = fixedDigits 8 i := by
  have h : ∀ i : Fin 52,
      extended (fixedColumns 7) (fixedWidth 7) i = fixedDigits 8 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem columns_7_8 :
    ∀ i, i < fixedWidth 8 →
      nextColumns (fixedColumns 7) (fixedWidth 7) i = fixedColumns 8 i := by
  have h : ∀ i : Fin 52,
      nextColumns (fixedColumns 7) (fixedWidth 7) i = fixedColumns 8 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem mode_7 :
    carry (fixedColumns 7) (fixedWidth 7) = 0 := by decide

private theorem digits_8_9 :
    ∀ i, i < fixedWidth 9 →
      extended (fixedColumns 8) (fixedWidth 8) i = fixedDigits 9 i := by
  have h : ∀ i : Fin 52,
      extended (fixedColumns 8) (fixedWidth 8) i = fixedDigits 9 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem columns_8_9 :
    ∀ i, i < fixedWidth 9 →
      nextColumns (fixedColumns 8) (fixedWidth 8) i = fixedColumns 9 i := by
  have h : ∀ i : Fin 52,
      nextColumns (fixedColumns 8) (fixedWidth 8) i = fixedColumns 9 i := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem mode_8 :
    carry (fixedColumns 8) (fixedWidth 8) = 0 := by decide

/-- Literal congruence donor: Raw32 source8d420, private next_ng_congr.
Only its proof text is reused; no parent proof process is repeated. -/
private theorem next_ng_congr (q r : Nat → Nat) (L : Nat)
    (h : ∀ i, i<L → q i=r i) (hq : carry q L=0) (hr : carry r L=0) :
    ∀ i, i<L → nextColumns q L i=nextColumns r L i := by
  intro i hi
  have hj : L-1-i<L := by omega
  simp only [nextColumns, hq, hr, if_true, columnSum, reflected]
  rw [output_congr_upto q r L h i hi, output_congr_upto q r L h (L-1-i) hj]

private theorem literal_carries_and_maps :
    carry (nextColumns (fixedColumns 5) 52) 52 = 0 ∧
    carry (nextColumns (nextColumns (fixedColumns 5) 52) 52) 52 = 0 ∧
    (∀ i, i < 52 →
      nextColumns (nextColumns (fixedColumns 5) 52) 52 i = fixedColumns 7 i) ∧
    (∀ i, i < 52 →
      nextColumns (nextColumns (nextColumns (fixedColumns 5) 52) 52) 52 i =
        fixedColumns 8 i) := by
  have h1 : carry (nextColumns (fixedColumns 5) 52) 52 = 0 :=
    (carry_congr_upto _ _ 52 columns_5_6 52 (Nat.le_refl 52)).trans mode_6
  have h2map : ∀ i, i < 52 →
      nextColumns (nextColumns (fixedColumns 5) 52) 52 i = fixedColumns 7 i := by
    intro i hi
    exact (next_ng_congr _ _ 52 columns_5_6 h1 mode_6 i hi).trans
      (columns_6_7 i hi)
  have h2 : carry (nextColumns (nextColumns (fixedColumns 5) 52) 52) 52 = 0 :=
    (carry_congr_upto _ _ 52 h2map 52 (Nat.le_refl 52)).trans mode_7
  have h3map : ∀ i, i < 52 →
      nextColumns (nextColumns (nextColumns (fixedColumns 5) 52) 52) 52 i =
        fixedColumns 8 i := by
    intro i hi
    exact (next_ng_congr _ _ 52 h2map h2 mode_7 i hi).trans (columns_7_8 i hi)
  exact ⟨h1, h2, h2map, h3map⟩

private theorem expanded_guard :
    ExpandedGuard (fixedColumns 5) (fixedColumns 6) (fixedColumns 7) 52 := by
  have h : ∀ i : Fin 52,
      let r := (4 * fixedColumns 5 i +
        2 * (carry (fixedColumns 5) i + carry (fixedColumns 5) (52 - 1 - i.val)) +
        (carry (fixedColumns 6) i + carry (fixedColumns 6) (52 - 1 - i.val))) % 10
      (r = 9 ∧ 1 ≤ carry (fixedColumns 7) i +
        carry (fixedColumns 7) (52 - 1 - i.val)) ∨
      (r ≠ 9 ∧ 2 * r + carry (fixedColumns 7) i +
        carry (fixedColumns 7) (52 - 1 - i.val) ≤ 9) := by decide
  exact fun i hi => h ⟨i, hi⟩

private theorem fixed_steps : ∀ q, q < 9 →
    step (fixedValue q) = fixedValue (q + 1) := by
  have h : ∀ q : Fin 9, step (fixedValue q) = fixedValue (q.val + 1) := by decide
  exact fun q hq => h ⟨q, hq⟩

private theorem fixed_trace (q : Nat) (hq : q < 10) :
    orbit (fixedValue 0) q = fixedValue q := by
  revert hq
  induction q with
  | zero => intro _; rfl
  | succ q ih =>
    intro hq
    change step (orbit (fixedValue 0) q) = fixedValue (q + 1)
    rw [ih (by omega)]
    exact fixed_steps q (by omega)

private theorem fixed_nonpal : ∀ q, q < 9 → ¬ Palindrome (fixedValue q) := by
  have h : ∀ q : Fin 9, ¬ Palindrome (fixedValue q) := by decide
  exact fun q hq => h ⟨q, hq⟩

/-- One literal complete physical control, including the SAME Y/Z ancestry
and all terminal fields. This is not an original196 occurrence theorem. -/
theorem physical_control :
    PhysicalNineStepControl 114 fixedValue fixedWidth fixedDigits := by
  refine {
    canonical := ?_
    exact_steps := fixed_steps
    row_widths := by decide
    digit_joins := ?_
    column_joins := ?_
    exact_next_widths := ?_
    carry_modes := ?_
    no_early_palindrome := by
      intro q hq
      simpa only [fixed_trace q (by omega)] using fixed_nonpal q (by omega)
    terminal_value := fixed_trace 9 (by decide)
    terminal_palindrome := by decide
    earlier_high := by decide
    final_low := ?_
    expanded_guard := expanded_guard
    actual_age_label := rfl
    clock_widths := ?_
    finite_checkpoint_width := ?_
    necessary_phase := ?_
    prefix_b := by decide
    prefix_g := by decide
    prefix_e := by decide
    prefix_a := by decide
    prefix_y := by decide
    prefix_z := by decide
    initial_digit_ports := by decide
    initial_carry_ports := by decide
    literal_first_nongrowing := literal_carries_and_maps.1
    literal_second_nongrowing := literal_carries_and_maps.2.1
    literal_second := literal_carries_and_maps.2.2.1
    literal_third := literal_carries_and_maps.2.2.2
  }
  ·
    intro q hq
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · subst q
      exact canonical_0
    · subst q
      exact canonical_1
    · subst q
      exact canonical_2
    · subst q
      exact canonical_3
    · subst q
      exact canonical_4
    · subst q
      exact canonical_5
    · subst q
      exact canonical_6
    · subst q
      exact canonical_7
    · subst q
      exact canonical_8
    · subst q
      exact canonical_9

  ·
    intro q hq
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · subst q
      exact digits_0_1
    · subst q
      exact digits_1_2
    · subst q
      exact digits_2_3
    · subst q
      exact digits_3_4
    · subst q
      exact digits_4_5
    · subst q
      exact digits_5_6
    · subst q
      exact digits_6_7
    · subst q
      exact digits_7_8
    · subst q
      exact digits_8_9

  ·
    intro q hq
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · subst q
      exact columns_0_1
    · subst q
      exact columns_1_2
    · subst q
      exact columns_2_3
    · subst q
      exact columns_3_4
    · subst q
      exact columns_4_5
    · subst q
      exact columns_5_6
    · subst q
      exact columns_6_7
    · subst q
      exact columns_7_8
    · subst q
      exact columns_8_9

  · have h : ∀ q : Fin 9,
        nextWidth (fixedColumns q) (fixedWidth q) = fixedWidth (q.val + 1) := by decide
    exact fun q hq => h ⟨q, hq⟩
  ·
    intro q hq
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · subst q
      change carry (fixedColumns 0) (fixedWidth 0) = 0
      exact mode_0
    · subst q
      change carry (fixedColumns 1) (fixedWidth 1) = 0
      exact mode_1
    · subst q
      change carry (fixedColumns 2) (fixedWidth 2) = 1
      exact mode_2
    · subst q
      change carry (fixedColumns 3) (fixedWidth 3) = 0
      exact mode_3
    · subst q
      change carry (fixedColumns 4) (fixedWidth 4) = 1
      exact mode_4
    · subst q
      change carry (fixedColumns 5) (fixedWidth 5) = 0
      exact mode_5
    · subst q
      change carry (fixedColumns 6) (fixedWidth 6) = 0
      exact mode_6
    · subst q
      change carry (fixedColumns 7) (fixedWidth 7) = 0
      exact mode_7
    · subst q
      change carry (fixedColumns 8) (fixedWidth 8) = 0
      exact mode_8

  · have h : ∀ i : Fin 52, fixedColumns 8 i ≤ 9 := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ q : Fin 10,
        (114 - 8 + q.val) + 11 ≤ 4 * fixedWidth q ∧
          2 * fixedWidth q ≤ (114 - 8 + q.val) + 7 := by decide
    exact fun q hq => h ⟨q, hq⟩
  · have h : ∀ q : Fin 10, 47 ≤ fixedWidth q := by decide
    exact fun q hq => h ⟨q, hq⟩
  · have h : ∀ q : Fin 10,
        fixedValue q % 9 = (196 * 2 ^ (114 - 8 + q.val)) % 9 ∧
          fixedValue q % 11 = 0 := by decide
    exact fun q hq => h ⟨q, hq⟩

/-- OPEN membership predicate. This declaration is a specification only;
no inhabitant, axiom, or occurrence assertion is supplied. -/
def OriginalRowOccurrence (t : Nat) : Prop :=
  110 ≤ t ∧ orbit 196 (t - 8) = fixedValue 0

/-- Exact conditional transport identifies the missing original-history
equality without replacing it by phase, width or a local control. -/
theorem occurrence_propagates (t : Nat) (hOcc : OriginalRowOccurrence t) :
    ∀ q, q < 10 → orbit 196 (t - 8 + q) = fixedValue q := by
  intro q hq
  calc
    orbit 196 (t - 8 + q) = orbit (fixedValue 0) q := by
      rw [LychrelCertificates.orbit_add, hOcc.2]
    _ = fixedValue q := fixed_trace q hq

/-- Actual first-hit ancestry remains an independent obligation.
If the original row equality is supplied, the computed local nine-step
window is exactly the original window; the earlier prefix is not supplied. -/
theorem occurrence_local_first_hit (t : Nat) (hOcc : OriginalRowOccurrence t) :
    (∀ q, q ≤ 8 → ¬ Palindrome (orbit 196 (t - 8 + q))) ∧
    Palindrome (orbit 196 (t + 1)) := by
  have hTrace := occurrence_propagates t hOcc
  refine ⟨?_, ?_⟩
  · intro q hq
    simpa only [hTrace q (by omega)] using fixed_nonpal q (by omega)
  · have ht := hOcc.1
    have hIndex : t - 8 + 9 = t + 1 := by omega
    have he := hTrace 9 (by decide)
    rw [hIndex] at he
    simpa only [he] using physical_control.terminal_palindrome

/-- This supplies all canonical actual rows only conditionally on the
missing SAME-Z occurrence equality. No such equality is constructed. -/
theorem occurrence_canonical_rows (t : Nat) (hOcc : OriginalRowOccurrence t) :
    ∀ q, q < 10 →
      Canonical (orbit 196 (t - 8 + q)) (fixedDigits q) (fixedWidth q) := by
  intro q hq
  simpa only [occurrence_propagates t hOcc q hq] using
    physical_control.canonical q hq

/-- Given the missing row equality, the first-hit hypothesis reduces
exactly to the earlier original prefix. The complete nine-row local
window has no palindrome; no least-high interpretation of k is used. -/
theorem occurrence_first_hit_iff (t : Nat) (hOcc : OriginalRowOccurrence t) :
    (∀ a, a ≤ t → ¬ Palindrome (orbit 196 a)) ↔
      (∀ a, a < t - 8 → ¬ Palindrome (orbit 196 a)) := by
  have ht := hOcc.1
  constructor
  · intro h a ha
    exact h a (by omega)
  · intro h a ha
    by_cases hBefore : a < t - 8
    · exact h a hBefore
    · have hq : a - (t - 8) ≤ 8 := by omega
      have hIndex : t - 8 + (a - (t - 8)) = a := by omega
      have hNo := (occurrence_local_first_hit t hOcc).1 (a - (t - 8)) hq
      simpa only [hIndex] using hNo

/-- The original clock also supplies one incoming edge before the
constructed Z row. The control does not supply such an edge. This conditional
fact isolates an exact additional ancestry obligation without selecting
a new local witness or asserting membership. -/
theorem occurrence_requires_incoming (t : Nat) (hOcc : OriginalRowOccurrence t) :
    step (orbit 196 (t - 9)) = fixedValue 0 := by
  have ht := hOcc.1
  have hIndex : t - 9 + 1 = t - 8 := by omega
  calc
    step (orbit 196 (t - 9)) = orbit 196 (t - 9 + 1) := rfl
    _ = orbit 196 (t - 8) := congrArg (orbit 196) hIndex
    _ = fixedValue 0 := hOcc.2

#print axioms physical_control
#print axioms occurrence_propagates
#print axioms occurrence_local_first_hit
#print axioms occurrence_canonical_rows
#print axioms occurrence_first_hit_iff
#print axioms occurrence_requires_incoming
end Direct196Nongrowth.KFourUnitFourReturnPhysicalControl
