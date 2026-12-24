import P196.Foundations.LychrelDigitSums

/-!
Two fixed ordinary decimal controls. Each has one genuine growth step,
then four genuine nongrowth steps, with its first palindrome at step five.
The complete folded profile after the growth has outer coefficient one
and second coefficient zero (false) or one (true). The finite tables below
are tied to the original orbit, canonical digits, and terminal carries.
No occurrence in orbit196 or predecessor of either seed is asserted.

SOURCE ONLY: compilation, kernel replay, and imported axiom audit pending.
-/
namespace Direct196Nongrowth.PostGrowthSecondControls

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def seedZero : Nat := 9 * 10 ^ 15 + 9 * 10 ^ 14 + 1 + 100529 * 10 ^ 5

def seedOne : Nat := 9 * 10 ^ 15 + 1 + 100529 * 10 ^ 5

/-- false is the second-zero control; true is the second-one control. -/
def seed (b : Bool) : Nat := if b then seedOne else seedZero

def digits (n i : Nat) : Nat := n / 10 ^ i % 10

def width (k : Nat) : Nat := if k = 0 then 16 else 17

/-- Literal values for the two fixed six-state histories. -/
def state (b : Bool) : Nat → Nat
  | 0 => if b then 9000010052900001 else 9900010052900001
  | 1 => if b then 10000102553000010 else 10900102553000100
  | 2 => if b then 11000138073100011 else 11000138073101001
  | 3 => if b then 22000275156200022 else 21010275156201012
  | 4 => if b then 44000540313400044 else 42020540313402024
  | 5 => if b then 88000971617900088 else 84040971617904048
  | _ => 0

private theorem checked_orbit : ∀ b : Bool, ∀ k : Fin 6,
    orbit (seed b) k.val = state b k.val := by decide

/-- Every displayed value is an iterate of the original numeric step. -/
theorem exact_orbit (b : Bool) (k : Nat) (hk : k ≤ 5) :
    orbit (seed b) k = state b k :=
  checked_orbit b ⟨k, by omega⟩

private theorem checked_palindromes : ∀ b : Bool,
    (∀ k : Fin 5, ¬ Palindrome (state b k.val)) ∧
      Palindrome (state b 5) := by decide

/-- Neither the seed nor any of its first four outputs is palindromic. -/
theorem first_palindrome_five (b : Bool) :
    (∀ k, k < 5 → ¬ Palindrome (orbit (seed b) k)) ∧
      Palindrome (orbit (seed b) 5) := by
  have h := checked_palindromes b
  constructor
  · intro k hk
    simpa only [exact_orbit b k (by omega)] using h.1 ⟨k, hk⟩
  · simpa only [exact_orbit b 5 (by decide)] using h.2

private theorem checked_leading_and_value : ∀ b : Bool, ∀ k : Fin 6,
    0 < digits (state b k.val) (width k.val - 1) ∧
      value (digits (state b k.val)) (width k.val) = state b k.val := by
  decide

/-- Canonical width16 at the seed, followed by five canonical width17 states. -/
theorem canonical_history (b : Bool) (k : Nat) (hk : k ≤ 5) :
    Canonical (orbit (seed b) k) (digits (orbit (seed b) k)) (width k) := by
  have h := checked_leading_and_value b ⟨k, by omega⟩
  have ht : Canonical (state b k) (digits (state b k)) (width k) := by
    refine ⟨?_, ?_, h.1, h.2⟩
    · unfold width
      split <;> decide
    · intro i _
      unfold digits
      have hm := Nat.mod_lt (state b k / 10 ^ i) (by decide : 0 < 10)
      omega
  simpa only [exact_orbit b k hk] using ht

private theorem checked_carries : ∀ b : Bool, ∀ k : Fin 5,
    carry (columnSum (digits (state b k.val)) (width k.val)) (width k.val) =
      if k.val = 0 then 1 else 0 := by decide

/-- The complete terminal-carry clock is exactly 1,0,0,0,0. -/
theorem actual_carry_clock (b : Bool) (k : Nat) (hk : k < 5) :
    carry (columnSum (digits (orbit (seed b) k)) (width k)) (width k) =
      if k = 0 then 1 else 0 := by
  simpa only [exact_orbit b k (by omega)] using checked_carries b ⟨k, hk⟩

/-- The same actual post-growth source has outer one and second zero or one. -/
theorem post_growth_columns (b : Bool) :
    columnSum (digits (orbit (seed b) 1)) 17 0 = 1 ∧
      columnSum (digits (orbit (seed b) 1)) 17 1 = (if b then 1 else 0) := by
  rw [exact_orbit b 1 (by decide)]
  cases b <;> decide

/-- From the actual post-growth integer, the first palindrome is four steps away. -/
theorem post_growth_first_palindrome_four (b : Bool) :
    (∀ k, k < 4 → ¬ Palindrome (orbit (step (seed b)) k)) ∧
      Palindrome (orbit (step (seed b)) 4) := by
  have h := first_palindrome_five b
  constructor
  · intro k hk
    rw [orbit_from_step]
    exact h.1 (k + 1) (by omega)
  · rw [orbit_from_step]
    exact h.2

#print axioms exact_orbit
#print axioms first_palindrome_five
#print axioms canonical_history
#print axioms actual_carry_clock
#print axioms post_growth_columns
#print axioms post_growth_first_palindrome_four

end Direct196Nongrowth.PostGrowthSecondControls
