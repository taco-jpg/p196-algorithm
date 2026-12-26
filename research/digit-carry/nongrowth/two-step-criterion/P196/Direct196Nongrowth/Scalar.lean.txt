import Std

/-! Necessary full-column restrictions for the incoming nongrowth branch
of a first-palindrome history. The two inputs are the actual mirrored
incoming carries when this module is used by Profiles. No temporal carry
choices, source occurrence, or first-hit impossibility are asserted here. -/
namespace Direct196Nongrowth

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def image (a l h : Nat) : Nat := (a + l) % 10 + (a + h) % 10

def LowSource (a : Nat) : Prop := a ≤ 4 ∨ (9 ≤ a ∧ a ≤ 14)

def LowGuard (a l h : Nat) : Prop :=
  (a = 9 ∧ 1 ≤ l + h) ∨
    (a ≠ 9 ∧ 2 * (a % 10) + l + h ≤ 9)

/-- The coefficient nine is the unique carry-sensitive wrap exception. -/
theorem image_small_iff (a l h : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1) :
    image a l h ≤ 9 ↔ LowGuard a l h := by
  unfold image LowGuard
  by_cases h9 : a = 9
  · subst a
    omega
  · omega

theorem image_bounded (a l h : Nat) : image a l h ≤ 18 := by
  unfold image
  omega

/-- Every column of the complete prior word lies in this alphabet. -/
theorem low_source_of_image_small (a l h : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1)
    (hs : image a l h ≤ 9) : LowSource a := by
  unfold image at hs
  unfold LowSource
  omega

/-- A sharp carry guard for the two top coefficients of the alphabet. -/
theorem four_fourteen_guard (a l h : Nat)
    (ha : a = 4 ∨ a = 14) (hl : l ≤ 1) (hh : h ≤ 1) :
    image a l h ≤ 9 ↔ l + h ≤ 1 := by
  unfold image
  rcases ha with ha | ha <;> subst a <;> omega

def TwoSourceGuard (a l h : Nat) : Prop :=
  a % 10 = 0 ∨ a % 10 = 1 ∨ a % 10 = 5 ∨ a % 10 = 6 ∨
  ((a % 10 = 2 ∨ a % 10 = 7) ∧ l + h = 0) ∨
  ((a % 10 = 4 ∨ a = 9) ∧ 1 ≤ l + h)

/-- Exact scalar preimage of the first all-column alphabet. This still
retains the two shared actual inlets when applied to a physical word. -/
theorem low_source_image_iff (a l h : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1) :
    LowSource (image a l h) ↔ TwoSourceGuard a l h := by
  unfold LowSource image TwoSourceGuard
  omega

/-- Two consecutive nongrowth edges ending in a low word exclude these
four coefficients everywhere in the earliest complete source word. -/
theorem two_nongrowth_excluded (a l h : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1)
    (hs : LowSource (image a l h)) :
    a ≠ 3 ∧ a ≠ 8 ∧ a ≠ 13 ∧ a ≠ 18 := by
  unfold LowSource image at hs
  constructor
  · intro h; subst a; omega
  constructor
  · intro h; subst a; omega
  constructor
  · intro h; subst a; omega
  · intro h; subst a; omega

#print axioms image_small_iff
#print axioms image_bounded
#print axioms low_source_of_image_small
#print axioms four_fourteen_guard
#print axioms low_source_image_iff
#print axioms two_nongrowth_excluded

end Direct196Nongrowth
