import P196.Direct196Overflow.MaskPopulation

/-!
Exactly one fixed generic physical control. No search or width padding.
The clock labels 104 through 111 are labels only. The width29 first row
fails the original late width47 bound, and its mass141 is divisible by3.
The source states no actual196 model and no universal mass conclusion.
SOURCE_ONLY_UNCOMPILED. Every decidable proof below remains unexecuted.
-/
namespace Direct196Nongrowth.KFourElevenFixedPhysicalControl

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open P196.Direct196Overflow.Population

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

def digitRows : List (List Nat) := [
  [7, 0, 9, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 9, 0, 7],
  [4, 1, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 7, 9, 1, 4, 1],
  [5, 5, 9, 7, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 7, 0, 6, 5],
  [0, 2, 0, 5, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 5, 0, 2, 1, 1],
  [1, 3, 2, 5, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 2, 6, 2, 3, 1],
  [2, 6, 4, 1, 5, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 1, 5, 6, 2],
  [4, 2, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 9, 2, 5],
  [9, 4, 9, 6, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 1, 6, 9, 4, 9]]

def widths : List Nat := [29, 30, 30, 31, 31, 31, 31, 31]

def values : List Nat := [70995555555555244444444448907, 141979999999999500000000008814, 560780000000005499999999987955, 1120570000000000000000000075020, 1326270000000000000000000825231, 2651550000000000000000001551462, 5293101000000000000000002103024, 9496113000000000000000003116949]

def endings : List Nat := [1, 0, 1, 0, 0, 0, 0, 1]

def digits (r i : Nat) : Nat := (digitRows.getD r []).getD i 0

def width (r : Nat) : Nat := widths.getD r 0

def number (r : Nat) : Nat := values.getD r 0

def columns (r : Nat) : Nat → Nat := columnSum (digits r) (width r)

theorem canonical_rows (r : Fin 8) :
    Canonical (number r.val) (digits r.val) (width r.val) := by
  have positive : ∀ s : Fin 8, 0 < width s.val := by decide
  have cap : ∀ s : Fin 8, width s.val ≤ 31 := by decide
  have small : ∀ (s : Fin 8) (i : Fin 31),
      i.val < width s.val → digits s.val i.val ≤ 9 := by decide
  have leading : ∀ s : Fin 8, 0 < digits s.val (width s.val - 1) := by decide
  have represented : ∀ s : Fin 8,
      value (digits s.val) (width s.val) = number s.val := by decide
  refine ⟨positive r, ?_, leading r, represented r⟩
  intro i hi
  exact small r ⟨i, by have := cap r; omega⟩ hi

theorem seven_numeric_steps :
    ∀ r : Fin 7, step (number r.val) = number (r.val + 1) := by decide

theorem seven_column_maps :
    ∀ (r : Fin 7) (i : Fin 31), i.val < width (r.val + 1) →
      nextColumns (columns r.val) (width r.val) i.val =
        columns (r.val + 1) i.val := by decide

theorem seven_endings :
    ∀ r : Fin 7,
      carry (columns r.val) (width r.val) = endings.getD r.val 0 := by decide

theorem true_centers :
    columns 0 14 = 4 ∧
    columns 1 14 = 14 ∧ columns 1 15 = 14 ∧
    columns 2 14 = 9 ∧ columns 2 15 = 9 ∧
    (∀ r : Fin 4, columns (r.val + 3) 15 = 0) := by decide

theorem relative_first_palindrome :
    (∀ r : Fin 7, ¬ Palindrome (number r.val)) ∧
      Palindrome (number 7) := by decide

theorem e_first_high :
    columns 3 4 = 12 ∧
      (∀ i : Fin 4, columns 3 i.val ≤ 9) := by decide

theorem d_all_small :
    ∀ i : Fin 31, columns 6 i.val ≤ 9 := by decide

theorem source_mass :
    digitSum (number 0) = 141 ∧ digitSum (number 0) % 3 = 0 := by decide

theorem source_fails_late_width : ¬ 47 ≤ width 0 := by decide

theorem source_is_not_actual196 :
    number 0 ≠ orbit 196 104 := by
  have mismatch : digitSum (number 0) % 9 ≠ phase 104 := by decide
  intro same
  apply mismatch
  rw [same]
  exact orbit_mass_phase 104

#print axioms canonical_rows
#print axioms seven_numeric_steps
#print axioms seven_column_maps
#print axioms seven_endings
#print axioms true_centers
#print axioms relative_first_palindrome
#print axioms e_first_high
#print axioms d_all_small
#print axioms source_mass
#print axioms source_fails_late_width
#print axioms source_is_not_actual196

end Direct196Nongrowth.KFourElevenFixedPhysicalControl
