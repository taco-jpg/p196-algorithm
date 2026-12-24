import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Three complete literal ordinary decimal controls.
The bounded complete-word search found seed3999947710 with first palindrome
at time8, C fourth coefficient16, and clock00101000. Every displayed row
of this first control is zero modulo11 and nonzero modulo3.

The separately supplied seed639964000 has two actual predecessors before
an alternative realization of the SAME C pairword. Its first palindrome
is at time10, with clock0100101000. Its first three residues modulo11 are
5,10,9; only the shared suffix from D is zero modulo11. Every row is
nonzero modulo3. No all-row-zero11 premise is attached to this second seed.

The third supplied seed1997890510 has four actual predecessors before C
and its first palindrome at time12. Its clock is000100101000. All thirteen
rows are zero modulo11 and nonzero modulo3. Its C row has physical width11,
fourth coefficient16, and actual inward carry at cut7 equal to one.

Only original step, orbit, Canonical, columnSum, carry and Palindrome are
used. Full physical digit, pair and carry tables are retained. No claim
is made that either seed occurs in the orbit of196.
-/

namespace P196.Prefix10176.FourthSixteenControl

open Lychrel196 DecimalDigits

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rowValue (t : Fin 9) : Nat :=
  match t.val with
  | 0 => 3999947710
  | 1 => 4177447703
  | 2 => 7254895417
  | 3 => 14400879944
  | 4 => 59398680385
  | 5 => 117707369780
  | 6 => 205671077491
  | 7 => 400441253993
  | _ => 799793397997

def rowWidth (t : Fin 9) : Nat :=
  match t.val with
  | 0 => 10
  | 1 => 10
  | 2 => 10
  | 3 => 11
  | 4 => 11
  | 5 => 12
  | 6 => 12
  | 7 => 12
  | _ => 12

def digitList (t : Fin 9) : List Nat :=
  match t.val with
  | 0 => [0,1,7,7,4,9,9,9,9,3]
  | 1 => [3,0,7,7,4,4,7,7,1,4]
  | 2 => [7,1,4,5,9,8,4,5,2,7]
  | 3 => [4,4,9,9,7,8,0,0,4,4,1]
  | 4 => [5,8,3,0,8,6,8,9,3,9,5]
  | 5 => [0,8,7,9,6,3,7,0,7,7,1,1]
  | 6 => [1,9,4,7,7,0,1,7,6,5,0,2]
  | 7 => [3,9,9,3,5,2,1,4,4,0,0,4]
  | _ => [7,9,9,7,9,3,3,9,7,9,9,7]

def digits (t : Fin 9) (i : Nat) : Nat :=
  (digitList t).getD i 0

def pairList (t : Fin 9) : List Nat :=
  match t.val with
  | 0 => [3,10,16,16,13,13,16,16,10,3]
  | 1 => [7,1,14,14,8,8,14,14,1,7]
  | 2 => [14,3,9,9,17,17,9,9,3,14]
  | 3 => [5,8,13,9,7,16,7,9,13,8,5]
  | 4 => [10,17,6,9,16,12,16,9,6,17,10]
  | 5 => [1,9,14,16,6,10,10,6,16,14,9,1]
  | 6 => [3,9,9,13,14,1,1,14,13,9,9,3]
  | 7 => [7,9,9,7,9,3,3,9,7,9,9,7]
  | _ => [14,18,18,14,18,6,6,18,14,18,18,14]

def carryList (t : Fin 9) : List Nat :=
  match t.val with
  | 0 => [0,0,1,1,1,1,1,1,1,1,0]
  | 1 => [0,0,0,1,1,0,0,1,1,0,0]
  | 2 => [0,1,0,0,0,1,1,1,1,0,1]
  | 3 => [0,0,0,1,1,0,1,0,0,1,0,0]
  | 4 => [0,1,1,0,0,1,1,1,1,0,1,1]
  | 5 => [0,0,0,1,1,0,1,1,0,1,1,1,0]
  | 6 => [0,0,0,0,1,1,0,0,1,1,1,1,0]
  | 7 => [0,0,0,0,0,0,0,0,0,0,0,0,0]
  | _ => [0,1,1,1,1,1,0,0,1,1,1,1,1]

/-- The second control shares the numeric suffix from D onward. -/
private def commonIndex (t : Fin 11) : Fin 9 :=
  ⟨t.val - 2, by have ht := t.isLt; omega⟩

def earlierValue (t : Fin 11) : Nat :=
  match t.val with
  | 0 => 639964000
  | 1 => 640433936
  | 2 => 1279767982
  | _ => rowValue (commonIndex t)

def earlierWidth (t : Fin 11) : Nat :=
  match t.val with
  | 0 => 9
  | 1 => 9
  | _ => rowWidth (commonIndex t)

def earlierDigitList (t : Fin 11) : List Nat :=
  match t.val with
  | 0 => [0,0,0,4,6,9,9,3,6]
  | 1 => [6,3,9,3,3,4,0,4,6]
  | 2 => [2,8,9,7,6,7,9,7,2,1]
  | _ => digitList (commonIndex t)

def earlierPairList (t : Fin 11) : List Nat :=
  match t.val with
  | 0 => [6,3,9,13,12,13,9,3,6]
  | 1 => [12,7,9,7,6,7,9,7,12]
  | _ => pairList (commonIndex t)

def earlierCarryList (t : Fin 11) : List Nat :=
  match t.val with
  | 0 => [0,0,0,0,1,1,1,1,0,0]
  | 1 => [0,1,0,0,0,0,0,0,0,1]
  | _ => carryList (commonIndex t)

def earlierDigits (t : Fin 11) (i : Nat) : Nat :=
  (earlierDigitList t).getD i 0

private theorem first_literal_steps :
    step 3999947710 = 4177447703 ∧
      step 4177447703 = 7254895417 ∧
      step 7254895417 = 14400879944 ∧
      step 14400879944 = 59398680385 ∧
      step 59398680385 = 117707369780 ∧
      step 117707369780 = 205671077491 ∧
      step 205671077491 = 400441253993 ∧
      step 400441253993 = 799793397997 := by
  decide +kernel

private theorem first_orbit_rows : ∀ t : Fin 9,
  orbit 3999947710 t.val = rowValue t := by
  decide +kernel

private theorem first_finite_canonical : ∀ t : Fin 9,
    0 < rowWidth t ∧
      (∀ i : Fin (rowWidth t), digits t i.val ≤ 9) ∧
      0 < digits t (rowWidth t - 1) ∧
      value (digits t) (rowWidth t) = rowValue t := by
  decide +kernel

private theorem first_canonical_rows (t : Fin 9) :
    Canonical (rowValue t) (digits t) (rowWidth t) := by
  obtain ⟨hw, hd, hl, hv⟩ := first_finite_canonical t
  refine ⟨hw, ?_, hl, hv⟩
  intro i hi
  exact hd ⟨i, hi⟩

private theorem first_canonical_orbit_rows (t : Fin 9) :
    Canonical (orbit 3999947710 t.val) (digits t) (rowWidth t) := by
  rw [first_orbit_rows t]
  exact first_canonical_rows t

private theorem first_full_pair_rows : ∀ t : Fin 9,
  (List.range (rowWidth t)).map
    (fun i => columnSum (digits t) (rowWidth t) i) = pairList t := by
  decide +kernel

private theorem first_full_carry_rows : ∀ t : Fin 9,
  (List.range (rowWidth t + 1)).map
    (carry (columnSum (digits t) (rowWidth t))) = carryList t := by
  decide +kernel

private theorem first_actual_prefixes : columnSum (digits ⟨0, by decide⟩) 10 0 = 3 ∧
      columnSum (digits ⟨0, by decide⟩) 10 1 = 10 ∧
      columnSum (digits ⟨0, by decide⟩) 10 2 = 16 ∧
      columnSum (digits ⟨0, by decide⟩) 10 3 = 16 ∧
      columnSum (digits ⟨1, by decide⟩) 10 0 = 7 ∧
      columnSum (digits ⟨1, by decide⟩) 10 1 = 1 ∧
      columnSum (digits ⟨1, by decide⟩) 10 2 = 14 ∧
      columnSum (digits ⟨2, by decide⟩) 10 0 = 14 ∧
      columnSum (digits ⟨2, by decide⟩) 10 1 = 3 ∧
      columnSum (digits ⟨2, by decide⟩) 10 2 = 9 ∧
      columnSum (digits ⟨3, by decide⟩) 11 0 = 5 ∧
      columnSum (digits ⟨3, by decide⟩) 11 1 = 8 ∧
      columnSum (digits ⟨3, by decide⟩) 11 2 = 13 ∧
      columnSum (digits ⟨4, by decide⟩) 11 0 = 10 ∧
      columnSum (digits ⟨4, by decide⟩) 11 1 = 17 ∧
      columnSum (digits ⟨4, by decide⟩) 11 2 = 6 ∧
      carry (columnSum (digits ⟨0, by decide⟩) 10) (10 - 4) = 1 := by
  decide +kernel

private theorem first_actual_carry_clock : carry (columnSum (digits ⟨0, by decide⟩) 10) 10 = 0 ∧
      carry (columnSum (digits ⟨1, by decide⟩) 10) 10 = 0 ∧
      carry (columnSum (digits ⟨2, by decide⟩) 10) 10 = 1 ∧
      carry (columnSum (digits ⟨3, by decide⟩) 11) 11 = 0 ∧
      carry (columnSum (digits ⟨4, by decide⟩) 11) 11 = 1 ∧
      carry (columnSum (digits ⟨5, by decide⟩) 12) 12 = 0 ∧
      carry (columnSum (digits ⟨6, by decide⟩) 12) 12 = 0 ∧
      carry (columnSum (digits ⟨7, by decide⟩) 12) 12 = 0 := by
  decide +kernel

private theorem first_residues : ∀ t : Fin 9,
  orbit 3999947710 t.val % 11 = 0 ∧
    orbit 3999947710 t.val % 3 ≠ 0 := by
  decide +kernel

private theorem first_finite_nonpalindromes : ∀ t : Fin 8,
    ¬ Palindrome (orbit 3999947710 t.val) := by
  decide +kernel

private theorem first_first_hit : Palindrome (orbit 3999947710 8) ∧
  ∀ t : Nat, t < 8 → ¬ Palindrome (orbit 3999947710 t) := by
  refine ⟨by decide +kernel, ?_⟩
  intro t ht
  exact first_finite_nonpalindromes ⟨t, ht⟩

/-- Complete original ordinary control with its own exact residue conditions. -/
theorem complete_first_eight_control :
    (
      step 3999947710 = 4177447703 ∧
            step 4177447703 = 7254895417 ∧
            step 7254895417 = 14400879944 ∧
            step 14400879944 = 59398680385 ∧
            step 59398680385 = 117707369780 ∧
            step 117707369780 = 205671077491 ∧
            step 205671077491 = 400441253993 ∧
            step 400441253993 = 799793397997
    ) ∧
    (
      ∀ t : Fin 9,
        orbit 3999947710 t.val = rowValue t
    ) ∧
    (
      ∀ t : Fin 9,
        Canonical (orbit 3999947710 t.val) (digits t) (rowWidth t)
    ) ∧
    (
      ∀ t : Fin 9,
        (List.range (rowWidth t)).map
          (fun i => columnSum (digits t) (rowWidth t) i) = pairList t
    ) ∧
    (
      ∀ t : Fin 9,
        (List.range (rowWidth t + 1)).map
          (carry (columnSum (digits t) (rowWidth t))) = carryList t
    ) ∧
    (
      columnSum (digits ⟨0, by decide⟩) 10 0 = 3 ∧
            columnSum (digits ⟨0, by decide⟩) 10 1 = 10 ∧
            columnSum (digits ⟨0, by decide⟩) 10 2 = 16 ∧
            columnSum (digits ⟨0, by decide⟩) 10 3 = 16 ∧
            columnSum (digits ⟨1, by decide⟩) 10 0 = 7 ∧
            columnSum (digits ⟨1, by decide⟩) 10 1 = 1 ∧
            columnSum (digits ⟨1, by decide⟩) 10 2 = 14 ∧
            columnSum (digits ⟨2, by decide⟩) 10 0 = 14 ∧
            columnSum (digits ⟨2, by decide⟩) 10 1 = 3 ∧
            columnSum (digits ⟨2, by decide⟩) 10 2 = 9 ∧
            columnSum (digits ⟨3, by decide⟩) 11 0 = 5 ∧
            columnSum (digits ⟨3, by decide⟩) 11 1 = 8 ∧
            columnSum (digits ⟨3, by decide⟩) 11 2 = 13 ∧
            columnSum (digits ⟨4, by decide⟩) 11 0 = 10 ∧
            columnSum (digits ⟨4, by decide⟩) 11 1 = 17 ∧
            columnSum (digits ⟨4, by decide⟩) 11 2 = 6 ∧
            carry (columnSum (digits ⟨0, by decide⟩) 10) (10 - 4) = 1
    ) ∧
    (
      carry (columnSum (digits ⟨0, by decide⟩) 10) 10 = 0 ∧
            carry (columnSum (digits ⟨1, by decide⟩) 10) 10 = 0 ∧
            carry (columnSum (digits ⟨2, by decide⟩) 10) 10 = 1 ∧
            carry (columnSum (digits ⟨3, by decide⟩) 11) 11 = 0 ∧
            carry (columnSum (digits ⟨4, by decide⟩) 11) 11 = 1 ∧
            carry (columnSum (digits ⟨5, by decide⟩) 12) 12 = 0 ∧
            carry (columnSum (digits ⟨6, by decide⟩) 12) 12 = 0 ∧
            carry (columnSum (digits ⟨7, by decide⟩) 12) 12 = 0
    ) ∧
    (
      ∀ t : Fin 9,
        orbit 3999947710 t.val % 11 = 0 ∧
          orbit 3999947710 t.val % 3 ≠ 0
    ) ∧
    (
      Palindrome (orbit 3999947710 8) ∧
        ∀ t : Nat, t < 8 → ¬ Palindrome (orbit 3999947710 t)
    ) := by
  exact ⟨first_literal_steps,
    first_orbit_rows,
    first_canonical_orbit_rows,
    first_full_pair_rows,
    first_full_carry_rows,
    first_actual_prefixes,
    first_actual_carry_clock,
    first_residues,
    first_first_hit⟩

private theorem earlier_literal_steps :
    step 639964000 = 640433936 ∧
      step 640433936 = 1279767982 ∧
      step 1279767982 = 4177447703 ∧
      step 4177447703 = 7254895417 ∧
      step 7254895417 = 14400879944 ∧
      step 14400879944 = 59398680385 ∧
      step 59398680385 = 117707369780 ∧
      step 117707369780 = 205671077491 ∧
      step 205671077491 = 400441253993 ∧
      step 400441253993 = 799793397997 := by
  decide +kernel

private theorem earlier_orbit_rows : ∀ t : Fin 11,
  orbit 639964000 t.val = earlierValue t := by
  decide +kernel

private theorem earlier_finite_canonical : ∀ t : Fin 11,
    0 < earlierWidth t ∧
      (∀ i : Fin (earlierWidth t), earlierDigits t i.val ≤ 9) ∧
      0 < earlierDigits t (earlierWidth t - 1) ∧
      value (earlierDigits t) (earlierWidth t) = earlierValue t := by
  decide +kernel

private theorem earlier_canonical_rows (t : Fin 11) :
    Canonical (earlierValue t) (earlierDigits t) (earlierWidth t) := by
  obtain ⟨hw, hd, hl, hv⟩ := earlier_finite_canonical t
  refine ⟨hw, ?_, hl, hv⟩
  intro i hi
  exact hd ⟨i, hi⟩

private theorem earlier_canonical_orbit_rows (t : Fin 11) :
    Canonical (orbit 639964000 t.val) (earlierDigits t) (earlierWidth t) := by
  rw [earlier_orbit_rows t]
  exact earlier_canonical_rows t

private theorem earlier_full_pair_rows : ∀ t : Fin 11,
  (List.range (earlierWidth t)).map
    (fun i => columnSum (earlierDigits t) (earlierWidth t) i) = earlierPairList t := by
  decide +kernel

private theorem earlier_full_carry_rows : ∀ t : Fin 11,
  (List.range (earlierWidth t + 1)).map
    (carry (columnSum (earlierDigits t) (earlierWidth t))) = earlierCarryList t := by
  decide +kernel

private theorem earlier_actual_prefixes : columnSum (earlierDigits ⟨0, by decide⟩) 9 0 = 6 ∧
      columnSum (earlierDigits ⟨0, by decide⟩) 9 1 = 3 ∧
      columnSum (earlierDigits ⟨0, by decide⟩) 9 2 = 9 ∧
      columnSum (earlierDigits ⟨0, by decide⟩) 9 3 = 13 ∧
      columnSum (earlierDigits ⟨0, by decide⟩) 9 4 = 12 ∧
      columnSum (earlierDigits ⟨1, by decide⟩) 9 0 = 12 ∧
      columnSum (earlierDigits ⟨1, by decide⟩) 9 1 = 7 ∧
      columnSum (earlierDigits ⟨1, by decide⟩) 9 2 = 9 ∧
      columnSum (earlierDigits ⟨1, by decide⟩) 9 3 = 7 ∧
      columnSum (earlierDigits ⟨1, by decide⟩) 9 4 = 6 ∧
      columnSum (earlierDigits ⟨2, by decide⟩) 10 0 = 3 ∧
      columnSum (earlierDigits ⟨2, by decide⟩) 10 1 = 10 ∧
      columnSum (earlierDigits ⟨2, by decide⟩) 10 2 = 16 ∧
      columnSum (earlierDigits ⟨2, by decide⟩) 10 3 = 16 ∧
      columnSum (earlierDigits ⟨3, by decide⟩) 10 0 = 7 ∧
      columnSum (earlierDigits ⟨3, by decide⟩) 10 1 = 1 ∧
      columnSum (earlierDigits ⟨3, by decide⟩) 10 2 = 14 ∧
      columnSum (earlierDigits ⟨4, by decide⟩) 10 0 = 14 ∧
      columnSum (earlierDigits ⟨4, by decide⟩) 10 1 = 3 ∧
      columnSum (earlierDigits ⟨4, by decide⟩) 10 2 = 9 ∧
      columnSum (earlierDigits ⟨5, by decide⟩) 11 0 = 5 ∧
      columnSum (earlierDigits ⟨5, by decide⟩) 11 1 = 8 ∧
      columnSum (earlierDigits ⟨5, by decide⟩) 11 2 = 13 ∧
      columnSum (earlierDigits ⟨6, by decide⟩) 11 0 = 10 ∧
      columnSum (earlierDigits ⟨6, by decide⟩) 11 1 = 17 ∧
      columnSum (earlierDigits ⟨6, by decide⟩) 11 2 = 6 ∧
      carry (columnSum (earlierDigits ⟨2, by decide⟩) 10) (10 - 4) = 1 := by
  decide +kernel

private theorem earlier_actual_carry_clock : carry (columnSum (earlierDigits ⟨0, by decide⟩) 9) 9 = 0 ∧
      carry (columnSum (earlierDigits ⟨1, by decide⟩) 9) 9 = 1 ∧
      carry (columnSum (earlierDigits ⟨2, by decide⟩) 10) 10 = 0 ∧
      carry (columnSum (earlierDigits ⟨3, by decide⟩) 10) 10 = 0 ∧
      carry (columnSum (earlierDigits ⟨4, by decide⟩) 10) 10 = 1 ∧
      carry (columnSum (earlierDigits ⟨5, by decide⟩) 11) 11 = 0 ∧
      carry (columnSum (earlierDigits ⟨6, by decide⟩) 11) 11 = 1 ∧
      carry (columnSum (earlierDigits ⟨7, by decide⟩) 12) 12 = 0 ∧
      carry (columnSum (earlierDigits ⟨8, by decide⟩) 12) 12 = 0 ∧
      carry (columnSum (earlierDigits ⟨9, by decide⟩) 12) 12 = 0 := by
  decide +kernel

private theorem earlier_residues : ∀ t : Fin 11,
  orbit 639964000 t.val % 11 = (if t.val = 0 then 5 else if t.val = 1 then 10 else if t.val = 2 then 9 else 0) ∧
    orbit 639964000 t.val % 3 ≠ 0 := by
  decide +kernel

private theorem earlier_finite_nonpalindromes : ∀ t : Fin 10,
    ¬ Palindrome (orbit 639964000 t.val) := by
  decide +kernel

private theorem earlier_first_hit : Palindrome (orbit 639964000 10) ∧
  ∀ t : Nat, t < 10 → ¬ Palindrome (orbit 639964000 t) := by
  refine ⟨by decide +kernel, ?_⟩
  intro t ht
  exact earlier_finite_nonpalindromes ⟨t, ht⟩

/-- Complete original ordinary control with its own exact residue conditions. -/
theorem complete_predecessor_first_ten_control :
    (
      step 639964000 = 640433936 ∧
            step 640433936 = 1279767982 ∧
            step 1279767982 = 4177447703 ∧
            step 4177447703 = 7254895417 ∧
            step 7254895417 = 14400879944 ∧
            step 14400879944 = 59398680385 ∧
            step 59398680385 = 117707369780 ∧
            step 117707369780 = 205671077491 ∧
            step 205671077491 = 400441253993 ∧
            step 400441253993 = 799793397997
    ) ∧
    (
      ∀ t : Fin 11,
        orbit 639964000 t.val = earlierValue t
    ) ∧
    (
      ∀ t : Fin 11,
        Canonical (orbit 639964000 t.val) (earlierDigits t) (earlierWidth t)
    ) ∧
    (
      ∀ t : Fin 11,
        (List.range (earlierWidth t)).map
          (fun i => columnSum (earlierDigits t) (earlierWidth t) i) = earlierPairList t
    ) ∧
    (
      ∀ t : Fin 11,
        (List.range (earlierWidth t + 1)).map
          (carry (columnSum (earlierDigits t) (earlierWidth t))) = earlierCarryList t
    ) ∧
    (
      columnSum (earlierDigits ⟨0, by decide⟩) 9 0 = 6 ∧
            columnSum (earlierDigits ⟨0, by decide⟩) 9 1 = 3 ∧
            columnSum (earlierDigits ⟨0, by decide⟩) 9 2 = 9 ∧
            columnSum (earlierDigits ⟨0, by decide⟩) 9 3 = 13 ∧
            columnSum (earlierDigits ⟨0, by decide⟩) 9 4 = 12 ∧
            columnSum (earlierDigits ⟨1, by decide⟩) 9 0 = 12 ∧
            columnSum (earlierDigits ⟨1, by decide⟩) 9 1 = 7 ∧
            columnSum (earlierDigits ⟨1, by decide⟩) 9 2 = 9 ∧
            columnSum (earlierDigits ⟨1, by decide⟩) 9 3 = 7 ∧
            columnSum (earlierDigits ⟨1, by decide⟩) 9 4 = 6 ∧
            columnSum (earlierDigits ⟨2, by decide⟩) 10 0 = 3 ∧
            columnSum (earlierDigits ⟨2, by decide⟩) 10 1 = 10 ∧
            columnSum (earlierDigits ⟨2, by decide⟩) 10 2 = 16 ∧
            columnSum (earlierDigits ⟨2, by decide⟩) 10 3 = 16 ∧
            columnSum (earlierDigits ⟨3, by decide⟩) 10 0 = 7 ∧
            columnSum (earlierDigits ⟨3, by decide⟩) 10 1 = 1 ∧
            columnSum (earlierDigits ⟨3, by decide⟩) 10 2 = 14 ∧
            columnSum (earlierDigits ⟨4, by decide⟩) 10 0 = 14 ∧
            columnSum (earlierDigits ⟨4, by decide⟩) 10 1 = 3 ∧
            columnSum (earlierDigits ⟨4, by decide⟩) 10 2 = 9 ∧
            columnSum (earlierDigits ⟨5, by decide⟩) 11 0 = 5 ∧
            columnSum (earlierDigits ⟨5, by decide⟩) 11 1 = 8 ∧
            columnSum (earlierDigits ⟨5, by decide⟩) 11 2 = 13 ∧
            columnSum (earlierDigits ⟨6, by decide⟩) 11 0 = 10 ∧
            columnSum (earlierDigits ⟨6, by decide⟩) 11 1 = 17 ∧
            columnSum (earlierDigits ⟨6, by decide⟩) 11 2 = 6 ∧
            carry (columnSum (earlierDigits ⟨2, by decide⟩) 10) (10 - 4) = 1
    ) ∧
    (
      carry (columnSum (earlierDigits ⟨0, by decide⟩) 9) 9 = 0 ∧
            carry (columnSum (earlierDigits ⟨1, by decide⟩) 9) 9 = 1 ∧
            carry (columnSum (earlierDigits ⟨2, by decide⟩) 10) 10 = 0 ∧
            carry (columnSum (earlierDigits ⟨3, by decide⟩) 10) 10 = 0 ∧
            carry (columnSum (earlierDigits ⟨4, by decide⟩) 10) 10 = 1 ∧
            carry (columnSum (earlierDigits ⟨5, by decide⟩) 11) 11 = 0 ∧
            carry (columnSum (earlierDigits ⟨6, by decide⟩) 11) 11 = 1 ∧
            carry (columnSum (earlierDigits ⟨7, by decide⟩) 12) 12 = 0 ∧
            carry (columnSum (earlierDigits ⟨8, by decide⟩) 12) 12 = 0 ∧
            carry (columnSum (earlierDigits ⟨9, by decide⟩) 12) 12 = 0
    ) ∧
    (
      ∀ t : Fin 11,
        orbit 639964000 t.val % 11 = (if t.val = 0 then 5 else if t.val = 1 then 10 else if t.val = 2 then 9 else 0) ∧
          orbit 639964000 t.val % 3 ≠ 0
    ) ∧
    (
      Palindrome (orbit 639964000 10) ∧
        ∀ t : Nat, t < 10 → ¬ Palindrome (orbit 639964000 t)
    ) := by
  exact ⟨earlier_literal_steps,
    earlier_orbit_rows,
    earlier_canonical_orbit_rows,
    earlier_full_pair_rows,
    earlier_full_carry_rows,
    earlier_actual_prefixes,
    earlier_actual_carry_clock,
    earlier_residues,
    earlier_first_hit⟩

def fourAncestorValue (t : Fin 13) : Nat :=
  match t.val with
  | 0 => 1997890510
  | 1 => 2148878501
  | 2 => 3207666913
  | 3 => 6404333936
  | 4 => 12797667982
  | 5 => 41774347703
  | 6 => 72548695417
  | 7 => 144008379944
  | 8 => 593982180385
  | 9 => 1177063469780
  | 10 => 2056707077491
  | 11 => 4004414153993
  | _ => 7997928297997

def fourAncestorWidth (t : Fin 13) : Nat :=
  match t.val with
  | 0 => 10
  | 1 => 10
  | 2 => 10
  | 3 => 10
  | 4 => 11
  | 5 => 11
  | 6 => 11
  | 7 => 12
  | 8 => 12
  | 9 => 13
  | 10 => 13
  | 11 => 13
  | _ => 13

def fourAncestorDigitList (t : Fin 13) : List Nat :=
  match t.val with
  | 0 => [0,1,5,0,9,8,7,9,9,1]
  | 1 => [1,0,5,8,7,8,8,4,1,2]
  | 2 => [3,1,9,6,6,6,7,0,2,3]
  | 3 => [6,3,9,3,3,3,4,0,4,6]
  | 4 => [2,8,9,7,6,6,7,9,7,2,1]
  | 5 => [3,0,7,7,4,3,4,7,7,1,4]
  | 6 => [7,1,4,5,9,6,8,4,5,2,7]
  | 7 => [4,4,9,9,7,3,8,0,0,4,4,1]
  | 8 => [5,8,3,0,8,1,2,8,9,3,9,5]
  | 9 => [0,8,7,9,6,4,3,6,0,7,7,1,1]
  | 10 => [1,9,4,7,7,0,7,0,7,6,5,0,2]
  | 11 => [3,9,9,3,5,1,4,1,4,4,0,0,4]
  | _ => [7,9,9,7,9,2,8,2,9,7,9,9,7]

def fourAncestorDigits (t : Fin 13) (i : Nat) : Nat :=
  (fourAncestorDigitList t).getD i 0

def fourAncestorPairList (t : Fin 13) : List Nat :=
  match t.val with
  | 0 => [1,10,14,7,17,17,7,14,10,1]
  | 1 => [3,1,9,16,15,15,16,9,1,3]
  | 2 => [6,3,9,13,12,12,13,9,3,6]
  | 3 => [12,7,9,7,6,6,7,9,7,12]
  | 4 => [3,10,16,16,13,12,13,16,16,10,3]
  | 5 => [7,1,14,14,8,6,8,14,14,1,7]
  | 6 => [14,3,9,9,17,12,17,9,9,3,14]
  | 7 => [5,8,13,9,7,11,11,7,9,13,8,5]
  | 8 => [10,17,6,9,16,3,3,16,9,6,17,10]
  | 9 => [1,9,14,16,6,10,6,10,6,16,14,9,1]
  | 10 => [3,9,9,13,14,0,14,0,14,13,9,9,3]
  | 11 => [7,9,9,7,9,2,8,2,9,7,9,9,7]
  | _ => [14,18,18,14,18,4,16,4,18,14,18,18,14]

def fourAncestorCarryList (t : Fin 13) : List Nat :=
  match t.val with
  | 0 => [0,0,1,1,0,1,1,0,1,1,0]
  | 1 => [0,0,0,0,1,1,1,1,1,0,0]
  | 2 => [0,0,0,0,1,1,1,1,1,0,0]
  | 3 => [0,1,0,0,0,0,0,0,0,0,1]
  | 4 => [0,0,1,1,1,1,1,1,1,1,1,0]
  | 5 => [0,0,0,1,1,0,0,0,1,1,0,0]
  | 6 => [0,1,0,0,0,1,1,1,1,1,0,1]
  | 7 => [0,0,0,1,1,0,1,1,0,0,1,0,0]
  | 8 => [0,1,1,0,0,1,0,0,1,1,0,1,1]
  | 9 => [0,0,0,1,1,0,1,0,1,0,1,1,1,0]
  | 10 => [0,0,0,0,1,1,0,1,0,1,1,1,1,0]
  | 11 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | _ => [0,1,1,1,1,1,0,1,0,1,1,1,1,1]

private theorem fourAncestor_literal_steps :
    step 1997890510 = 2148878501 ∧
      step 2148878501 = 3207666913 ∧
      step 3207666913 = 6404333936 ∧
      step 6404333936 = 12797667982 ∧
      step 12797667982 = 41774347703 ∧
      step 41774347703 = 72548695417 ∧
      step 72548695417 = 144008379944 ∧
      step 144008379944 = 593982180385 ∧
      step 593982180385 = 1177063469780 ∧
      step 1177063469780 = 2056707077491 ∧
      step 2056707077491 = 4004414153993 ∧
      step 4004414153993 = 7997928297997 := by
  decide +kernel

private theorem fourAncestor_orbit_rows : ∀ t : Fin 13,
  orbit 1997890510 t.val = fourAncestorValue t := by
  decide +kernel

private theorem fourAncestor_finite_canonical : ∀ t : Fin 13,
    0 < fourAncestorWidth t ∧
      (∀ i : Fin (fourAncestorWidth t), fourAncestorDigits t i.val ≤ 9) ∧
      0 < fourAncestorDigits t (fourAncestorWidth t - 1) ∧
      value (fourAncestorDigits t) (fourAncestorWidth t) = fourAncestorValue t := by
  decide +kernel

private theorem fourAncestor_canonical_rows (t : Fin 13) :
    Canonical (fourAncestorValue t) (fourAncestorDigits t) (fourAncestorWidth t) := by
  obtain ⟨hw, hd, hl, hv⟩ := fourAncestor_finite_canonical t
  refine ⟨hw, ?_, hl, hv⟩
  intro i hi
  exact hd ⟨i, hi⟩

private theorem fourAncestor_canonical_orbit_rows (t : Fin 13) :
    Canonical (orbit 1997890510 t.val) (fourAncestorDigits t) (fourAncestorWidth t) := by
  rw [fourAncestor_orbit_rows t]
  exact fourAncestor_canonical_rows t

private theorem fourAncestor_full_pair_rows : ∀ t : Fin 13,
  (List.range (fourAncestorWidth t)).map
    (fun i => columnSum (fourAncestorDigits t) (fourAncestorWidth t) i) = fourAncestorPairList t := by
  decide +kernel

private theorem fourAncestor_full_carry_rows : ∀ t : Fin 13,
  (List.range (fourAncestorWidth t + 1)).map
    (carry (columnSum (fourAncestorDigits t) (fourAncestorWidth t))) = fourAncestorCarryList t := by
  decide +kernel

private theorem fourAncestor_actual_prefixes : columnSum (fourAncestorDigits ⟨0, by decide⟩) 10 0 = 1 ∧
      columnSum (fourAncestorDigits ⟨0, by decide⟩) 10 1 = 10 ∧
      columnSum (fourAncestorDigits ⟨0, by decide⟩) 10 2 = 14 ∧
      columnSum (fourAncestorDigits ⟨0, by decide⟩) 10 3 = 7 ∧
      columnSum (fourAncestorDigits ⟨0, by decide⟩) 10 4 = 17 ∧
      columnSum (fourAncestorDigits ⟨1, by decide⟩) 10 0 = 3 ∧
      columnSum (fourAncestorDigits ⟨1, by decide⟩) 10 1 = 1 ∧
      columnSum (fourAncestorDigits ⟨1, by decide⟩) 10 2 = 9 ∧
      columnSum (fourAncestorDigits ⟨1, by decide⟩) 10 3 = 16 ∧
      columnSum (fourAncestorDigits ⟨1, by decide⟩) 10 4 = 15 ∧
      columnSum (fourAncestorDigits ⟨2, by decide⟩) 10 0 = 6 ∧
      columnSum (fourAncestorDigits ⟨2, by decide⟩) 10 1 = 3 ∧
      columnSum (fourAncestorDigits ⟨2, by decide⟩) 10 2 = 9 ∧
      columnSum (fourAncestorDigits ⟨2, by decide⟩) 10 3 = 13 ∧
      columnSum (fourAncestorDigits ⟨2, by decide⟩) 10 4 = 12 ∧
      columnSum (fourAncestorDigits ⟨3, by decide⟩) 10 0 = 12 ∧
      columnSum (fourAncestorDigits ⟨3, by decide⟩) 10 1 = 7 ∧
      columnSum (fourAncestorDigits ⟨3, by decide⟩) 10 2 = 9 ∧
      columnSum (fourAncestorDigits ⟨3, by decide⟩) 10 3 = 7 ∧
      columnSum (fourAncestorDigits ⟨3, by decide⟩) 10 4 = 6 ∧
      columnSum (fourAncestorDigits ⟨4, by decide⟩) 11 0 = 3 ∧
      columnSum (fourAncestorDigits ⟨4, by decide⟩) 11 1 = 10 ∧
      columnSum (fourAncestorDigits ⟨4, by decide⟩) 11 2 = 16 ∧
      columnSum (fourAncestorDigits ⟨4, by decide⟩) 11 3 = 16 ∧
      columnSum (fourAncestorDigits ⟨5, by decide⟩) 11 0 = 7 ∧
      columnSum (fourAncestorDigits ⟨5, by decide⟩) 11 1 = 1 ∧
      columnSum (fourAncestorDigits ⟨5, by decide⟩) 11 2 = 14 ∧
      columnSum (fourAncestorDigits ⟨6, by decide⟩) 11 0 = 14 ∧
      columnSum (fourAncestorDigits ⟨6, by decide⟩) 11 1 = 3 ∧
      columnSum (fourAncestorDigits ⟨6, by decide⟩) 11 2 = 9 ∧
      columnSum (fourAncestorDigits ⟨7, by decide⟩) 12 0 = 5 ∧
      columnSum (fourAncestorDigits ⟨7, by decide⟩) 12 1 = 8 ∧
      columnSum (fourAncestorDigits ⟨7, by decide⟩) 12 2 = 13 ∧
      columnSum (fourAncestorDigits ⟨8, by decide⟩) 12 0 = 10 ∧
      columnSum (fourAncestorDigits ⟨8, by decide⟩) 12 1 = 17 ∧
      columnSum (fourAncestorDigits ⟨8, by decide⟩) 12 2 = 6 ∧
      carry (columnSum (fourAncestorDigits ⟨4, by decide⟩) 11) (11 - 4) = 1 := by
  decide +kernel

private theorem fourAncestor_actual_carry_clock : carry (columnSum (fourAncestorDigits ⟨0, by decide⟩) 10) 10 = 0 ∧
      carry (columnSum (fourAncestorDigits ⟨1, by decide⟩) 10) 10 = 0 ∧
      carry (columnSum (fourAncestorDigits ⟨2, by decide⟩) 10) 10 = 0 ∧
      carry (columnSum (fourAncestorDigits ⟨3, by decide⟩) 10) 10 = 1 ∧
      carry (columnSum (fourAncestorDigits ⟨4, by decide⟩) 11) 11 = 0 ∧
      carry (columnSum (fourAncestorDigits ⟨5, by decide⟩) 11) 11 = 0 ∧
      carry (columnSum (fourAncestorDigits ⟨6, by decide⟩) 11) 11 = 1 ∧
      carry (columnSum (fourAncestorDigits ⟨7, by decide⟩) 12) 12 = 0 ∧
      carry (columnSum (fourAncestorDigits ⟨8, by decide⟩) 12) 12 = 1 ∧
      carry (columnSum (fourAncestorDigits ⟨9, by decide⟩) 13) 13 = 0 ∧
      carry (columnSum (fourAncestorDigits ⟨10, by decide⟩) 13) 13 = 0 ∧
      carry (columnSum (fourAncestorDigits ⟨11, by decide⟩) 13) 13 = 0 := by
  decide +kernel

private theorem fourAncestor_residues : ∀ t : Fin 13,
  orbit 1997890510 t.val % 11 = 0 ∧
    orbit 1997890510 t.val % 3 ≠ 0 := by
  decide +kernel

private theorem fourAncestor_finite_nonpalindromes : ∀ t : Fin 12,
    ¬ Palindrome (orbit 1997890510 t.val) := by
  decide +kernel

private theorem fourAncestor_first_hit : Palindrome (orbit 1997890510 12) ∧
  ∀ t : Nat, t < 12 → ¬ Palindrome (orbit 1997890510 t) := by
  refine ⟨by decide +kernel, ?_⟩
  intro t ht
  exact fourAncestor_finite_nonpalindromes ⟨t, ht⟩

/-- Complete original ordinary control with its own exact residue conditions. -/
theorem complete_four_ancestor_first_twelve_control :
    (
      step 1997890510 = 2148878501 ∧
            step 2148878501 = 3207666913 ∧
            step 3207666913 = 6404333936 ∧
            step 6404333936 = 12797667982 ∧
            step 12797667982 = 41774347703 ∧
            step 41774347703 = 72548695417 ∧
            step 72548695417 = 144008379944 ∧
            step 144008379944 = 593982180385 ∧
            step 593982180385 = 1177063469780 ∧
            step 1177063469780 = 2056707077491 ∧
            step 2056707077491 = 4004414153993 ∧
            step 4004414153993 = 7997928297997
    ) ∧
    (
      ∀ t : Fin 13,
        orbit 1997890510 t.val = fourAncestorValue t
    ) ∧
    (
      ∀ t : Fin 13,
        Canonical (orbit 1997890510 t.val) (fourAncestorDigits t) (fourAncestorWidth t)
    ) ∧
    (
      ∀ t : Fin 13,
        (List.range (fourAncestorWidth t)).map
          (fun i => columnSum (fourAncestorDigits t) (fourAncestorWidth t) i) = fourAncestorPairList t
    ) ∧
    (
      ∀ t : Fin 13,
        (List.range (fourAncestorWidth t + 1)).map
          (carry (columnSum (fourAncestorDigits t) (fourAncestorWidth t))) = fourAncestorCarryList t
    ) ∧
    (
      columnSum (fourAncestorDigits ⟨0, by decide⟩) 10 0 = 1 ∧
            columnSum (fourAncestorDigits ⟨0, by decide⟩) 10 1 = 10 ∧
            columnSum (fourAncestorDigits ⟨0, by decide⟩) 10 2 = 14 ∧
            columnSum (fourAncestorDigits ⟨0, by decide⟩) 10 3 = 7 ∧
            columnSum (fourAncestorDigits ⟨0, by decide⟩) 10 4 = 17 ∧
            columnSum (fourAncestorDigits ⟨1, by decide⟩) 10 0 = 3 ∧
            columnSum (fourAncestorDigits ⟨1, by decide⟩) 10 1 = 1 ∧
            columnSum (fourAncestorDigits ⟨1, by decide⟩) 10 2 = 9 ∧
            columnSum (fourAncestorDigits ⟨1, by decide⟩) 10 3 = 16 ∧
            columnSum (fourAncestorDigits ⟨1, by decide⟩) 10 4 = 15 ∧
            columnSum (fourAncestorDigits ⟨2, by decide⟩) 10 0 = 6 ∧
            columnSum (fourAncestorDigits ⟨2, by decide⟩) 10 1 = 3 ∧
            columnSum (fourAncestorDigits ⟨2, by decide⟩) 10 2 = 9 ∧
            columnSum (fourAncestorDigits ⟨2, by decide⟩) 10 3 = 13 ∧
            columnSum (fourAncestorDigits ⟨2, by decide⟩) 10 4 = 12 ∧
            columnSum (fourAncestorDigits ⟨3, by decide⟩) 10 0 = 12 ∧
            columnSum (fourAncestorDigits ⟨3, by decide⟩) 10 1 = 7 ∧
            columnSum (fourAncestorDigits ⟨3, by decide⟩) 10 2 = 9 ∧
            columnSum (fourAncestorDigits ⟨3, by decide⟩) 10 3 = 7 ∧
            columnSum (fourAncestorDigits ⟨3, by decide⟩) 10 4 = 6 ∧
            columnSum (fourAncestorDigits ⟨4, by decide⟩) 11 0 = 3 ∧
            columnSum (fourAncestorDigits ⟨4, by decide⟩) 11 1 = 10 ∧
            columnSum (fourAncestorDigits ⟨4, by decide⟩) 11 2 = 16 ∧
            columnSum (fourAncestorDigits ⟨4, by decide⟩) 11 3 = 16 ∧
            columnSum (fourAncestorDigits ⟨5, by decide⟩) 11 0 = 7 ∧
            columnSum (fourAncestorDigits ⟨5, by decide⟩) 11 1 = 1 ∧
            columnSum (fourAncestorDigits ⟨5, by decide⟩) 11 2 = 14 ∧
            columnSum (fourAncestorDigits ⟨6, by decide⟩) 11 0 = 14 ∧
            columnSum (fourAncestorDigits ⟨6, by decide⟩) 11 1 = 3 ∧
            columnSum (fourAncestorDigits ⟨6, by decide⟩) 11 2 = 9 ∧
            columnSum (fourAncestorDigits ⟨7, by decide⟩) 12 0 = 5 ∧
            columnSum (fourAncestorDigits ⟨7, by decide⟩) 12 1 = 8 ∧
            columnSum (fourAncestorDigits ⟨7, by decide⟩) 12 2 = 13 ∧
            columnSum (fourAncestorDigits ⟨8, by decide⟩) 12 0 = 10 ∧
            columnSum (fourAncestorDigits ⟨8, by decide⟩) 12 1 = 17 ∧
            columnSum (fourAncestorDigits ⟨8, by decide⟩) 12 2 = 6 ∧
            carry (columnSum (fourAncestorDigits ⟨4, by decide⟩) 11) (11 - 4) = 1
    ) ∧
    (
      carry (columnSum (fourAncestorDigits ⟨0, by decide⟩) 10) 10 = 0 ∧
            carry (columnSum (fourAncestorDigits ⟨1, by decide⟩) 10) 10 = 0 ∧
            carry (columnSum (fourAncestorDigits ⟨2, by decide⟩) 10) 10 = 0 ∧
            carry (columnSum (fourAncestorDigits ⟨3, by decide⟩) 10) 10 = 1 ∧
            carry (columnSum (fourAncestorDigits ⟨4, by decide⟩) 11) 11 = 0 ∧
            carry (columnSum (fourAncestorDigits ⟨5, by decide⟩) 11) 11 = 0 ∧
            carry (columnSum (fourAncestorDigits ⟨6, by decide⟩) 11) 11 = 1 ∧
            carry (columnSum (fourAncestorDigits ⟨7, by decide⟩) 12) 12 = 0 ∧
            carry (columnSum (fourAncestorDigits ⟨8, by decide⟩) 12) 12 = 1 ∧
            carry (columnSum (fourAncestorDigits ⟨9, by decide⟩) 13) 13 = 0 ∧
            carry (columnSum (fourAncestorDigits ⟨10, by decide⟩) 13) 13 = 0 ∧
            carry (columnSum (fourAncestorDigits ⟨11, by decide⟩) 13) 13 = 0
    ) ∧
    (
      ∀ t : Fin 13,
        orbit 1997890510 t.val % 11 = 0 ∧
          orbit 1997890510 t.val % 3 ≠ 0
    ) ∧
    (
      Palindrome (orbit 1997890510 12) ∧
        ∀ t : Nat, t < 12 → ¬ Palindrome (orbit 1997890510 t)
    ) := by
  exact ⟨fourAncestor_literal_steps,
    fourAncestor_orbit_rows,
    fourAncestor_canonical_orbit_rows,
    fourAncestor_full_pair_rows,
    fourAncestor_full_carry_rows,
    fourAncestor_actual_prefixes,
    fourAncestor_actual_carry_clock,
    fourAncestor_residues,
    fourAncestor_first_hit⟩

/-- The supplied intermediate joint witness is checked privately only. -/
private theorem joint_first_ten_check :
    step 6399844000 = 6404333936 ∧
      Palindrome (orbit 6399844000 10) ∧
      (∀ t : Fin 10, ¬ Palindrome (orbit 6399844000 t.val)) ∧
      (∀ t : Fin 11, orbit 6399844000 t.val % 11 = 0 ∧
        orbit 6399844000 t.val % 3 ≠ 0) := by
  decide +kernel

#print axioms complete_first_eight_control
#print axioms complete_predecessor_first_ten_control
#print axioms complete_four_ancestor_first_twelve_control

end P196.Prefix10176.FourthSixteenControl
