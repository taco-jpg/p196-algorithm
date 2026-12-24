import P196.Prefix10176.FourthSixteenControl

/-!
SOURCE_ONLY_UNCOMPILED. The three complete expected propositions below
retain all original numeric rows, full canonical/pair/carry tables,
prefixes, clocks, first-hit conditions, and separate residue contracts.
These closed examples apply the exact imported endpoints without any
unused external binder. They introduce no independent mathematical proof.
-/

open Lychrel196 DecimalDigits
open P196.Prefix10176.FourthSixteenControl

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

example :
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
  exact P196.Prefix10176.FourthSixteenControl.complete_first_eight_control

#print axioms P196.Prefix10176.FourthSixteenControl.complete_first_eight_control

example :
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
  exact P196.Prefix10176.FourthSixteenControl.complete_predecessor_first_ten_control

#print axioms P196.Prefix10176.FourthSixteenControl.complete_predecessor_first_ten_control

example :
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
  exact P196.Prefix10176.FourthSixteenControl.complete_four_ancestor_first_twelve_control

#print axioms P196.Prefix10176.FourthSixteenControl.complete_four_ancestor_first_twelve_control

