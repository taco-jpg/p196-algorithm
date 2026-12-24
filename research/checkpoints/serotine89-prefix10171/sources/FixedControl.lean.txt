import P196.Foundations.LychrelDigitSums

/-!
One supplied complete ordinary decimal control for the prefix (10,17,1).
The starting pairword was proposed by Serotine researcher94. This module
retains a single canonical ordinary seed, its two actual successors, and
every physical digit-pair coefficient and carry in the displayed rows.
No occurrence in the orbit of 196 or earlier ancestry is asserted.
-/
namespace P196.Prefix10171.FixedControl

open Lychrel196 DecimalDigits

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def rowValue (t : Fin 3) : Nat :=
  match t.val with
  | 0 => 9372005
  | 1 => 14374744
  | _ => 59122085

def rowWidth (t : Fin 3) : Nat :=
  if t.val = 0 then 7 else 8

def digitList (t : Fin 3) : List Nat :=
  match t.val with
  | 0 => [5,0,0,2,7,3,9]
  | 1 => [4,4,7,4,7,3,4,1]
  | _ => [5,8,0,2,2,1,9,5]

def digits (t : Fin 3) (i : Nat) : Nat :=
  (digitList t).getD i 0

def pairList (t : Fin 3) : List Nat :=
  match t.val with
  | 0 => [14,3,7,4,7,3,14]
  | 1 => [5,8,10,11,11,10,8,5]
  | _ => [10,17,1,4,4,1,17,10]

def carryList (t : Fin 3) : List Nat :=
  match t.val with
  | 0 => [0,1,0,0,0,0,0,1]
  | 1 => [0,0,0,1,1,1,1,0,0]
  | _ => [0,1,1,0,0,0,0,1,1]

/-- The two equalities use the original ordinary reverse-and-add function. -/
theorem literal_steps :
    step 9372005 = 14374744 ∧ step 14374744 = 59122085 := by
  decide +kernel

/-- All three displayed values lie on this one ordinary trajectory. -/
theorem orbit_rows : ∀ t : Fin 3,
    orbit 9372005 t.val = rowValue t := by
  decide +kernel

private theorem finite_canonical_rows : ∀ t : Fin 3,
    0 < rowWidth t ∧
      (∀ i : Fin (rowWidth t), digits t i.val ≤ 9) ∧
      0 < digits t (rowWidth t - 1) ∧
      value (digits t) (rowWidth t) = rowValue t := by
  decide +kernel

/-- Every physical position is bounded; the highest digit is nonzero. -/
theorem canonical_rows (t : Fin 3) :
    Canonical (rowValue t) (digits t) (rowWidth t) := by
  obtain ⟨hw, hd, hl, hv⟩ := finite_canonical_rows t
  refine ⟨hw, ?_, hl, hv⟩
  intro i hi
  exact hd ⟨i, hi⟩

/-- Full pairwords include both endpoints and every centre position. -/
theorem full_pair_rows : ∀ t : Fin 3,
    (List.range (rowWidth t)).map
      (fun i => columnSum (digits t) (rowWidth t) i) = pairList t := by
  decide +kernel

/-- Each list starts with the actual zero inlet and includes the actual
terminal carry. No independently chosen carries enter the control. -/
theorem full_carry_rows : ∀ t : Fin 3,
    (List.range (rowWidth t + 1)).map
      (carry (columnSum (digits t) (rowWidth t))) = carryList t := by
  decide +kernel

/-- The canonical representations are attached to the original iterates. -/
theorem canonical_orbit_rows (t : Fin 3) :
    Canonical (orbit 9372005 t.val) (digits t) (rowWidth t) := by
  rw [orbit_rows t]
  exact canonical_rows t

/-- The first two actual transitions grow once and then preserve width. -/
theorem actual_carry_clock :
    carry (columnSum (digits ⟨0, by decide⟩) 7) 7 = 1 ∧
      carry (columnSum (digits ⟨1, by decide⟩) 8) 8 = 0 := by
  decide +kernel

/-- The target prefix belongs to the actual two-step output. -/
theorem actual_target_prefix :
    Canonical (orbit 9372005 2) (digits ⟨2, by decide⟩) 8 ∧
      columnSum (digits ⟨2, by decide⟩) 8 0 = 10 ∧
      columnSum (digits ⟨2, by decide⟩) 8 1 = 17 ∧
      columnSum (digits ⟨2, by decide⟩) 8 2 = 1 := by
  refine ⟨canonical_orbit_rows ⟨2, by decide⟩, ?_, ?_, ?_⟩ <;>
    decide +kernel

/-- A genuine positive ordinary control refutes an unconditional two-step
exclusion of the pair prefix (10,17,1). It asserts no earlier predecessor. -/
theorem exists_two_step_prefix :
    ∃ n : Nat, ∃ d : Nat → Nat, ∃ L : Nat,
      0 < n ∧ 3 ≤ L ∧ Canonical (orbit n 2) d L ∧
      columnSum d L 0 = 10 ∧ columnSum d L 1 = 17 ∧
      columnSum d L 2 = 1 := by
  refine ⟨9372005, digits ⟨2, by decide⟩, 8,
    by decide, by decide, ?_⟩
  exact actual_target_prefix

/-- No displayed state is itself a palindrome. -/
theorem displayed_nonpalindromes : ∀ t : Fin 3,
    ¬ Palindrome (orbit 9372005 t.val) := by
  decide +kernel

#print axioms literal_steps
#print axioms orbit_rows
#print axioms canonical_rows
#print axioms full_pair_rows
#print axioms full_carry_rows
#print axioms canonical_orbit_rows
#print axioms actual_carry_clock
#print axioms actual_target_prefix
#print axioms exists_two_step_prefix
#print axioms displayed_nonpalindromes

end P196.Prefix10171.FixedControl
