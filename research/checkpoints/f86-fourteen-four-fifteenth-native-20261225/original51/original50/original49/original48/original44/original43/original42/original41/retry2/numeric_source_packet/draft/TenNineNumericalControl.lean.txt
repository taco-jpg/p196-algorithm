import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
An alternate numeric orbit realizes the complete local Ten/Nine branch
with three actual incoming edges, the outgoing 0001000 growth pattern,
divisibility by 11, nondivisibility by 3, and a terminal palindrome.
It is a control for the limits of local exclusion arguments.
It is not a claim about membership in the orbit of 196.
-/
namespace P196.Actual196NongrowthAdjacency.TenNineNumericalControl
open DecimalDigits Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def number : Nat → Nat
  | 0 => 49549860340090
  | 1 => 58554167234684
  | 2 => 107197443380269
  | 3 => 1069280788171970
  | 4 => 1860999659001571
  | 5 => 3612009228992252
  | 6 => 6135007457994415
  | 7 => 11280005004999731
  | 8 => 25079945055007942
  | 9 => 50050000110004994
  | 10 => 99990001210009999
  | _ => 0

def width : Nat → Nat
  | 0 => 14
  | 1 => 14
  | 2 => 15
  | 3 => 16
  | 4 => 16
  | 5 => 16
  | 6 => 16
  | 7 => 17
  | 8 => 17
  | 9 => 17
  | 10 => 17
  | _ => 0

def digit (i j : Nat) : Nat := number i / 10 ^ j % 10
def paired (i : Nat) : Nat → Nat := columnSum (digit i) (width i)
def growth (i : Nat) : Nat := if i = 1 ∨ i = 2 ∨ i = 6 then 1 else 0

private def canonicalTest (i : Nat) : Bool :=
  decide (0 < width i) &&
    (decide (0 < digit i (width i - 1)) &&
      decide (value (digit i) (width i) = number i))

private theorem canonicalTest_sound (i : Nat) (h : canonicalTest i = true) :
    Canonical (number i) (digit i) (width i) := by
  simp only [canonicalTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hL, hlead, hvalue⟩ := h
  refine ⟨hL, ?_, hlead, hvalue⟩
  intro j _hj
  have hmod := Nat.mod_lt (number i / 10 ^ j) (by decide : 0 < 10)
  change number i / 10 ^ j % 10 ≤ 9
  omega

private theorem checked_canonical :
    ∀ i : Fin 11, canonicalTest i.val = true := by decide

private theorem all_canonical :
    ∀ i : Fin 11, Canonical (number i.val) (digit i.val) (width i.val) := by
  intro i
  exact canonicalTest_sound i.val (checked_canonical i)

private theorem checked_steps :
    ∀ i : Fin 10, step (number i.val) = number (i.val + 1) := by decide

private theorem checked_carries :
    ∀ i : Fin 10, carry (paired i.val) (width i.val) = growth i.val := by decide

private theorem checked_widths :
    ∀ i : Fin 10, width (i.val + 1) = width i.val + growth i.val := by decide

private theorem checked_residues :
    ∀ i : Fin 11, number i.val % 11 = 0 ∧ number i.val % 3 ≠ 0 := by decide

private theorem checked_nonpalindromes :
    ∀ i : Fin 10, ¬ Palindrome (number i.val) := by decide

theorem full_numeric_control :
    number 0 = 49549860340090 ∧
    number 3 = 1069280788171970 ∧
    number 10 = 99990001210009999 ∧
    (∀ i : Fin 11, Canonical (number i.val) (digit i.val) (width i.val)) ∧
    (∀ i : Fin 10, step (number i.val) = number (i.val + 1)) ∧
    (∀ i : Fin 10, carry (paired i.val) (width i.val) = growth i.val) ∧
    (∀ i : Fin 10, width (i.val + 1) = width i.val + growth i.val) ∧
    (∀ i : Fin 11, number i.val % 11 = 0 ∧ number i.val % 3 ≠ 0) ∧
    (∀ i : Fin 10, ¬ Palindrome (number i.val)) ∧
    [paired 0 0, paired 0 1, paired 0 2, paired 0 3, paired 0 4, paired 0 5] = [4, 18, 5, 4, 13, 11] ∧
    [paired 1 0, paired 1 1, paired 1 2, paired 1 3, paired 1 4, paired 1 5] = [9, 16, 11, 9, 7, 3] ∧
    [paired 2 0, paired 2 1, paired 2 2, paired 2 3, paired 2 4, paired 2 5] = [10, 6, 9, 1, 17, 10] ∧
    [paired 3 0, paired 3 1, paired 3 2, paired 3 3, paired 3 4, paired 3 5, paired 3 6, paired 3 7] = [1, 7, 15, 10, 9, 9, 8, 15] ∧
    [paired 6 0, paired 6 1, paired 6 2, paired 6 3, paired 6 4, paired 6 5, paired 6 6] = [11, 2, 7, 9, 9, 9, 14] ∧
    orbit 49549860340090 3 = 1069280788171970 ∧
    orbit 1069280788171970 7 = 99990001210009999 ∧
    Palindrome (orbit 1069280788171970 7) := by
  refine ⟨rfl, rfl, rfl, all_canonical, checked_steps, checked_carries,
    checked_widths, checked_residues, checked_nonpalindromes, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide

#print axioms full_numeric_control
end P196.Actual196NongrowthAdjacency.TenNineNumericalControl
