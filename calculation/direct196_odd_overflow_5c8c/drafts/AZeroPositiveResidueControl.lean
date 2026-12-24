import P196.Direct196Overflow.ZeroGapAFirstHit

/-!
One fixed positive ordinary-integer control, with no orbit196 membership
claim. All six rows belong to the SAME orbit. Its five source rows are
nonpalindromic; the next row is its first palindrome. The actual carry
clock is 10101. The A0 paired prefixes coexist with an odd coefficient
in F and with nonzero residues modulo3/9 and zero residue modulo11.

This refutes an unrestricted local-history-plus-residue implication
forcing all coefficients of F even. It makes no assertion about late
reachability from196, and does not decide P196.
-/
namespace Direct196Overflow.AZeroPositiveResidueControl
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

def seed : Nat := 8555555580279720844444448

def rowNumber : Nat → Nat
  | 0 => seed
  | 1 => 17000000060559441700000006
  | 2 => 77000000775054947700000077
  | 3 => 154000001550000005400000154
  | 4 => 605000006050000060500000605
  | 5 => 1111000011110000111100001111
  | _ => 0

def rowWidth : Nat → Nat
  | 0 => 25
  | 1 => 26
  | 2 => 26
  | 3 => 27
  | 4 => 27
  | 5 => 28
  | _ => 0

/-- Quotient digits of the recorded number; ordinary_trace binds it to the orbit. -/
def rowDigits (t i : Nat) : Nat := rowNumber t / 10 ^ i % 10
def rowColumns (t : Nat) : Nat → Nat := columnSum (rowDigits t) (rowWidth t)

private theorem row_digits_bounded (t i : Nat) : rowDigits t i ≤ 9 := by
  unfold rowDigits
  omega

/-- All six supplied integers occur at their stated clocks in one ordinary orbit. -/
theorem ordinary_trace :
    0 < seed ∧ ∀ t : Fin 6, orbit seed t.val = rowNumber t.val := by
  decide +kernel

/-- Every width and digit row is canonical for that SAME ordinary orbit. -/
theorem canonical_rows (t : Fin 6) :
    Canonical (orbit seed t.val) (rowDigits t.val) (rowWidth t.val) := by
  rcases t with ⟨t,ht⟩
  have he := ordinary_trace.2 ⟨t,ht⟩
  change orbit seed t = rowNumber t at he
  change Canonical (orbit seed t) (rowDigits t) (rowWidth t)
  rw [he]
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact ⟨by decide +kernel, fun i _ => row_digits_bounded _ i,
      by decide +kernel, by decide +kernel⟩

/-- Complete actual paired-column maps and widths, with the exact carry clock10101. -/
theorem physical_history (t : Fin 5) :
    nextWidth (rowColumns t.val) (rowWidth t.val) = rowWidth (t.val + 1) ∧
    DecimalDigits.carry (rowColumns t.val) (rowWidth t.val) =
      ([1,0,1,0,1] : List Nat).getD t.val 0 ∧
    ∀ i, i < rowWidth (t.val + 1) →
      nextColumns (rowColumns t.val) (rowWidth t.val) i =
        rowColumns (t.val + 1) i := by
  have checked : ∀ u : Fin 5,
      nextWidth (rowColumns u.val) (rowWidth u.val) = rowWidth (u.val + 1) ∧
      DecimalDigits.carry (rowColumns u.val) (rowWidth u.val) =
        ([1,0,1,0,1] : List Nat).getD u.val 0 ∧
      ∀ i : Fin (rowWidth (u.val + 1)),
        nextColumns (rowColumns u.val) (rowWidth u.val) i.val =
          rowColumns (u.val + 1) i.val := by
    decide +kernel
  obtain ⟨hw,hc,hmap⟩ := checked t
  exact ⟨hw,hc,fun i hi => hmap ⟨i,hi⟩⟩

/-- Complete H, the long G/F prefixes, and the original A source/target at m5. -/
theorem paired_profiles :
    wordPrefix (rowColumns 0) 25 =
      [16,9,9,9,9,9,9,9,16,0,4,14,18,14,4,0,16,9,9,9,9,9,9,9,16] ∧
    wordPrefix (rowColumns 1) 8 = [7,7,0,0,0,0,0,0] ∧
    wordPrefix (rowColumns 2) 10 = [14,14,0,0,0,0,0,0,14,14] ∧
    wordPrefix (rowColumns 3) 10 = ZeroGapA.source 5 10 ∧
    wordPrefix (rowColumns 4) 10 = ZeroGapA.target 5 0 ∧
    rowColumns 2 10 = 9 := by
  decide +kernel

/-- The original AllEven predicate fails on the actual F row. -/
theorem f_not_all_even :
    ¬ PaperEvenProfiles.AllEven (rowColumns 2) 26 := by
  intro h
  obtain ⟨_,_,_,_,_,hodd⟩ := paired_profiles
  have he := h 10 (by decide +kernel)
  rw [hodd] at he
  have hn : (9 : Nat) % 2 ≠ 0 := by decide +kernel
  exact hn he

/-- Every ordinary row has the supplied mod9/mod3 phase and is divisible by11. -/
theorem residue_phase (t : Fin 6) :
    orbit seed t.val % 9 = ([5,1,2,4,8,7] : List Nat).getD t.val 0 ∧
    orbit seed t.val % 3 = ([2,1,2,1,2,1] : List Nat).getD t.val 0 ∧
    orbit seed t.val % 11 = 0 ∧
    orbit seed t.val % 9 ≠ 0 ∧ orbit seed t.val % 3 ≠ 0 := by
  rw [ordinary_trace.2 t]
  have checked : ∀ u : Fin 6,
      rowNumber u.val % 9 = ([5,1,2,4,8,7] : List Nat).getD u.val 0 ∧
      rowNumber u.val % 3 = ([2,1,2,1,2,1] : List Nat).getD u.val 0 ∧
      rowNumber u.val % 11 = 0 ∧
      rowNumber u.val % 9 ≠ 0 ∧ rowNumber u.val % 3 ≠ 0 := by
    decide +kernel
  exact checked t

/-- The five-source prefix is nonpalindromic and the time-five row is a palindrome. -/
theorem first_palindrome_at_five :
    (∀ t, t < 5 → ¬ Palindrome (orbit seed t)) ∧
    Palindrome (orbit seed 5) := by
  constructor
  · exact noPalindromeFor_sound 5 seed (by decide +kernel)
  · decide +kernel

#print axioms ordinary_trace
#print axioms canonical_rows
#print axioms physical_history
#print axioms paired_profiles
#print axioms f_not_all_even
#print axioms residue_phase
#print axioms first_palindrome_at_five
end Direct196Overflow.AZeroPositiveResidueControl
