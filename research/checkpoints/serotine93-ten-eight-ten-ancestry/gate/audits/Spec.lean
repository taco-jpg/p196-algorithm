import P196.Serotine59.Leaf99013.Spec

/-!
Source-only intended-type audit. Compile only after the corresponding
new modules pass their own strict compile and same-object replay.
This file introduces no axiom and no assumed witness.
-/
namespace P196.Serotine59.Leaf99013.IntendedTypes

open Lychrel196 DecimalDigits
open P196.Serotine59.Leaf99013

set_option autoImplicit false
set_option Elab.async false

/-- Full expansion checks both directions, including all ten canonical
rows, seed residues, every cut, both prefix tuples, and first-hit timing. -/
example (seed : Nat) (digits : Nat → Nat → Nat) (width : Nat → Nat) :
    Contract seed digits width ↔
      (0 < seed ∧ seed % 11 = 0 ∧ seed % 3 ≠ 0 ∧
       (∀ j, j < 10 → Canonical (orbit seed j) (digits j) (width j)) ∧
       7 ≤ width 2 ∧
       (columnSum (digits 2) (width 2) 0 = 9 ∧
        columnSum (digits 2) (width 2) 1 = 9 ∧
        columnSum (digits 2) (width 2) 2 = 0 ∧
        columnSum (digits 2) (width 2) 3 = 13) ∧
       carry (columnSum (digits 2) (width 2)) (width 2 - 3) = 1 ∧
       carry (columnSum (digits 2) (width 2)) (width 2 - 4) = 0 ∧
       columnSum (digits 3) (width 3) 2 = 1 ∧
       columnSum (digits 3) (width 3) 3 = 6 ∧
       carry (columnSum (digits 3) (width 3)) (width 3 - 3) = 0 ∧
       columnSum (digits 4) (width 4) 3 = 7 ∧
       carry (columnSum (digits 4) (width 4)) (width 4 - 3) = 0 ∧
       (carry (columnSum (digits 2) (width 2)) (width 2) = 0 ∧
        carry (columnSum (digits 3) (width 3)) (width 3) = 1 ∧
        carry (columnSum (digits 4) (width 4)) (width 4) = 1 ∧
        carry (columnSum (digits 5) (width 5)) (width 5) = 1 ∧
        carry (columnSum (digits 6) (width 6)) (width 6) = 0 ∧
        carry (columnSum (digits 7) (width 7)) (width 7) = 0 ∧
        carry (columnSum (digits 8) (width 8)) (width 8) = 0) ∧
       (width 3 = width 2 ∧ width 4 = width 2 + 1 ∧ width 5 = width 2 + 2) ∧
       (columnSum (digits 5) (width 5) 0 = 10 ∧
        columnSum (digits 5) (width 5) 1 = 8 ∧
        columnSum (digits 5) (width 5) 2 = 10 ∧
        columnSum (digits 5) (width 5) 3 = 8) ∧
       Palindrome (orbit seed 9) ∧
       (∀ j, j < 9 → ¬ Palindrome (orbit seed j))) := by
  constructor
  · intro h
    exact ⟨h.positive, h.seed_mod11, h.seed_mod3, h.canonical_rows,
      h.source_width, h.source_prefix, h.source_cut3, h.source_cut4,
      h.middle_pair2, h.middle_pair3, h.middle_cut3,
      h.later_pair3, h.later_cut3, h.terminal_clock, h.widths,
      h.target_prefix, h.first_palindrome, h.earlier_nonpalindrome⟩
  · rintro ⟨hpos, h11, h3, hcan, hwidth, hsource, hcut3, hcut4,
      hR2, hR3, hRcut, hT3, hTcut, hclock, hwidths, htarget, hpal, hfirst⟩
    exact {
      positive := hpos
      seed_mod11 := h11
      seed_mod3 := h3
      canonical_rows := hcan
      source_width := hwidth
      source_prefix := hsource
      source_cut3 := hcut3
      source_cut4 := hcut4
      middle_pair2 := hR2
      middle_pair3 := hR3
      middle_cut3 := hRcut
      later_pair3 := hT3
      later_cut3 := hTcut
      terminal_clock := hclock
      widths := hwidths
      target_prefix := htarget
      first_palindrome := hpal
      earlier_nonpalindrome := hfirst
    }

example (seed : Nat) : Realizes seed ↔
    ∃ digits : Nat → Nat → Nat, ∃ width : Nat → Nat,
      Contract seed digits width := Iff.rfl

example : HasWitness ↔
    ∃ seed : Nat, ∃ digits : Nat → Nat → Nat, ∃ width : Nat → Nat,
      Contract seed digits width := Iff.rfl

example : Excluded ↔
    ∀ seed : Nat, ¬ (∃ digits : Nat → Nat → Nat, ∃ width : Nat → Nat,
      Contract seed digits width) := Iff.rfl

end P196.Serotine59.Leaf99013.IntendedTypes
