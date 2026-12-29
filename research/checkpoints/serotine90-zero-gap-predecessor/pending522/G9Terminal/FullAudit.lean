import P196.Direct196Nongrowth.Earlier000NeutralFlatTerminalControls
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NeutralFlatEscapes
open P196.Direct196Nongrowth.Earlier000NeutralFlatTerminalControls
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example (k : Nat) (hk : k ≤ 2) :
    (Admissible 10 (escapeU k) ∧ Admissible 10 (escapeV k) ∧
    Admissible 10 (escapeR k) ∧ Admissible 10 (escapeG k) ∧
    (∀ i, i < 10 →
      nextColumns (escapeU k) 10 i = escapeV k i ∧
      nextColumns (escapeV k) 10 i = escapeR k i ∧
      nextColumns (escapeR k) 10 i = escapeG k i) ∧
    (carry (escapeU k) 10 = 0 ∧ carry (escapeV k) 10 = 0 ∧
      carry (escapeR k) 10 = 0 ∧ carry (escapeG k) 10 = 1 ∧
      escapeU k 0 = 1 ∧ escapeU k 1 = 6 ∧ escapeU k 2 = 4 ∧
      escapeU k 3 = 12 + k ∧ escapeG k 0 = 10 ∧
      escapeG k 1 = 9 ∧ escapeG k 2 = 9 ∧ escapeG k 3 = 9 ∧
      carry (escapeU k) 3 = 0 ∧ carry (escapeV k) 3 = 1 ∧
      carry (escapeR k) 3 = 0 ∧ carry (escapeU k) 7 = 1 ∧
      carry (escapeV k) 7 = 0 ∧ carry (escapeR k) 7 = 1 ∧
      carry (escapeU k) 4 = 1 ∧
      (k = 0 → carry (escapeV k) 4 = 0 ∧ carry (escapeR k) 4 = 0 ∧
        carry (escapeU k) 6 = 0 ∧ carry (escapeV k) 6 = 0 ∧
        carry (escapeR k) 6 = 1) ∧
      (k = 1 → carry (escapeV k) 4 = 0 ∧ carry (escapeR k) 4 = 1 ∧
        carry (escapeU k) 6 = 0 ∧ carry (escapeV k) 6 = 1 ∧
        carry (escapeR k) 6 = 1) ∧
      (k = 2 → carry (escapeV k) 4 = 1 ∧ carry (escapeR k) 4 = 0 ∧
        carry (escapeU k) 6 = 1 ∧ carry (escapeV k) 6 = 0 ∧
        carry (escapeR k) 6 = 1)) ∧
    (∃ n d, 0 < n ∧ Canonical n d 10 ∧
      ∀ i, i < 10 → columnSum d 10 i = escapeU k i)) ∧
    Admissible 11 (escapeE k) ∧ Admissible 11 (escapeB k) ∧
    Admissible 11 (escapeD k) ∧
    (∀ i, i < 11 →
      nextColumns (escapeG k) 10 i = escapeE k i ∧
      nextColumns (escapeE k) 11 i = escapeB k i ∧
      nextColumns (escapeB k) 11 i = escapeD k i) ∧
    (carry (escapeE k) 11 = 0 ∧ carry (escapeB k) 11 = 0 ∧
      carry (escapeD k) 11 = 0) ∧
    (nextWidth (escapeG k) 10 = 11 ∧ nextWidth (escapeE k) 11 = 11 ∧
      nextWidth (escapeB k) 11 = 11 ∧ nextWidth (escapeD k) 11 = 11) ∧ escapeD k 0 = 4 := by
  exact neutral_flat_terminal_profiles k hk

example (k : Nat) (hk : k ≤ 2) :
    (∀ i, i < 11 → escapeD k i ≤ 9) ↔ k = 0 := by
  exact neutral_flat_terminal_all_low_iff k hk

example (n k : Nat) (d : Nat → Nat) (hk : k ≤ 2)
    (hcan : Canonical n d 10)
    (hColumns : ∀ i, i < 10 → columnSum d 10 i = escapeG k i)
    (hpal : Palindrome (orbit n 4)) :
    k = 0 ∧ Palindrome (orbit n 2) := by
  exact canonical_terminal_escape_earlier_palindrome n k d hk hcan hColumns hpal

#print axioms P196.Direct196Nongrowth.Earlier000NeutralFlatTerminalControls.neutral_flat_terminal_profiles
#print axioms P196.Direct196Nongrowth.Earlier000NeutralFlatTerminalControls.neutral_flat_terminal_all_low_iff
#print axioms P196.Direct196Nongrowth.Earlier000NeutralFlatTerminalControls.canonical_terminal_escape_earlier_palindrome

