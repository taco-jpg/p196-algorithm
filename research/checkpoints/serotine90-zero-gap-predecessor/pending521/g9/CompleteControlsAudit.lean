import P196.Direct196Nongrowth.Earlier000NeutralFlatEscapes
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NeutralFlatEscapes
set_option autoImplicit false
set_option Elab.async false

example (k : Nat) (hk : k ≤ 2) :
    Admissible 10 (escapeU k) ∧ Admissible 10 (escapeV k) ∧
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
      ∀ i, i < 10 → columnSum d 10 i = escapeU k i) := by
  exact neutral_flat_three_escapes k hk

#print axioms neutral_flat_three_escapes
