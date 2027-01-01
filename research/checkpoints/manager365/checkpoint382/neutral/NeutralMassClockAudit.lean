import P196.Direct196Overflow.NeutralMassClock

open Lychrel196 DecimalDigits DecimalMass
open P196.Direct196Overflow.NeutralMassClock
set_option autoImplicit false
set_option Elab.async false

example (n p : Nat)
    (hMass : digitSum (orbit 196 (n + p)) % 9 =
      digitSum (orbit 196 n) % 9) :
    p % 6 = 0 := by
  exact P196.Direct196Overflow.NeutralMassClock.decimal196_mass_residue_clock n p hMass

example (n p K : Nat)
    (hMass : digitSum (orbit 196 (n + p)) =
      digitSum (orbit 196 n) + 9 * K) :
    p % 6 = 0 := by
  exact P196.Direct196Overflow.NeutralMassClock.decimal196_neutral_digit_mass_clock n p K hMass

example
    (d q : Nat → Nat) (L n p K : Nat)
    (hCanonical : Canonical 196 d L)
    (hColumns : ∀ i, i < L → columnSum d L i = q i)
    (hMass : wordSum (OverflowCarryNormalization.iterPairs q L (n + p)).2
        (OverflowCarryNormalization.iterPairs q L (n + p)).1 =
      wordSum (OverflowCarryNormalization.iterPairs q L n).2
        (OverflowCarryNormalization.iterPairs q L n).1 + 18 * K) :
    p % 6 = 0 := by
  exact P196.Direct196Overflow.NeutralMassClock.decimal196_neutral_column_mass_clock d q L n p K hCanonical hColumns hMass

example
    (d q : Nat → Nat) (L n K : Nat)
    (hCanonical : Canonical 196 d L)
    (hColumns : ∀ i, i < L → columnSum d L i = q i) :
    wordSum (OverflowCarryNormalization.iterPairs q L (n + 40)).2
        (OverflowCarryNormalization.iterPairs q L (n + 40)).1 ≠
      wordSum (OverflowCarryNormalization.iterPairs q L n).2
        (OverflowCarryNormalization.iterPairs q L n).1 + 18 * K := by
  exact P196.Direct196Overflow.NeutralMassClock.decimal196_forty_clock_neutral_columns_impossible d q L n K hCanonical hColumns

#print axioms P196.Direct196Overflow.NeutralMassClock.decimal196_mass_residue_clock
#print axioms P196.Direct196Overflow.NeutralMassClock.decimal196_neutral_digit_mass_clock
#print axioms P196.Direct196Overflow.NeutralMassClock.decimal196_neutral_column_mass_clock
#print axioms P196.Direct196Overflow.NeutralMassClock.decimal196_forty_clock_neutral_columns_impossible
