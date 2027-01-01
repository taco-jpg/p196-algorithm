import P196.Direct196Overflow.MaskPopulation

/-! SOURCE_ONLY_UNCOMPILED.
The actual196 orbit can return to the same mass residue only after a
multiple of six clocks. The neutral-mass premise is explicit; no arbitrary
affine-tail parity theorem is strengthened without that premise.
-/

namespace P196.Direct196Overflow.NeutralMassClock

open Lychrel196 DecimalDigits DecimalMass
open P196.Direct196Overflow.Population (phase orbit_mass_phase)

set_option autoImplicit false
set_option Elab.async false

theorem decimal196_mass_residue_clock (n p : Nat)
    (hMass : digitSum (orbit 196 (n + p)) % 9 =
      digitSum (orbit 196 n) % 9) :
    p % 6 = 0 := by
  rw [orbit_mass_phase (n + p), orbit_mass_phase n] at hMass
  unfold phase at hMass
  repeat' first | split at hMass | omega

theorem decimal196_neutral_digit_mass_clock (n p K : Nat)
    (hMass : digitSum (orbit 196 (n + p)) =
      digitSum (orbit 196 n) + 9 * K) :
    p % 6 = 0 := by
  apply decimal196_mass_residue_clock n p
  rw [hMass]
  omega

theorem decimal196_neutral_column_mass_clock
    (d q : Nat → Nat) (L n p K : Nat)
    (hCanonical : Canonical 196 d L)
    (hColumns : ∀ i, i < L → columnSum d L i = q i)
    (hMass : wordSum (OverflowCarryNormalization.iterPairs q L (n + p)).2
        (OverflowCarryNormalization.iterPairs q L (n + p)).1 =
      wordSum (OverflowCarryNormalization.iterPairs q L n).2
        (OverflowCarryNormalization.iterPairs q L n).1 + 18 * K) :
    p % 6 = 0 := by
  have first := DecimalUnboundedMass.iterPairs_wordSum
    196 d q L n hCanonical hColumns
  have last := DecimalUnboundedMass.iterPairs_wordSum
    196 d q L (n + p) hCanonical hColumns
  rw [first, last] at hMass
  apply decimal196_neutral_digit_mass_clock n p K
  omega

theorem decimal196_forty_clock_neutral_columns_impossible
    (d q : Nat → Nat) (L n K : Nat)
    (hCanonical : Canonical 196 d L)
    (hColumns : ∀ i, i < L → columnSum d L i = q i) :
    wordSum (OverflowCarryNormalization.iterPairs q L (n + 40)).2
        (OverflowCarryNormalization.iterPairs q L (n + 40)).1 ≠
      wordSum (OverflowCarryNormalization.iterPairs q L n).2
        (OverflowCarryNormalization.iterPairs q L n).1 + 18 * K := by
  intro hMass
  have hClock := decimal196_neutral_column_mass_clock
    d q L n 40 K hCanonical hColumns hMass
  omega

#print axioms decimal196_mass_residue_clock
#print axioms decimal196_neutral_digit_mass_clock
#print axioms decimal196_neutral_column_mass_clock
#print axioms decimal196_forty_clock_neutral_columns_impossible

end P196.Direct196Overflow.NeutralMassClock
