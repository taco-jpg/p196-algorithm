import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. No new theorem in this file is accepted yet.

Foundation-only adapters for the same original physical decimal history.
The accepted Foundation source is ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57.
This file does not reprove researcher94's necessary-prefix classification,
does not choose independent inverse words, and does not assert the final
branch1279 contradiction. Its proofs reuse the accepted carry/representation APIs.
-/

namespace P196.Prefix10171.Branch1279Transport

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false

/-- Equality is required only on physical target columns. -/
def PhysicalStep (q r : Nat → Nat) (W N : Nat) : Prop :=
  N = nextWidth q W ∧ ∀ i, i < N → r i = nextColumns q W i

/-- Attach the column transition to two representations of the SAME
ordinary source and its actual ordinary successor. -/
theorem physical_step_of_canonical
    (n : Nat) (d e : Nat → Nat) (W N : Nat)
    (hd : Canonical n d W) (he : Canonical (step n) e N) :
    PhysicalStep (columnSum d W) (columnSum e N) W N := by
  obtain ⟨f, hf, hrep⟩ := representation_next n d (columnSum d W) W hd
    (fun _ _ => rfl)
  have hw : N = nextWidth (columnSum d W) W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (step n) e N he).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (step n) f
        (nextWidth (columnSum d W) W) hf)
  subst N
  have hdigits := value_injective e f (nextWidth (columnSum d W) W)
    he.2.1 hf.2.1 (he.2.2.2.trans hf.2.2.2.symm)
  refine ⟨rfl, ?_⟩
  intro i hi
  have hcols : columnSum e (nextWidth (columnSum d W) W) i =
      columnSum f (nextWidth (columnSum d W) W) i := by
    simp only [columnSum, reflected]
    rw [hdigits i hi, hdigits (nextWidth (columnSum d W) W - 1 - i) (by omega)]
  exact hcols.trans (hrep i hi)

/-- A consecutive pair of canonical rows on one original orbit supplies
the exact physical transition without a separate ancestry assumption. -/
theorem physical_step_of_orbit
    (n t : Nat) (d e : Nat → Nat) (W N : Nat)
    (hd : Canonical (orbit n t) d W)
    (he : Canonical (orbit n (t + 1)) e N) :
    PhysicalStep (columnSum d W) (columnSum e N) W N := by
  exact physical_step_of_canonical (orbit n t) d e W N hd he

/-- Admissibility propagates through physical equality without identifying
irrelevant infinite tails. -/
theorem physical_step_admissible
    (q r : Nat → Nat) (W N : Nat)
    (ha : Admissible W q) (hs : PhysicalStep q r W N) :
    Admissible N r := by
  rcases hs with ⟨rfl, hrep⟩
  exact NormalizationBridge.admissible_congr _ _ _
    (NormalizationBridge.admissible_next q W ha)
    (fun i hi => (hrep i hi).symm)

/-- All carry variables below refer to the same recursively computed row. -/
structure LocalFacts (q : Nat → Nat) (W i : Nat) : Prop where
  coefficient_le : q i ≤ 18
  low_in_le : carry q i ≤ 1
  low_out_le : carry q (i + 1) ≤ 1
  high_in_le : carry q (W - 1 - i) ≤ 1
  high_out_le : carry q (W - i) ≤ 1
  low_eq : carry q (i + 1) = (q i + carry q i) / 10
  high_eq : carry q (W - i) = (q i + carry q (W - 1 - i)) / 10

theorem local_facts (q : Nat → Nat) (W i : Nat)
    (ha : Admissible W q) (hi : i < W) : LocalFacts q W i := by
  have hb := carry_bounded q W ha.2.2.1
  have ht := folded_carry_transition q W i hi ha.2.2.2.1
  exact {
    coefficient_le := ha.2.2.1 i hi
    low_in_le := hb i (by omega)
    low_out_le := hb (i + 1) (by omega)
    high_in_le := hb (W - 1 - i) (by omega)
    high_out_le := hb (W - i) (by omega)
    low_eq := ht.1
    high_eq := ht.2
  }

/-- Nongrowth reads the low and high inlet of the same input column. -/
theorem physical_nongrowth
    (q r : Nat → Nat) (W N i : Nat)
    (hs : PhysicalStep q r W N) (ha : Admissible W q)
    (hz : carry q W = 0) (hi : i < W) :
    r i = (q i + carry q i) % 10 +
      (q i + carry q (W - 1 - i)) % 10 := by
  have hw : N = W := hs.1.trans (by simp [nextWidth, hz])
  rw [hs.2 i (by omega)]
  exact folded_emission_no_overflow q W i hi ha.2.2.2.1 hz

/-- Growth shifts reflection by one physical column. Output i+1 pairs
the low digit from input i+1 with the high digit from input i. -/
theorem physical_growth_shifted
    (q r : Nat → Nat) (W N i : Nat)
    (hs : PhysicalStep q r W N) (ha : Admissible W q)
    (hg : carry q W = 1) (hi : i + 1 < W) :
    r (i + 1) = (q (i + 1) + carry q (i + 1)) % 10 +
      (q i + carry q (W - 1 - i)) % 10 := by
  have hw : N = W + 1 := hs.1.trans (by simp [nextWidth, hg])
  rw [hs.2 (i + 1) (by omega)]
  rw [folded_emission_overflow q W (i + 1) hi hg]
  rw [folded_delay_update q W i (by omega) ha.2.2.2.1]

/-- The fourth physical nongrowth output. No disjoint-end assumption. -/
theorem physical_fourth_nongrowth
    (q r : Nat → Nat) (W N : Nat)
    (hs : PhysicalStep q r W N) (ha : Admissible W q)
    (hz : carry q W = 0) (hW : 3 < W) :
    r 3 = (q 3 + carry q 3) % 10 +
      (q 3 + carry q (W - 4)) % 10 := by
  have hind : W - 1 - 3 = W - 4 := by omega
  simpa only [hind] using physical_nongrowth q r W N 3 hs ha hz hW

/-- The fourth physical growth output uses high carry at W-3, whereas
the fourth nongrowth output uses high carry at W-4. -/
theorem physical_fourth_growth
    (q r : Nat → Nat) (W N : Nat)
    (hs : PhysicalStep q r W N) (ha : Admissible W q)
    (hg : carry q W = 1) (hW : 3 < W) :
    r 3 = (q 3 + carry q 3) % 10 +
      (q 2 + carry q (W - 3)) % 10 := by
  have hind : W - 1 - 2 = W - 3 := by omega
  simpa only [hind] using physical_growth_shifted q r W N 2 hs ha hg hW

/-- Physical prefix (12,7,9) already rules out widths 3, 4, and 5:
reflection rules out 3/4, and the odd center parity rules out 5. -/
theorem prefix1279_width_at_least_six
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q) (hW : 3 ≤ W)
    (h0 : q 0 = 12) (h1 : q 1 = 7) (h2 : q 2 = 9) : 6 ≤ W := by
  by_cases hlarge : 6 ≤ W
  · exact hlarge
  · have hcases : W = 3 ∨ W = 4 ∨ W = 5 := by omega
    rcases hcases with h3 | h4 | h5
    · subst W
      have hs := ha.2.2.2.1 0 (by decide)
      have he : q 0 = q 2 := by simpa using hs
      omega
    · subst W
      have hs := ha.2.2.2.1 1 (by decide)
      have he : q 1 = q 2 := by simpa using hs
      omega
    · subst W
      have hp := ha.2.2.2.2 2 (by decide) (by decide)
      rw [h2] at hp
      omega

end P196.Prefix10171.Branch1279Transport
