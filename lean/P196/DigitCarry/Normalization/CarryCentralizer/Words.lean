import P196.DigitCarry.Normalization.CarryCentralizer.Classification
import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Base

/-! Exact all-length carry and digit complement, using the repository normalizer. -/
namespace P196.PaperCarryCentralizer

open Agent120.Neutral

private theorem binary_quotient {b p c : Nat} (hb : 2 ≤ b)
    (hp : p ≤ 2 * b - 2) (hc : c ≤ 1) : (p + c) / b ≤ 1 := by
  have h : (p + c) / b < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  exact Nat.le_of_lt_succ h

/-- The actual remainder and carry after complementing a single column. -/
theorem complement_column {b p c : Nat} (hb : 2 ≤ b)
    (hp : p ≤ 2 * b - 2) (hc : c ≤ 1) :
    ((2 * b - 2 - p + (1 - c)) % b,
      (2 * b - 2 - p + (1 - c)) / b) =
    (b - 1 - (p + c) % b, 1 - (p + c) / b) := by
  have he := (complement_intertwines hb).equation p hp c hc
  have hr : b - 1 - (p + c) % b < b := by omega
  have hb0 : 0 < b := by omega
  change 2 * b - 2 - p + (1 - c) =
    b - 1 - (p + c) % b + b * (1 - (p + c) / b) at he
  rw [he]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt hr, Nat.zero_add]

/-- Every digit and the final carry are complemented, at every word length. -/
theorem norm_complement {b : Nat} (hb : 2 ≤ b) (P : List Nat) (c : Nat)
    (hP : ∀ p ∈ P, p ≤ 2 * b - 2) (hc : c ≤ 1) :
    norm b (P.map (fun p => 2 * b - 2 - p)) (1 - c) =
      ((norm b P c).1.map (fun d => b - 1 - d), 1 - (norm b P c).2) := by
  induction P generalizing c with
  | nil => simp [norm]
  | cons p P ih =>
    have hp := hP p (by simp)
    have ht : ∀ q ∈ P, q ≤ 2 * b - 2 := by
      intro q hq; exact hP q (by simp [hq])
    have hcol := complement_column hb hp hc
    have hmod := congrArg Prod.fst hcol
    have hdiv := congrArg Prod.snd hcol
    dsimp at hmod hdiv
    simp only [List.map_cons, norm_cons, hmod, hdiv]
    rw [ih ((p + c) / b) ht (binary_quotient hb hp hc)]

/-- Flipping the source coefficients without flipping a physical zero port
cannot implement the nonidentity universal column symmetry. -/
theorem complement_requires_one_at_root {b : Nat} (hb : 2 ≤ b)
    {d k : Nat → Nat}
    (h : Intertwines b (fun p => 2 * b - 2 - p) d k) : k 0 = 1 := by
  rcases carry_cases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hid := (identity_of_carry_identity hb h h0 h1).2 0 (by omega)
    simp only [Nat.sub_zero] at hid
    omega
  · exact h0

end P196.PaperCarryCentralizer
