import P196.Obstructions.ResidueFilters.FixedModulusSaturation.PalindromeDigits
import P196.Dynamics.Residues.ModularAutonomy.LeadingWitness

/-! Fixed-width decimal reversal used by the guarded X07 arithmetic bridge. -/

namespace X07GuardBridge

open DecimalDigits ExactLengthResidues DecimalQuantitativeMass

/-- Reverse exactly `m` decimal places, retaining padding before reflection. -/
def paddedReverse (m a : Nat) : Nat :=
  value (reflected (paddedDigits a) m) m

theorem ten_pow_mod9 (m : Nat) : 10 ^ m % 9 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => simp [Nat.pow_succ, Nat.mul_mod, ih]

/-- A fixed-width reflection has the same digit sum modulo nine. -/
theorem paddedReverse_mod9 (m a : Nat) (ha : a < 10 ^ m) :
    paddedReverse m a % 9 = a % 9 := by
  have h := congrArg (fun x => x % 9)
    (AstraModular.reflected_mod99 (paddedDigits a) m)
  rw [paddedDigits_value a m ha] at h
  simp only [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 99)] at h
  by_cases hm : m % 2 = 0
  · simpa [paddedReverse, hm, Nat.mul_mod] using h
  · simpa [paddedReverse, hm] using h

/-- Evaluation of `m` decimal digits lies below the next decimal power. -/
theorem value_lt_ten_pow (d : Nat → Nat) (m : Nat)
    (hd : ∀ i, i < m → d i ≤ 9) : value d m < 10 ^ m := by
  exact ModularAutonomy.value_lt_pow d m hd

theorem paddedReverse_lt (m a : Nat) : paddedReverse m a < 10 ^ m := by
  apply value_lt_ten_pow
  intro i _
  exact paddedDigits_bound a (m - 1 - i)

/-- The executable decimal length gives the canonical interval of a positive integer. -/
theorem decimalLength_bounds (q : Nat) (hq : 0 < q) :
    0 < decimalLength q ∧
      10 ^ (decimalLength q - 1) ≤ q ∧ q < 10 ^ decimalLength q := by
  obtain ⟨d, m, hc⟩ := canonical_exists q hq
  rw [decimalLength_of_canonical q d m hc]
  exact ⟨hc.1, ModularAutonomy.canonical_pow_bounds q d m hc⟩

/-- Charge two excludes the power-of-ten boundary of the canonical interval. -/
theorem decimalLength_strict_lower (q : Nat) (hq : 0 < q) (hc : q % 9 = 2) :
    10 ^ (decimalLength q - 1) < q := by
  have hb := (decimalLength_bounds q hq).2.1
  have hp := ten_pow_mod9 (decimalLength q - 1)
  by_cases he : 10 ^ (decimalLength q - 1) = q
  · rw [he, hc] at hp
    contradiction
  · omega

end X07GuardBridge
