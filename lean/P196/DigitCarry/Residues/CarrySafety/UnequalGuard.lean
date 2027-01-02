import P196.DigitCarry.Residues.CarrySafety.Guarded

/-! Sharper residue criterion. Positivity at every clock, and C differs
from n mod 3 or 9 at every actual overflow, suffice. No seed is supplied. -/
namespace ResidueCarrySafety
open Lychrel196 DecimalDigits DecimalMass
def UnequalGuard (M n : Nat) : Prop :=
  ∃ d : Nat → Nat, ∃ L : Nat,
    Canonical n d L ∧
    0 < carryCount (columnSum d L) L ∧
    (carry (columnSum d L) L = 1 →
      carryCount (columnSum d L) L % M ≠ n % M)

/-- The original numeric step is nonpalindromic: flat palindromes have
zero real carries; growth palindromes obey 2 S = 11 C. -/
theorem unequalGuard_step_not_pal (M n : Nat)
    (hM : M = 3 ∨ M = 9)
    (hg : UnequalGuard M n) : ¬ Palindrome (step n) := by
  intro hp
  obtain ⟨d,L,hcan,hcnt,hg⟩ := hg
  rcases hcan with ⟨hL,hd,hlead,hv⟩
  have hpv : Palindrome (step (value d L)) := by simpa [hv] using hp
  have hc := carry_bounded (columnSum d L) L
    (columnSum_bounded d L hd) L (Nat.le_refl L)
  by_cases hz : carry (columnSum d L) L = 0
  · have hsmall := (step_palindrome_iff_no_overflow d L hL hd hlead hz).mp hpv
    have hzero := carryCount_zero_of_small d L hsmall
    omega
  · have h1 : carry (columnSum d L) L = 1 := by omega
    have hpat := (step_palindrome_iff_overflow d L hL hd hlead h1).mp hpv
    have hlocal := columns_eq_eleven_carry d L hd hpat.2
    have hsum : wordSum (columnSum d L) L =
        11 * carryCount (columnSum d L) L := by
      calc
        wordSum (columnSum d L) L =
            wordSum (fun i => 11 * carry (columnSum d L) (i+1)) L :=
          wordSum_congr _ _ L hlocal
        _ = 11 * carryCount (columnSum d L) L := wordSum_mul _ _ _
    have hs : 2 * digitSum n = 11 * carryCount (columnSum d L) L := by
      rw [← hv, digitSum_value d L hd, ← wordSum_columns]
      exact hsum
    have hmod := hg h1
    have hds := digitSum_residue9 n
    rcases hM with rfl | rfl <;> omega


theorem unequalGuard_orbit_implies_lychrel (M n : Nat)
    (hM : M = 3 ∨ M = 9) (hg : ∀ k, UnequalGuard M (orbit n k)) :
    IsLychrel (step n) := by
  intro k
  rw [orbit_from_step]
  exact unequalGuard_step_not_pal M _ hM (hg k)
#print axioms unequalGuard_step_not_pal
#print axioms unequalGuard_orbit_implies_lychrel
end ResidueCarrySafety
