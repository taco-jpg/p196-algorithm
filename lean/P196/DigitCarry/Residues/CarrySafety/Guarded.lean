import P196.Foundations.LychrelDigitSums

/-! Original numeric safety criterion for a nonzero residue class.
A positive real carry count is required on every step. At a true G
(overﬂow) clock the total carry count must vanish mod M, where M=3 or 9.
This conditional orbit criterion is not a witness of decimal Lychrel
existence; the necessary invariant is not instantiated here. -/
namespace ResidueCarrySafety
open Lychrel196 DecimalDigits DecimalMass

theorem digitSum_residue9 (n : Nat) : digitSum n % 9 = n % 9 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      simp [digitSum_zero]
    · rw [digitSum_mod_div]
      have hd := ih (n/10) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))
      have h := Nat.mod_add_div n 10
      omega

def Guarded (M n : Nat) : Prop :=
  ∃ d : Nat → Nat, ∃ L : Nat,
    Canonical n d L ∧
    0 < carryCount (columnSum d L) L ∧
    (carry (columnSum d L) L = 1 →
      carryCount (columnSum d L) L % M = 0)

/-- The original numeric step is nonpalindromic: flat palindromes have
zero real carries; growth palindromes obey 2 S = 11 C. -/
theorem guarded_step_not_pal (M n : Nat)
    (hM : M = 3 ∨ M = 9) (hr : n % M ≠ 0)
    (hg : Guarded M n) : ¬ Palindrome (step n) := by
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

theorem nonzero_residue_step (M n : Nat)
    (hM : M = 3 ∨ M = 9) (hr : n % M ≠ 0) :
    step n % M ≠ 0 := by
  have h := step_mod9 n
  rcases hM with rfl | rfl <;> omega

theorem nonzero_residue_orbit (M n : Nat)
    (hM : M = 3 ∨ M = 9) (hr : n % M ≠ 0) :
    ∀ k, orbit n k % M ≠ 0 := by
  intro k
  induction k with
  | zero => simpa [orbit] using hr
  | succ k ih =>
    exact nonzero_residue_step M _ hM ih

/-- An actual all-time guarded orbit would give a positive Lychrel
witness at its first output. No such guarded orbit is claimed. -/
theorem guarded_orbit_implies_lychrel (M n : Nat)
    (hM : M = 3 ∨ M = 9) (hr : n % M ≠ 0)
    (hg : ∀ k, Guarded M (orbit n k)) :
    IsLychrel (step n) := by
  intro k
  rw [orbit_from_step]
  exact guarded_step_not_pal M _ hM
    (nonzero_residue_orbit M n hM hr k) (hg k)

#print axioms digitSum_residue9
#print axioms guarded_step_not_pal
#print axioms nonzero_residue_step
#print axioms nonzero_residue_orbit
#print axioms guarded_orbit_implies_lychrel

end ResidueCarrySafety
