import P196.Obstructions.ResidueFilters.FixedModulusSaturation.PalindromeDigits

/-!
The X07 scalar quotient map preserves divisibility by eleven for all iterates.
Reversal is the evaluation of exactly the requested number of ordinary decimal
digits, including zero padding, using the repository's existing digit semantics.
The application to a whole reverse-and-add orbit requires the X07 guard; after
an exit this scalar map need not describe that whole integer orbit.
-/

namespace X07QuotientMod11

open DecimalDigits ExactLengthResidues DecimalQuantitativeMass

/-- Reverse exactly `m` decimal places; padding zeroes are retained before reversal. -/
def paddedReverse (m a : Nat) : Nat :=
  value (reflected (paddedDigits a) m) m

/-- The guarded X07 quotient update, with its width supplied explicitly. -/
def widthStep (m q : Nat) : Nat :=
  q + 1 + paddedReverse m (10 ^ m - q)

theorem ten_pow_mod11 (m : Nat) :
    10 ^ m % 11 = if m % 2 = 0 then 1 else 10 := by
  have h := congrArg (fun x => x % 11) (AstraModular.ten_pow_mod99 m)
  by_cases he : m % 2 = 0 <;>
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99), he,
      ↓reduceIte, Nat.reduceMod] using h

/-- The existing arbitrary-width reflection theorem applied to padded digits. -/
theorem paddedReverse_mod11 (m a : Nat) (ha : a < 10 ^ m) :
    paddedReverse m a % 11 =
      ((if m % 2 = 0 then 10 else 1) * a) % 11 := by
  have h := congrArg (fun x => x % 11)
    (AstraModular.reflected_mod99 (paddedDigits a) m)
  rw [paddedDigits_value a m ha] at h
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] using h

/-- The formula holds for every containing width, including the boundary q=10^m. -/
theorem widthStep_mod11 (m q : Nat) (hq : 0 < q) (hb : q ≤ 10 ^ m) :
    widthStep m q % 11 = if m % 2 = 0 then (2 * q) % 11 else 0 := by
  have hA : 10 ^ m - q < 10 ^ m := by omega
  have hs : 10 ^ m - q + q = 10 ^ m := by omega
  have hr := paddedReverse_mod11 m (10 ^ m - q) hA
  have hp := ten_pow_mod11 m
  unfold widthStep
  by_cases he : m % 2 = 0
  · simp only [if_pos he] at hr hp ⊢
    omega
  · simp only [if_neg he, Nat.one_mul] at hr hp ⊢
    omega

theorem widthStep_preserves_dvd11 (m q : Nat) (hq : 0 < q)
    (hb : q ≤ 10 ^ m) (h11 : 11 ∣ q) : 11 ∣ widthStep m q := by
  have hm := widthStep_mod11 m q hq hb
  have hz := Nat.mod_eq_zero_of_dvd h11
  apply Nat.dvd_of_mod_eq_zero
  split at hm <;> omega

/-- The existing executable decimal length gives a containing width for every q. -/
theorem lt_ten_pow_decimalLength (q : Nat) : q < 10 ^ decimalLength q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hq : q = 0
    · subst q
      simp [decimalLength_zero]
    · have hdiv := Nat.div_lt_self (Nat.pos_of_ne_zero hq) (by decide : 1 < 10)
      have ht := ih (q / 10) hdiv
      rw [decimalLength]
      simp only [hq, ↓reduceDIte, Nat.pow_succ]
      omega

/-- Ordinary positive scalar X07 map; zero is fixed solely to make the map total. -/
def quotientStep (q : Nat) : Nat :=
  if q = 0 then 0 else widthStep (decimalLength q) q

theorem quotientStep_eq (q : Nat) (hq : 0 < q) :
    quotientStep q = q + 1 + paddedReverse (decimalLength q) (10 ^ decimalLength q - q) := by
  simp [quotientStep, Nat.ne_of_gt hq, widthStep]

theorem quotientStep_mod11 (q : Nat) (hq : 0 < q) :
    quotientStep q % 11 =
      if decimalLength q % 2 = 0 then (2 * q) % 11 else 0 := by
  simp only [quotientStep, Nat.ne_of_gt hq, ↓reduceIte]
  exact widthStep_mod11 _ _ hq (Nat.le_of_lt (lt_ten_pow_decimalLength q))

theorem quotientStep_preserves_dvd11 (q : Nat) (h11 : 11 ∣ q) :
    11 ∣ quotientStep q := by
  by_cases hz : q = 0
  · subst q
    simp [quotientStep]
  · simp only [quotientStep, hz, ↓reduceIte]
    exact widthStep_preserves_dvd11 _ _ (Nat.pos_of_ne_zero hz)
      (Nat.le_of_lt (lt_ten_pow_decimalLength q)) h11

def quotientOrbit (q : Nat) : Nat → Nat
  | 0 => q
  | t + 1 => quotientStep (quotientOrbit q t)

/-- Every scalar iterate of a multiple of eleven is again a multiple of eleven. -/
theorem quotientOrbit_preserves_dvd11 (q t : Nat) (h11 : 11 ∣ q) :
    11 ∣ quotientOrbit q t := by
  induction t with
  | zero => exact h11
  | succ t ih => exact quotientStep_preserves_dvd11 _ ih

/-- A varying containing width cannot evade the invariant either. -/
theorem varying_width_preserves_dvd11 (q m : Nat → Nat)
    (hpos : ∀ t, 0 < q t) (hbound : ∀ t, q t ≤ 10 ^ m t)
    (hstep : ∀ t, q (t+1) = widthStep (m t) (q t))
    (h11 : 11 ∣ q 0) (t : Nat) : 11 ∣ q t := by
  induction t with
  | zero => exact h11
  | succ t ih =>
    rw [hstep t]
    exact widthStep_preserves_dvd11 _ _ (hpos t) (hbound t) ih

/-- The exact five-addition family's source quotient is outside the invariant set. -/
theorem five_source_mod11 (h : Nat) (hh : 5 ≤ h) :
    (9 * 10 ^ (h-1) - 52) % 11 = if h % 2 = 0 then 5 else 1 := by
  have hp := ten_pow_mod11 (h-1)
  have hb : 10000 ≤ 10 ^ (h-1) := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 10) (show 4 ≤ h-1 by omega)
    exact this
  by_cases he : h % 2 = 0
  · have he' : (h-1) % 2 ≠ 0 := by omega
    simp only [if_neg he'] at hp
    simp only [if_pos he]
    omega
  · have he' : (h-1) % 2 = 0 := by omega
    simp only [if_pos he'] at hp
    simp only [if_neg he]
    omega

theorem no_five_source_from_multiple11 (q t h : Nat) (hq : 11 ∣ q) (hh : 5 ≤ h) :
    quotientOrbit q t ≠ 9 * 10 ^ (h-1) - 52 := by
  have hz := Nat.mod_eq_zero_of_dvd (quotientOrbit_preserves_dvd11 q t hq)
  have hs := five_source_mod11 h hh
  intro he
  rw [he] at hz
  split at hs <;> omega

end X07QuotientMod11

#print axioms X07QuotientMod11.widthStep_mod11
#print axioms X07QuotientMod11.quotientStep_mod11
#print axioms X07QuotientMod11.quotientOrbit_preserves_dvd11
#print axioms X07QuotientMod11.varying_width_preserves_dvd11
#print axioms X07QuotientMod11.five_source_mod11
#print axioms X07QuotientMod11.no_five_source_from_multiple11
