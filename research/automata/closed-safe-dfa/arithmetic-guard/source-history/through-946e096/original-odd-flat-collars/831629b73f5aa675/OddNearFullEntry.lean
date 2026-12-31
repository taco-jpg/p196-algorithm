import P196.OriginalArithmeticGuard.NearFullEntry

/-!
Odd-width near-full18 entry is not the literal even-width theorem.
These exact original two-step witnesses preserve the actual middle row.
They do not assert acceptance by a Closed/Safe DFA or an all-N conclusion.
-/
namespace P196.OriginalArithmeticGuard.OddNearFullEntry

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.NearFullEntry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

def flatWitness : Word := ⟨[3, 4, 14], some 4⟩

theorem flatWitness_ready : Ready flatWitness := by decide

theorem flatWitness_guard : G flatWitness := by
  apply (G_iff_foldedResidue33 _).mpr
  exact Or.inr (Or.inr (Or.inr (by rfl)))

theorem flatWitness_first :
    stepWord flatWitness = (⟨[6, 9, 8], some 10⟩ : Word) := by rfl

theorem flatWitness_second :
    stepWord (stepWord flatWitness) =
      (⟨[12, 18, 17], some 0⟩ : Word) := by rfl

theorem flatWitness_initial_not_low :
    ¬ (∀ i, i < width flatWitness → columns flatWitness i ≤ 9) := by
  intro h
  have hi := h 2 (by decide)
  change 14 ≤ 9 at hi
  omega

theorem flatWitness_middle_not_low :
    ¬ (∀ i, i < width (stepWord flatWitness) →
      columns (stepWord flatWitness) i ≤ 9) := by
  intro h
  have hi := h 3 (by decide)
  change 10 ≤ 9 at hi
  omega

theorem flatWitness_terminal_shape :
    width (stepWord (stepWord flatWitness)) = 7 ∧
    (stepWord (stepWord flatWitness)).center = some 0 ∧
    columns (stepWord (stepWord flatWitness)) 1 = 18 := by decide

theorem flatWitness_last_carry :
    carry (columns (stepWord flatWitness))
      (width (stepWord flatWitness)) = 0 := by rfl

def growingWitness : Word := ⟨[9, 9, 5], none⟩

theorem growingWitness_ready : Ready growingWitness := by decide

theorem growingWitness_guard : G growingWitness := by
  apply (G_iff_foldedResidue33 _).mpr
  exact Or.inr (Or.inr (Or.inr (by rfl)))

theorem growingWitness_first :
    stepWord growingWitness = (⟨[18, 18, 10], none⟩ : Word) := by rfl

theorem growingWitness_second :
    stepWord (stepWord growingWitness) =
      (⟨[9, 18, 10], some 2⟩ : Word) := by rfl

theorem growingWitness_terminal_shape :
    width (stepWord (stepWord growingWitness)) = 7 ∧
    (stepWord (stepWord growingWitness)).center = some 2 ∧
    columns (stepWord (stepWord growingWitness)) 1 = 18 := by decide

theorem growingWitness_last_carry :
    carry (columns (stepWord growingWitness))
      (width (stepWord growingWitness)) = 1 := by rfl


/-- The same odd predecessor, with the physical cuts retained. -/
structure FlatOddProfile (q : Nat → Nat) (m : Nat) : Prop where
  head_pos : 0 < q 0
  paired_low : ∀ i, i < m → q i ≤ 9
  stock : ∀ i, 1 ≤ i → i < m - 1 → q i = 9
  center_bound : q m ≤ 18
  center_even : q m % 2 = 0
  low_inner : carry q (m - 1) = 0
  low_center : carry q m = 0
  high_inner : carry q (m + 1) = q m / 10
  right_stock : carry q (m + 2) = 0
  head_high : carry q (2 * m) = 0
  inner_gate : q (m - 1) + q m / 10 ≤ 9

theorem flat_odd_profile (q : Nat → Nat) (m : Nat)
    (hm : 3 ≤ m) (ha : Admissible (2 * m + 1) q)
    (hF : carry q (2 * m + 1) = 0)
    (hRun : ∀ i, 1 ≤ i → i < m - 1 →
      nextColumns q (2 * m + 1) i = 18) :
    FlatOddProfile q m := by
  have hHead := flat_outer_le_nine q (2 * m + 1) ha hF
  have hOne : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    omega
  have hStock := flat_run_nine q (2 * m + 1) 1 (m - 2) ha hF
    (by omega) hOne (by intro j hj; exact hRun (1 + j) (by omega) (by omega))
  have hLast := hStock.2 (m - 3) (by omega)
  have hHigh : carry q (m + 2) = 0 := by
    simpa only [show 2 * m + 1 - 1 - (1 + (m - 3)) = m + 2 by omega]
      using hLast.2
  have hSym := ha.2.2.2.1 (m - 1) (by omega)
  rw [show 2 * m + 1 - 1 - (m - 1) = m + 1 by omega] at hSym
  have hEq := column_equation q (m + 1)
  have hOut := output_bounded q (m + 1)
  change 10 * carry q (m + 2) + output q (m + 1) =
    q (m + 1) + carry q (m + 1) at hEq
  rw [hHigh, ← hSym] at hEq
  have hInner : q (m - 1) ≤ 9 := by omega
  have hCutInner : carry q (m - 1) = 0 := by
    simpa only [show 1 + (m - 2) = m - 1 by omega]
      using hStock.1 (m - 2) (Nat.le_refl _)
  have hCutCenter : carry q m = 0 := by
    rw [show m = (m - 1) + 1 by omega]
    change (q (m - 1) + carry q (m - 1)) / 10 = 0
    simp only [hCutInner, Nat.add_zero]
    omega
  have hAfter : carry q (m + 1) = q m / 10 := by
    change (q m + carry q m) / 10 = q m / 10
    rw [hCutCenter, Nat.add_zero]
  have hGate : q (m - 1) + q m / 10 ≤ 9 := by
    rw [hAfter] at hEq
    omega
  have hFirst := hStock.2 0 (by omega)
  have hFirstQ : q 1 = 9 := by
    simpa only [Nat.add_zero] using hFirst.1
  have hFirstCarry : carry q (2 * m - 1) = 0 := by
    simpa only [Nat.add_zero,
      show 2 * m + 1 - 1 - 1 = 2 * m - 1 by omega] using hFirst.2
  have hRightFirst : q (2 * m - 1) = 9 := by
    have hs := ha.2.2.2.1 (2 * m - 1) (by omega)
    rw [show 2 * m + 1 - 1 - (2 * m - 1) = 1 by omega] at hs
    exact hs.trans hFirstQ
  have hHeadHigh : carry q (2 * m) = 0 := by
    rw [show 2 * m = (2 * m - 1) + 1 by omega]
    change (q (2 * m - 1) + carry q (2 * m - 1)) / 10 = 0
    rw [hRightFirst, hFirstCarry]
  refine {
    head_pos := ha.2.1
    paired_low := ?_
    stock := ?_
    center_bound := ha.2.2.1 m (by omega)
    center_even := ha.2.2.2.2 m (by omega) (by omega)
    low_inner := hCutInner
    low_center := hCutCenter
    high_inner := hAfter
    right_stock := hHigh
    head_high := hHeadHigh
    inner_gate := hGate }
  · intro i hi
    by_cases hz : i = 0
    · simpa only [hz] using hHead
    · by_cases he : i = m - 1
      · simpa only [he] using hInner
      · have hs := hStock.2 (i - 1) (by omega)
        rw [show 1 + (i - 1) = i by omega] at hs
        omega
  · intro i hi hj
    have hs := hStock.2 (i - 1) (by omega)
    simpa only [show 1 + (i - 1) = i by omega] using hs.1

theorem flat_odd_images (q : Nat → Nat) (m : Nat)
    (hm : 3 ≤ m) (ha : Admissible (2 * m + 1) q)
    (hF : carry q (2 * m + 1) = 0) (p : FlatOddProfile q m) :
    nextColumns q (2 * m + 1) 0 = 2 * q 0 ∧
    nextColumns q (2 * m + 1) (m - 1) =
      2 * q (m - 1) + q m / 10 ∧
    nextColumns q (2 * m + 1) m = 2 * (q m % 10) := by
  have hHead := folded_emission_no_overflow q (2 * m + 1) 0
    (by omega) ha.2.2.2.1 hF
  have hOuter := p.paired_low 0 (by omega)
  have hOuterMod : q 0 % 10 = q 0 := Nat.mod_eq_of_lt (by omega)
  simp only [carry, Nat.add_zero, Nat.sub_zero,
    Nat.add_sub_cancel, p.head_high, hOuterMod] at hHead
  have hInner := folded_emission_no_overflow q (2 * m + 1) (m - 1)
    (by omega) ha.2.2.2.1 hF
  have hInnerBound := p.paired_low (m - 1) (by omega)
  have hInnerMod : q (m - 1) % 10 = q (m - 1) :=
    Nat.mod_eq_of_lt (by omega)
  have hGate := p.inner_gate
  have hGateMod : (q (m - 1) + q m / 10) % 10 =
      q (m - 1) + q m / 10 := Nat.mod_eq_of_lt (by omega)
  simp only [show 2 * m + 1 - 1 - (m - 1) = m + 1 by omega,
    p.low_inner, p.high_inner, Nat.add_zero, hInnerMod, hGateMod] at hInner
  have hCenter := odd_center_no_overflow q m hF
  simp only [p.low_center, Nat.add_zero] at hCenter
  exact ⟨by omega, by omega, hCenter⟩

theorem flat_odd_low_iff_center (q : Nat → Nat) (m : Nat)
    (hm : 3 ≤ m) (ha : Admissible (2 * m + 1) q)
    (p : FlatOddProfile q m) :
    (∀ i, i < 2 * m + 1 → q i ≤ 9) ↔ q m ≤ 9 := by
  constructor
  · intro h
    exact h m (by omega)
  · intro hc i hi
    by_cases hLeft : i < m
    · exact p.paired_low i hLeft
    · by_cases hCenter : i = m
      · simpa only [hCenter] using hc
      · rw [ha.2.2.2.1 i hi]
        exact p.paired_low (2 * m + 1 - 1 - i) (by omega)

theorem flat_odd_high_exception (q : Nat → Nat) (m : Nat)
    (hm : 3 ≤ m) (ha : Admissible (2 * m + 1) q)
    (hF : carry q (2 * m + 1) = 0) (p : FlatOddProfile q m)
    (hHigh : 10 ≤ q m) :
    q (m - 1) ≤ 8 ∧
    (q m = 10 ∨ q m = 12 ∨ q m = 14 ∨ q m = 16 ∨ q m = 18) ∧
    nextColumns q (2 * m + 1) (m - 1) = 2 * q (m - 1) + 1 ∧
    nextColumns q (2 * m + 1) m = 2 * (q m - 10) := by
  have hc := p.center_bound
  have hp := p.center_even
  have hDiv : q m / 10 = 1 := by omega
  have hMod : q m % 10 = q m - 10 := by omega
  have hGate := p.inner_gate
  have images := flat_odd_images q m hm ha hF p
  refine ⟨by omega, by omega, ?_, ?_⟩
  · simpa only [hDiv] using images.2.1
  · simpa only [hMod] using images.2.2

#print axioms flat_odd_profile
#print axioms flat_odd_images
#print axioms flat_odd_low_iff_center
#print axioms flat_odd_high_exception

#print axioms flatWitness_ready
#print axioms flatWitness_guard
#print axioms flatWitness_first
#print axioms flatWitness_second
#print axioms flatWitness_initial_not_low
#print axioms flatWitness_middle_not_low
#print axioms flatWitness_terminal_shape
#print axioms flatWitness_last_carry
#print axioms growingWitness_ready
#print axioms growingWitness_guard
#print axioms growingWitness_first
#print axioms growingWitness_second
#print axioms growingWitness_terminal_shape
#print axioms growingWitness_last_carry

end P196.OriginalArithmeticGuard.OddNearFullEntry
