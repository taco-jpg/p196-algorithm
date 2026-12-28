import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Carry and output transport for a symmetric crop
whose two endpoints are increased by one. The distinct-endpoint hypothesis
K>=2 is explicit. No orbit, guard, or crop nongrowth is inferred silently. -/
namespace P196.Direct196Nongrowth.CorrectedCropOutputTransport

open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def BoundaryCorrected (u v : Nat → Nat) (r K : Nat) : Prop :=
  v 0 = u r + 1 ∧ v (K - 1) = u r + 1 ∧
    ∀ i, 0 < i → i < K - 1 → v i = u (r + i)

def CarryTransport (u v : Nat → Nat) (L r K : Nat) : Prop :=
  (∀ i, 1 ≤ i → i < K → carry v i = carry u (r + i)) ∧
  (∀ i, 1 ≤ i → i < K → backCarry v K i = backCarry u L (r + i)) ∧
  carry v K = (u r + 1 + backCarry u L (r + 1)) / 10 ∧
  (carry v K = 1 ↔ u r = 8 ∧ backCarry u L (r + 1) = 1) ∧
  (carry v K = 0 ↔ u r ≤ 7 ∨ backCarry u L (r + 1) = 0)

def OutputTransport (u v : Nat → Nat) (L r K : Nat) : Prop :=
  CarryTransport u v L r K ∧
  (∀ i, 0 < i → i + 1 < K →
    v i = u (r + i) ∧
      carry v i + backCarry v K (i + 1) =
        carry u (r + i) + backCarry u L ((r + i) + 1)) ∧
  (carry v K = 0 →
    output v 0 = output u r ∧
    (∀ i, 0 < i → i < K - 1 → output v i = output u (r + i)) ∧
    output v (K - 1) = output u (L - 1 - r) + 1) ∧
  (carry u L = 0 → carry v K = 0 →
    BoundaryCorrected (nextColumns u L) (nextColumns v K) r K)

private theorem terminal_scalar (a b : Nat) (ha : a ≤ 8) (hb : b ≤ 1) :
    ((a + 1 + b) / 10 = 1 ↔ a = 8 ∧ b = 1) ∧
    ((a + 1 + b) / 10 = 0 ↔ a ≤ 7 ∨ b = 0) := by
  omega

private theorem corrected_crop_carry_transport
    (u v : Nat → Nat) (L r K : Nat)
    (hu : Admissible L u) (hWidth : K + 2 * r = L) (hK : 2 ≤ K)
    (hShape : BoundaryCorrected u v r K)
    (hPorts : carry u r = 1 ∧ backCarry u L r = 0 ∧ u r ≤ 8) :
    CarryTransport u v L r K := by
  have hFirst : carry v 1 = carry u (r + 1) := by
    change (v 0 + 0) / 10 = (u r + carry u r) / 10
    simp only [hShape.1, hPorts.1, Nat.add_zero]
  have hShift : ∀ i, 1 ≤ i → i < K →
      carry v i = carry u (r + i) := by
    intro i
    induction i with
    | zero =>
        intro hi0 _hi
        omega
    | succ i ih =>
        intro _hi0 hi
        by_cases hz : i = 0
        · simpa only [hz, Nat.zero_add] using hFirst
        · have hPrev := ih (by omega) (by omega)
          have hAt := hShape.2.2 i (by omega) (by omega)
          change (v i + carry v i) / 10 =
            (u (r + i) + carry u (r + i)) / 10
          rw [hAt, hPrev]
  have hBack : ∀ i, 1 ≤ i → i < K →
      backCarry v K i = backCarry u L (r + i) := by
    intro i hi0 hi
    have h := hShift (K - i) (by omega) (by omega)
    have hIndex : r + (K - i) = L - (r + i) := by omega
    simpa only [backCarry, hIndex] using h
  have hEndCarry : carry v (K - 1) = backCarry u L (r + 1) := by
    have h := hShift (K - 1) (by omega) (by omega)
    have hIndex : r + (K - 1) = L - (r + 1) := by omega
    simpa only [backCarry, hIndex] using h
  have hTerminal :
      carry v K = (u r + 1 + backCarry u L (r + 1)) / 10 := by
    have hIndex : K = (K - 1) + 1 := by omega
    calc
      carry v K = carry v ((K - 1) + 1) := congrArg (carry v) hIndex
      _ = (v (K - 1) + carry v (K - 1)) / 10 := rfl
      _ = (u r + 1 + backCarry u L (r + 1)) / 10 := by
        rw [hShape.2.1, hEndCarry]
  have hBit := backCarry_bounded u L (r + 1) hu.2.2.1
  have hScalar := terminal_scalar (u r) (backCarry u L (r + 1))
    hPorts.2.2 hBit
  refine ⟨hShift, hBack, hTerminal, ?_, ?_⟩
  · rw [hTerminal]
    exact hScalar.1
  · rw [hTerminal]
    exact hScalar.2

private theorem corrected_crop_output_digits
    (u v : Nat → Nat) (L r K : Nat)
    (hu : Admissible L u) (hWidth : K + 2 * r = L) (hK : 2 ≤ K)
    (hShape : BoundaryCorrected u v r K)
    (hPorts : carry u r = 1 ∧ backCarry u L r = 0 ∧ u r ≤ 8)
    (hVZero : carry v K = 0) :
    output v 0 = output u r ∧
    (∀ i, 0 < i → i < K - 1 → output v i = output u (r + i)) ∧
    output v (K - 1) = output u (L - 1 - r) + 1 := by
  have hTransport := corrected_crop_carry_transport u v L r K
    hu hWidth hK hShape hPorts
  have hFirst : output v 0 = output u r := by
    change (v 0 + 0) % 10 = (u r + carry u r) % 10
    simp only [hShape.1, hPorts.1, Nat.add_zero]
  have hInterior : ∀ i, 0 < i → i < K - 1 →
      output v i = output u (r + i) := by
    intro i hi0 hi
    have hAt := hShape.2.2 i hi0 hi
    have hCarry := hTransport.1 i (by omega) (by omega)
    change (v i + carry v i) % 10 =
      (u (r + i) + carry u (r + i)) % 10
    rw [hAt, hCarry]
  have hEndCarry : carry v (K - 1) = backCarry u L (r + 1) := by
    have h := hTransport.1 (K - 1) (by omega) (by omega)
    have hIndex : r + (K - 1) = L - (r + 1) := by omega
    simpa only [backCarry, hIndex] using h
  have hCropEq := column_equation v (K - 1)
  have hKStep : (K - 1) + 1 = K := by omega
  have hCropOut :
      output v (K - 1) = u r + 1 + backCarry u L (r + 1) := by
    simpa only [hKStep, hVZero, Nat.mul_zero, Nat.add_zero,
      hShape.2.1, hEndCarry] using hCropEq
  have hOriginalEq := back_column_equation u L r hu.2.2.2.1 (by omega)
  have hOriginalOut :
      output u (L - 1 - r) = u r + backCarry u L (r + 1) := by
    simpa only [backOutput, hPorts.2.1, Nat.mul_zero, Nat.add_zero]
      using hOriginalEq
  refine ⟨hFirst, hInterior, ?_⟩
  calc
    output v (K - 1) = u r + 1 + backCarry u L (r + 1) := hCropOut
    _ = (u r + backCarry u L (r + 1)) + 1 := by omega
    _ = output u (L - 1 - r) + 1 :=
      congrArg (fun x : Nat => x + 1) hOriginalOut.symm

private theorem corrected_crop_next_columns
    (u v : Nat → Nat) (L r K : Nat)
    (hu : Admissible L u) (hWidth : K + 2 * r = L) (hK : 2 ≤ K)
    (hShape : BoundaryCorrected u v r K)
    (hPorts : carry u r = 1 ∧ backCarry u L r = 0 ∧ u r ≤ 8)
    (hUZero : carry u L = 0) (hVZero : carry v K = 0) :
    BoundaryCorrected (nextColumns u L) (nextColumns v K) r K := by
  have hOut := corrected_crop_output_digits u v L r K
    hu hWidth hK hShape hPorts hVZero
  have hFirst : nextColumns v K 0 = nextColumns u L r + 1 := by
    simp only [nextColumns, hVZero, hUZero, ite_true, columnSum,
      reflected, Nat.sub_zero]
    rw [hOut.1, hOut.2.2]
    omega
  have hLast : nextColumns v K (K - 1) = nextColumns u L r + 1 := by
    have hSym := columnSum_symmetric (output v) K 0 (by omega)
    have hEqual : nextColumns v K (K - 1) = nextColumns v K 0 := by
      simpa only [nextColumns, hVZero, ite_true, Nat.sub_zero] using hSym.symm
    exact hEqual.trans hFirst
  refine ⟨hFirst, hLast, ?_⟩
  intro i hi0 hi
  have hLow := hOut.2.1 i hi0 hi
  have hHigh := hOut.2.1 (K - 1 - i) (by omega) (by omega)
  have hIndex : r + (K - 1 - i) = L - 1 - (r + i) := by omega
  simp only [nextColumns, hVZero, hUZero, ite_true, columnSum, reflected]
  rw [hLow, hHigh, hIndex]

private theorem corrected_crop_interior_ports
    (u v : Nat → Nat) (L r K : Nat)
    (hu : Admissible L u) (hWidth : K + 2 * r = L) (hK : 2 ≤ K)
    (hShape : BoundaryCorrected u v r K)
    (hPorts : carry u r = 1 ∧ backCarry u L r = 0 ∧ u r ≤ 8)
    (i : Nat) (hi : 0 < i ∧ i + 1 < K) :
    v i = u (r + i) ∧
      carry v i + backCarry v K (i + 1) =
        carry u (r + i) + backCarry u L ((r + i) + 1) := by
  have hTransport := corrected_crop_carry_transport u v L r K
    hu hWidth hK hShape hPorts
  refine ⟨hShape.2.2 i hi.1 (by omega), ?_⟩
  rw [hTransport.1 i (by omega) (by omega),
    hTransport.2.1 (i + 1) (by omega) hi.2]

theorem corrected_crop_output_transport
    (u v : Nat → Nat) (L r K : Nat)
    (hu : Admissible L u) (hWidth : K + 2 * r = L) (hK : 2 ≤ K)
    (hShape : BoundaryCorrected u v r K)
    (hPorts : carry u r = 1 ∧ backCarry u L r = 0 ∧ u r ≤ 8) :
    OutputTransport u v L r K := by
  refine ⟨corrected_crop_carry_transport u v L r K hu hWidth hK hShape hPorts,
    ?_, ?_, ?_⟩
  · intro i hi0 hi
    exact corrected_crop_interior_ports u v L r K hu hWidth hK hShape hPorts
      i ⟨hi0, hi⟩
  · intro hVZero
    exact corrected_crop_output_digits u v L r K hu hWidth hK hShape hPorts hVZero
  · intro hUZero hVZero
    exact corrected_crop_next_columns u v L r K hu hWidth hK hShape hPorts hUZero hVZero

#print axioms corrected_crop_output_transport
end P196.Direct196Nongrowth.CorrectedCropOutputTransport
