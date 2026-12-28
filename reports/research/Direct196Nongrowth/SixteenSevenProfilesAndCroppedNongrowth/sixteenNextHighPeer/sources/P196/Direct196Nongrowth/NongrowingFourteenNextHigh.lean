import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.Double

/-! SOURCE_ONLY_UNCOMPILED.
A literal fourteen guard with ordinary inlets zero forces the following
reflected ports to one and the following coefficient to be at least14.
The index is arbitrary; no orbit selection is assumed. -/
namespace P196.Direct196Nongrowth.NongrowingFourteenNextHigh
open DecimalDigits FoldedDecimal Direct196Nongrowth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem high_after_one (x a y b : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (hPrevious : (x + a) / 10 = 1)
    (hNext : (y + b) / 10 = 1)
    (hImage : y = (x + 1) % 10 + (x + a) % 10) :
    14 ≤ x := by
  have hLower : 9 ≤ x := by omega
  have hNotNine : x ≠ 9 := by
    intro hNine
    have hA : a = 1 := by omega
    rw [hNine, hA] at hImage
    have hY : y = 0 := by simpa using hImage
    omega
  have hTen : 10 ≤ x := by omega
  have hLinear : y + 20 = 2 * x + 1 + a := by omega
  have hYLower : 9 ≤ y := by omega
  omega

theorem nongrowing_fourteen_next_high
    (e : Nat → Nat) (L i : Nat)
    (he : Admissible L e) (hRoom : i + 1 < L)
    (hcE : carry e L = 0)
    (hLow : carry e i = 0 ∧ carry (nextColumns e L) i = 0)
    (hAt : e i = 14)
    (hGuard : DoubleLowGuard 14
      (carry e i + carry e (L - (i + 1)))
      (carry (nextColumns e L) i + carry (nextColumns e L) (L - (i + 1)))) :
    carry e (i + 1) = 1 ∧ carry (nextColumns e L) (i + 1) = 0 ∧
    nextColumns e L i = 9 ∧
    carry e (L - (i + 1)) = 1 ∧
    carry (nextColumns e L) (L - (i + 1)) = 1 ∧ 14 ≤ e (i + 1) := by
  let q := nextColumns e L
  have hq : Admissible L q := by
    simpa only [q, nextWidth, hcE, if_true] using
      NormalizationBridge.admissible_next e L he
  have hLowE : carry e i = 0 := hLow.1
  have hLowQ : carry q i = 0 := hLow.2
  have hEBit := carry_bounded e L he.2.2.1 (L - (i + 1)) (Nat.sub_le _ _)
  have hQBit := carry_bounded q L hq.2.2.1 (L - (i + 1)) (Nat.sub_le _ _)
  have hPorts : carry e (L - (i + 1)) = 1 ∧ carry q (L - (i + 1)) = 1 := by
    change DoubleLowGuard 14
      (carry e i + carry e (L - (i + 1)))
      (carry q i + carry q (L - (i + 1))) at hGuard
    rw [hLowE, hLowQ, Nat.zero_add, Nat.zero_add] at hGuard
    unfold DoubleLowGuard at hGuard
    omega
  have hELow : carry e (i + 1) = 1 := by
    change (e i + carry e i) / 10 = 1
    rw [hAt, hLowE]
  have hIndex : L - 1 - i = L - (i + 1) := by omega
  have hEmit := folded_emission_no_overflow e L i (by omega) he.2.2.2.1 hcE
  change q i = (e i + carry e i) % 10 +
    (e i + carry e (L - 1 - i)) % 10 at hEmit
  rw [hIndex, hAt, hLowE, hPorts.1] at hEmit
  have hQAt : q i = 9 := by simpa using hEmit
  have hQLow : carry q (i + 1) = 0 := by
    change (q i + carry q i) / 10 = 0
    rw [hQAt, hLowQ]
  have hAfterIndex : L - 1 - (i + 1) = L - (i + 2) := by omega
  have hEBack := (folded_carry_transition e L (i + 1) hRoom he.2.2.2.1).2
  rw [hAfterIndex, hPorts.1] at hEBack
  have hQBack := (folded_carry_transition q L (i + 1) hRoom hq.2.2.2.1).2
  rw [hAfterIndex, hPorts.2] at hQBack
  have hEmitNext :=
    folded_emission_no_overflow e L (i + 1) hRoom he.2.2.2.1 hcE
  change q (i + 1) = (e (i + 1) + carry e (i + 1)) % 10 +
    (e (i + 1) + carry e (L - 1 - (i + 1))) % 10 at hEmitNext
  rw [hAfterIndex, hELow] at hEmitNext
  have hHigh := high_after_one (e (i + 1)) (carry e (L - (i + 2)))
    (q (i + 1)) (carry q (L - (i + 2)))
    (he.2.2.1 (i + 1) hRoom)
    (carry_bounded e L he.2.2.1 (L - (i + 2)) (Nat.sub_le _ _))
    (carry_bounded q L hq.2.2.1 (L - (i + 2)) (Nat.sub_le _ _))
    hEBack.symm hQBack.symm hEmitNext
  exact ⟨hELow, hQLow, hQAt, hPorts.1, hPorts.2, hHigh⟩

#print axioms nongrowing_fourteen_next_high
end P196.Direct196Nongrowth.NongrowingFourteenNextHigh
