import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.Double

/-! SOURCE_ONLY_UNCOMPILED. Reuse double_guard_nine on the SAME actual row.
Its carry sums are resolved from physical carries, not assumed separately. -/
namespace P196.Direct196Nongrowth.NongrowingTwoFourNinePorts
open DecimalDigits FoldedDecimal Direct196Nongrowth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem high_next_lower (x a y b : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (hPrevious : (x + a) / 10 = 1)
    (hNext : (y + b) / 10 = 1)
    (hImage : y = x % 10 + (x + a) % 10) :
    x = 9 ∨ 14 ≤ x := by
  have hLower : 9 ≤ x := by omega
  by_cases hNine : x = 9
  · exact Or.inl hNine
  · have hTen : 10 ≤ x := by omega
    have hLinear : y + 20 = 2 * x + a := by omega
    have hYLower : 9 ≤ y := by omega
    exact Or.inr (by omega)

theorem nongrowing_two_four_nine_ports
    (e : Nat → Nat) (L : Nat)
    (he : Admissible L e) (hRoom : 4 ≤ L)
    (hcE : carry e L = 0)
    (hPrefix : e 0 = 2 ∧ e 1 = 4 ∧ e 2 = 9)
    (hGuard : DoubleLowGuard 9
      (carry e 2 + carry e (L - 3))
      (carry (nextColumns e L) 2 + carry (nextColumns e L) (L - 3))) :
    carry e 3 = 0 ∧
    carry (nextColumns e L) 3 = 0 ∧
    nextColumns e L 1 = 9 ∧ nextColumns e L 2 = 9 ∧
    carry e (L - 3) = 1 ∧
    carry (nextColumns e L) (L - 3) = 1 ∧
    (e 3 = 9 ∨ 14 ≤ e 3) := by
  let q := nextColumns e L
  have hq : Admissible L q := by
    simpa only [q, nextWidth, hcE, if_true] using
      NormalizationBridge.admissible_next e L he
  have hLow0 : carry e 0 = 0 := rfl
  have hLow1 : carry e 1 = 0 := by
    change (e 0 + 0) / 10 = 0
    rw [hPrefix.1]
  have hLow2 : carry e 2 = 0 := by
    change (e 1 + carry e 1) / 10 = 0
    rw [hPrefix.2.1,hLow1]
  have hLow3 : carry e 3 = 0 := by
    change (e 2 + carry e 2) / 10 = 0
    rw [hPrefix.2.2,hLow2]
  have hEBit := carry_bounded e L he.2.2.1 (L - 3) (Nat.sub_le _ _)
  have hNine := (double_guard_nine
    (carry e 2 + carry e (L - 3))
    (carry q 2 + carry q (L - 3))).mp hGuard
  rw [hLow2,Nat.zero_add] at hNine
  have hGuardPorts : carry e (L - 3) = 1 ∧
      1 ≤ carry q 2 + carry q (L - 3) := by
    rcases hNine with hTwo | hOne
    · omega
    · exact hOne
  have hLastBit := carry_bounded e L he.2.2.1 (L - 1) (Nat.sub_le _ _)
  have hEmit0 := folded_emission_no_overflow e L 0 (by omega) he.2.2.2.1 hcE
  change q 0 = (e 0 + carry e 0) % 10 +
    (e 0 + carry e (L - 1 - 0)) % 10 at hEmit0
  rw [Nat.sub_zero,hPrefix.1,hLow0] at hEmit0
  have hQ0 : q 0 ≤ 5 := by omega
  have hQLow1 : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    omega
  have hIndex2 : L - 1 - 2 = L - 3 := by omega
  have hEBack2raw := (folded_carry_transition e L 2 (by omega) he.2.2.2.1).2
  rw [hIndex2,hPrefix.2.2,hGuardPorts.1] at hEBack2raw
  have hEBack2 : carry e (L - 2) = 1 := by simpa using hEBack2raw
  have hIndex1 : L - 1 - 1 = L - 2 := by omega
  have hEmit1 := folded_emission_no_overflow e L 1 (by omega) he.2.2.2.1 hcE
  change q 1 = (e 1 + carry e 1) % 10 +
    (e 1 + carry e (L - 1 - 1)) % 10 at hEmit1
  rw [hIndex1,hPrefix.2.1,hLow1,hEBack2] at hEmit1
  have hQ1 : q 1 = 9 := by simpa using hEmit1
  have hQLow2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hQ1,hQLow1]
  have hQBit := carry_bounded q L hq.2.2.1 (L - 3) (Nat.sub_le _ _)
  have hQBack3 : carry q (L - 3) = 1 := by
    have hBound := hGuardPorts.2
    rw [hQLow2,Nat.zero_add] at hBound
    omega
  have hEmit2 := folded_emission_no_overflow e L 2 (by omega) he.2.2.2.1 hcE
  change q 2 = (e 2 + carry e 2) % 10 +
    (e 2 + carry e (L - 1 - 2)) % 10 at hEmit2
  rw [hIndex2,hPrefix.2.2,hLow2,hGuardPorts.1] at hEmit2
  have hQ2 : q 2 = 9 := by simpa using hEmit2
  have hQLow3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hQ2,hQLow2]
  have hIndex3 : L - 1 - 3 = L - 4 := by omega
  have hEBack3raw := (folded_carry_transition e L 3 (by omega) he.2.2.2.1).2
  rw [hIndex3,hGuardPorts.1] at hEBack3raw
  have hQBack3raw := (folded_carry_transition q L 3 (by omega) hq.2.2.2.1).2
  rw [hIndex3,hQBack3] at hQBack3raw
  have hEmit3 := folded_emission_no_overflow e L 3 (by omega) he.2.2.2.1 hcE
  change q 3 = (e 3 + carry e 3) % 10 +
    (e 3 + carry e (L - 1 - 3)) % 10 at hEmit3
  rw [hIndex3,hLow3,Nat.add_zero] at hEmit3
  have hGap := high_next_lower (e 3) (carry e (L - 4))
    (q 3) (carry q (L - 4)) (he.2.2.1 3 (by omega))
    (carry_bounded e L he.2.2.1 (L - 4) (Nat.sub_le _ _))
    (carry_bounded q L hq.2.2.1 (L - 4) (Nat.sub_le _ _))
    hEBack3raw.symm hQBack3raw.symm hEmit3
  exact ⟨hLow3,hQLow3,hQ1,hQ2,hGuardPorts.1,hQBack3,hGap⟩

#print axioms nongrowing_two_four_nine_ports
end P196.Direct196Nongrowth.NongrowingTwoFourNinePorts
