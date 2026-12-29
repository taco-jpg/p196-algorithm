import P196.Direct196Nongrowth.Earlier000TenOneSixSeventhScalar
import P196.Direct196Nongrowth.TerminalTenOneFifthScalar
import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Original terminal G5=6,E5=7 with D5,D6 low. -/
namespace P196.Direct196Nongrowth.TerminalTenOneSixSeventh
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000TenOneSixSeventhScalar
open P196.Direct196Nongrowth.TerminalTenOneFifthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem fourteen_terminal_reverse_zero (b d x y : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hB : b = 14 + x)
    (hD : d = b % 10 + (b + y) % 10) (hLow : d ≤ 9) :
    x = 0 ∧ b = 14 := by
  have hBM : b % 10 = 4 + x := by omega
  have hBYM : (b + y) % 10 = 4 + x + y := by omega
  have hDLinear : d = 2 * (4 + x) + y := by
    rw [hBM, hBYM] at hD
    omega
  have hPorts := one_fourth_terminal_ports (4 + x) d x y
    hx hy rfl hDLinear hLow
  refine ⟨hPorts.1, ?_⟩
  simpa only [hPorts.1, Nat.add_zero] using hB

theorem physical_six_terminal_next
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hG5 : g 5 = 6) (hGL5 : carry g 5 = 0)
    (hE5 : nextColumns g N 5 = 7)
    (hEL5 : carry (nextColumns g N) 5 = 0)
    (hBL5 : carry (nextColumns (nextColumns g N) (N + 1)) 5 = 0)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9)
    (hD6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 ≤ 9) :
    let e := nextColumns g N
    let b := nextColumns e (N + 1)
    let d := nextColumns b (N + 1)
    carry e ((N + 1) - 6) = 0 ∧
    ((g 6 = 0 ∧ e 6 = 6 ∧ b 6 = 12 + carry e ((N + 1) - 7) ∧
      d 6 = 5 + 2 * carry e ((N + 1) - 7) + carry b ((N + 1) - 7)) ∨
     ((g 6 = 1 ∨ g 6 = 10) ∧ e 6 = 7 ∧
      carry e ((N + 1) - 7) = 0 ∧ carry b ((N + 1) - 7) = 0 ∧
      b 6 = 14 ∧ d 6 = 9)) := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  have hcE0 : carry e (N + 1) = 0 := hcE
  have hcB0 : carry b (N + 1) = 0 := hcB
  have hE5' : e 5 = 7 := hE5
  have hEL5' : carry e 5 = 0 := hEL5
  have hBL5' : carry b 5 = 0 := hBL5
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hcE0, if_true] using admissible_next e (N + 1) he
  have h5N : 5 < N := by omega
  have h6N : 6 < N := by omega
  have h5Next : 5 < N + 1 := by omega
  have h6Next : 6 < N + 1 := by omega
  have hEB6Bound := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 6) (Nat.sub_le (N + 1) 6)
  have hBB6Bound := carry_bounded b (N + 1) hb.2.2.1
    ((N + 1) - 6) (Nat.sub_le (N + 1) 6)
  have hB5Base : b 5 = 7 + (7 + carry e ((N + 1) - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hE5', hEL5',
      Nat.add_zero, Nat.reduceMod] using
      folded_emission_no_overflow e (N + 1) 5 h5Next he.2.2.2.1 hcE0
  have hB5Linear : b 5 = 14 + carry e ((N + 1) - 6) := by
    have hm : (7 + carry e ((N + 1) - 6)) % 10 =
        7 + carry e ((N + 1) - 6) := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hB5Base
    omega
  have hD5Exact : d 5 = b 5 % 10 + (b 5 + carry b ((N + 1) - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBL5', Nat.add_zero] using
      folded_emission_no_overflow b (N + 1) 5 h5Next hb.2.2.2.1 hcB0
  have hPort := fourteen_terminal_reverse_zero (b 5) (d 5)
    (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6))
    hEB6Bound hBB6Bound hB5Linear hD5Exact hD5
  have hEB6 : carry e ((N + 1) - 6) = 0 := hPort.1
  have hB5 : b 5 = 14 := hPort.2
  have hGL6 : carry g 6 = 0 := by
    change (g 5 + carry g 5) / 10 = 0
    simp only [hG5, hGL5, Nat.add_zero, Nat.reduceDiv]
  have hEL6 : carry e 6 = 0 := by
    change (e 5 + carry e 5) / 10 = 0
    simp only [hE5', hEL5', Nat.add_zero, Nat.reduceDiv]
  have hBL6 : carry b 6 = 1 := by
    change (b 5 + carry b 5) / 10 = 1
    simp only [hB5, hBL5', Nat.add_zero, Nat.reduceDiv]
  have hGB6Bound := carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6)
  have hGB6Eq : carry g (N - 6) = (g 6 + carry g (N - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g N 6 h6N hg.2.2.2.1).2
  have hDelay6Base : extended g N (N - 6) = (6 + carry g (N - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG5] using
      folded_delay_update g N 5 h5N hg.2.2.2.1
  have hDelay6 : extended g N (N - 6) = 6 + carry g (N - 6) := by
    have hm : (6 + carry g (N - 6)) % 10 =
        6 + carry g (N - 6) := Nat.mod_eq_of_lt (by omega)
    exact hDelay6Base.trans hm
  have hE6Base : e 6 = g 6 % 10 + (6 + carry g (N - 6)) := by
    simpa only [hGL6, Nat.add_zero, hDelay6] using
      folded_emission_overflow g N 6 h6N hcG
  have hE6 : e 6 = g 6 % 10 + 6 + (g 6 + carry g (N - 7)) / 10 := by
    simpa only [Nat.add_assoc, hGB6Eq] using hE6Base
  have hEBack6 : 0 = (e 6 + carry e ((N + 1) - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEB6] using
      (folded_carry_transition e (N + 1) 6 h6Next he.2.2.2.1).2
  have hB6 : b 6 = e 6 % 10 + (e 6 + carry e ((N + 1) - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEL6, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 6 h6Next he.2.2.2.1 hcE0
  have hD6Exact : d 6 = (b 6 + 1) % 10 + (b 6 + carry b ((N + 1) - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBL6] using
      folded_emission_no_overflow b (N + 1) 6 h6Next hb.2.2.2.1 hcB0
  have hCases := six_terminal_next_cases (g 6) (e 6) (b 6) (d 6)
    (carry g (N - 7)) (carry e ((N + 1) - 7)) (carry b ((N + 1) - 7))
    (hg.2.2.1 6 h6N)
    (carry_bounded g N hg.2.2.1 (N - 7) (Nat.sub_le N 7))
    (carry_bounded e (N + 1) he.2.2.1 ((N + 1) - 7) (Nat.sub_le (N + 1) 7))
    (carry_bounded b (N + 1) hb.2.2.1 ((N + 1) - 7) (Nat.sub_le (N + 1) 7))
    hE6 hEBack6 hB6 hD6Exact hD6
  exact ⟨hEB6, hCases⟩

#print axioms physical_six_terminal_next
end P196.Direct196Nongrowth.TerminalTenOneSixSeventh
