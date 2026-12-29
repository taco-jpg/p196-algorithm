import P196.Direct196Nongrowth.TerminalTenOneFifthScalar
import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Original terminal fifth bound only.
G5=10,G6=18 force E6=10, contradicting the reverse carry forced by D5. -/
namespace P196.Direct196Nongrowth.TerminalTenOneTenSixth
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.TerminalTenOneFifthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem physical_ten_fifth_eighteen_sixth_impossible
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hG5 : g 5 = 10) (hG6 : g 6 = 18) (hGL5 : carry g 5 = 0)
    (hE5 : nextColumns g N 5 = 2)
    (hEL5 : carry (nextColumns g N) 5 = 0)
    (hBL5 : carry (nextColumns (nextColumns g N) (N + 1)) 5 = 0)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9) :
    False := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  have hcE0 : carry e (N + 1) = 0 := hcE
  have hcB0 : carry b (N + 1) = 0 := hcB
  have hE5' : e 5 = 2 := hE5
  have hEL5' : carry e 5 = 0 := hEL5
  have hBL5' : carry b 5 = 0 := hBL5
  have hD5' : d 5 ≤ 9 := hD5
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hcE0, if_true] using admissible_next e (N + 1) he
  have h5N : 5 < N := by omega
  have h6N : 6 < N := by omega
  have h5Next : 5 < N + 1 := by omega
  have h6Next : 6 < N + 1 := by omega
  have hEB6Bit := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 6) (Nat.sub_le (N + 1) 6)
  have hBB6Bit := carry_bounded b (N + 1) hb.2.2.1
    ((N + 1) - 6) (Nat.sub_le (N + 1) 6)
  have hBEmit : b 5 = 2 + (2 + carry e ((N + 1) - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hE5', hEL5',
      Nat.add_zero, Nat.reduceMod] using
      folded_emission_no_overflow e (N + 1) 5 h5Next he.2.2.2.1 hcE0
  have hSmallMod : (2 + carry e ((N + 1) - 6)) % 10 =
      2 + carry e ((N + 1) - 6) := Nat.mod_eq_of_lt (by omega)
  have hBLinear : b 5 = 4 + carry e ((N + 1) - 6) := by
    rw [hSmallMod] at hBEmit
    omega
  have hBSmall : b 5 ≤ 5 := by omega
  have hDEmit : d 5 = b 5 % 10 + (b 5 + carry b ((N + 1) - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBL5', Nat.add_zero] using
      folded_emission_no_overflow b (N + 1) 5 h5Next hb.2.2.2.1 hcB0
  have hBM : b 5 % 10 = b 5 := Nat.mod_eq_of_lt (by omega)
  have hBYM : (b 5 + carry b ((N + 1) - 6)) % 10 =
      b 5 + carry b ((N + 1) - 6) := Nat.mod_eq_of_lt (by omega)
  have hDLinear : d 5 = 2 * b 5 + carry b ((N + 1) - 6) := by
    rw [hBM, hBYM] at hDEmit
    omega
  have hEB6 : carry e ((N + 1) - 6) = 0 :=
    (one_fourth_terminal_ports (b 5) (d 5)
      (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6))
      hEB6Bit hBB6Bit hBLinear hDLinear hD5').1
  have hGL6 : carry g 6 = 1 := by
    change (g 5 + carry g 5) / 10 = 1
    simp only [hG5, hGL5, Nat.add_zero, Nat.reduceDiv]
  have hGB7Bit := carry_bounded g N hg.2.2.1 (N - 7) (Nat.sub_le N 7)
  have hGReverse : carry g (N - 6) = (18 + carry g (N - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG6] using
      (folded_carry_transition g N 6 h6N hg.2.2.2.1).2
  have hGB6 : carry g (N - 6) = 1 := by omega
  have hDelay : extended g N (N - 6) = 1 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG5, hGB6, Nat.reduceMod] using
      folded_delay_update g N 5 h5N hg.2.2.2.1
  have hE6 : e 6 = 10 := by
    simpa only [hG6, hGL6, hDelay, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow g N 6 h6N hcG
  have hEReverse : 0 = (10 + carry e ((N + 1) - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEB6, hE6] using
      (folded_carry_transition e (N + 1) 6 h6Next he.2.2.2.1).2
  omega

#print axioms physical_ten_fifth_eighteen_sixth_impossible
end P196.Direct196Nongrowth.TerminalTenOneTenSixth
