import P196.Direct196Nongrowth.Earlier000TenEightEightScalar
import P196.Direct196Nongrowth.Earlier000TenFourthEightProfiles
import P196.Direct196Nongrowth.TerminalTenEightSixthProfiles

/-! SOURCE_ONLY_UNCOMPILED.
Attach the new scalar consequences to the SAME original upper and terminal
rows. The terminal low column6 is an explicit local premise, to be derived
from the unchanged global actual contract by the actual consumer. -/
namespace P196.Direct196Nongrowth.Earlier000TenEightEightPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenEightEightScalar
open P196.Direct196Nongrowth.Earlier000TenFourthEightProfiles
open P196.Direct196Nongrowth.TerminalTenEightSixthProfiles
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def TenEightEightUpstream (u : Nat → Nat) (L : Nat) : Prop :=
  let v := nextColumns u L
  let r := nextColumns v L
  TenEightUpstream u L ∧
  u 5 = 8 ∧ v 5 = 17 ∧ r 5 = 14 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 0 ∧ carry r (L - 6) = 0 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  (2 ≤ u 6 → nextColumns r L 6 = 9)

theorem physical_ten_eight_eight_upstream
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hEight : TenEightUpstream u L)
    (hG5 : nextColumns (nextColumns (nextColumns u L) L) L 5 = 8) :
    TenEightEightUpstream u L := by
  have hSaved := hEight
  let v := nextColumns u L
  let r := nextColumns v L
  have hVFlat : carry v L = 0 := hcV
  have hRFlat : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
  have h6L : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 7) hL
  have h5L : 5 < L := Nat.lt_trans (by decide : 5 < 6) h6L
  obtain ⟨_hOld, _hU4, _hV4, _hR4, hUB5, hVB5, hRB5,
    hUL5, hVL5, hRL5⟩ := hEight
  have hVBack5 : carry v (L - 5) = 1 := hVB5
  have hRBack5 : carry r (L - 5) = 1 := hRB5
  have hVLow5 : carry v 5 = 0 := hVL5
  have hRLow5 : carry r 5 = 0 := hRL5
  have hA5 : 0 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB5] using
      (folded_carry_transition u L 5 h5L hu.2.2.2.1).2
  have hB5 : 1 = (v 5 + carry v (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVBack5] using
      (folded_carry_transition v L 5 h5L hv.2.2.2.1).2
  have hC5 : 1 = (r 5 + carry r (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRBack5] using
      (folded_carry_transition r L 5 h5L hr.2.2.2.1).2
  have hAB5 : v 5 = (u 5 + 1) % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL5] using
      folded_emission_no_overflow u L 5 h5L hu.2.2.2.1 hcU
  have hBC5 : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVLow5, Nat.add_zero] using
      folded_emission_no_overflow v L 5 h5L hv.2.2.2.1 hVFlat
  have hCG5 : nextColumns r L 5 = r 5 % 10 + (r 5 + carry r (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRLow5, Nat.add_zero] using
      folded_emission_no_overflow r L 5 h5L hr.2.2.2.1 hRFlat
  have hOutput8 : 8 = r 5 % 10 + (r 5 + carry r (L - 6)) % 10 :=
    hG5.symm.trans hCG5
  have hPorts := zero_one_one_eight_ports (u 5) (v 5) (r 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    (carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6))
    hA5 hB5 hC5 hAB5 hBC5 hOutput8
  obtain ⟨hU5, hV5, hR5, hUB6, hVB6, hRB6⟩ := hPorts
  have hUL6 : carry u 6 = 0 := by
    simpa only [Nat.reduceAdd, hU5, hUL5, Nat.reduceDiv] using
      (folded_carry_transition u L 5 h5L hu.2.2.2.1).1
  have hVL6 : carry v 6 = 1 := by
    simpa only [Nat.reduceAdd, hV5, hVLow5, Nat.add_zero, Nat.reduceDiv] using
      (folded_carry_transition v L 5 h5L hv.2.2.2.1).1
  have hRL6 : carry r 6 = 1 := by
    simpa only [Nat.reduceAdd, hR5, hRLow5, Nat.add_zero, Nat.reduceDiv] using
      (folded_carry_transition r L 5 h5L hr.2.2.2.1).1
  have hNine : 2 ≤ u 6 → nextColumns r L 6 = 9 := by
    intro hU6
    have hA6 : 0 = (u 6 + carry u (L - 7)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hUB6] using
        (folded_carry_transition u L 6 h6L hu.2.2.2.1).2
    have hB6 : 0 = (v 6 + carry v (L - 7)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hVB6] using
        (folded_carry_transition v L 6 h6L hv.2.2.2.1).2
    have hC6 : 0 = (r 6 + carry r (L - 7)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hRB6] using
        (folded_carry_transition r L 6 h6L hr.2.2.2.1).2
    have hAB6 : v 6 = u 6 % 10 + (u 6 + carry u (L - 7)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hUL6, Nat.add_zero] using
        folded_emission_no_overflow u L 6 h6L hu.2.2.2.1 hcU
    have hBC6 : r 6 = (v 6 + 1) % 10 + (v 6 + carry v (L - 7)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hVL6] using
        folded_emission_no_overflow v L 6 h6L hv.2.2.2.1 hVFlat
    have hCG6 : nextColumns r L 6 =
        (r 6 + 1) % 10 + (r 6 + carry r (L - 7)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hRL6] using
        folded_emission_no_overflow r L 6 h6L hr.2.2.2.1 hRFlat
    exact (zero_reverse_two_emits_nine (u 6) (v 6) (r 6) (nextColumns r L 6)
      (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7))
      (carry_bounded u L hu.2.2.1 (L - 7) (Nat.sub_le L 7))
      (carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7))
      (carry_bounded r L hr.2.2.1 (L - 7) (Nat.sub_le L 7))
      hU6 hA6 hB6 hC6 hAB6 hBC6 hCG6).2.2
  exact ⟨hSaved, hU5, hV5, hR5, hUB6, hVB6, hRB6,
    hUL6, hVL6, hRL6, hNine⟩

private theorem eight_terminal_values
    (g e b d a t x y : Nat)
    (hCases : TenEightSixthCases g e b d a t x y) (hG : g = 8) :
    e = 16 ∧ b = 12 + x := by
  rcases hCases with h1 | h6 | h7 | h8 | h9 | h10 | h15
  · have h := h1.1
    omega
  · have h := h6.1
    omega
  · have h := h7.1
    omega
  · exact ⟨h8.2.2.1, h8.2.2.2.1⟩
  · have h := h9.1
    omega
  · have h := h10.1
    omega
  · have h := h15.1
    omega

private theorem twelve_bit_division
    (x : Nat) (hx : x ≤ 1) : (12 + x) / 10 = 1 := by omega

theorem physical_ten_eight_eight_not_nine
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hResult : TenEightTerminalResult g N)
    (hG5 : g 5 = 8)
    (hD6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 ≤ 9) :
    TenEightTerminalResult g N ∧ g 6 ≠ 9 := by
  have hSaved := hResult
  refine ⟨hSaved, ?_⟩
  intro hG6
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  have hCases : TenEightSixthCases (g 5) (e 5) (b 5) (d 5)
      (carry g (N - 5)) (carry g (N - 6))
      (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6)) :=
    hResult.2.2.2.2.2
  obtain ⟨hE5, hB5⟩ := eight_terminal_values _ _ _ _ _ _ _ _ hCases hG5
  obtain ⟨_hOrd, _hE4, _hB4, _hD4, _hGB4, hGL5,
    hEL5, hBL5, _hEB5, _hBB5⟩ := hResult.1
  have hELow5 : carry e 5 = 0 := hEL5
  have hBLow5 : carry b 5 = 0 := hBL5
  have h6N : 6 < N := Nat.lt_of_lt_of_le (by decide : 6 < 7) hN
  have h5N : 5 < N := Nat.lt_trans (by decide : 5 < 6) h6N
  have h5E : 5 < N + 1 := Nat.lt_of_lt_of_le h5N (Nat.le_succ N)
  have h6E : 6 < N + 1 := Nat.lt_of_lt_of_le h6N (Nat.le_succ N)
  have hGL6 : carry g 6 = 0 := by
    simpa only [Nat.reduceAdd, hG5, hGL5, Nat.add_zero, Nat.reduceDiv] using
      (folded_carry_transition g N 5 h5N hg.2.2.2.1).1
  have hEL6 : carry e 6 = 1 := by
    simpa only [Nat.reduceAdd, hE5, hELow5, Nat.add_zero, Nat.reduceDiv] using
      (folded_carry_transition e (N + 1) 5 h5E he.2.2.2.1).1
  have hEBit5 := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 6) (Nat.sub_le (N + 1) 6)
  have hBQuot := twelve_bit_division _ hEBit5
  have hBL6 : carry b 6 = 1 := by
    simpa only [Nat.reduceAdd, hB5, hBLow5, Nat.add_zero, hBQuot] using
      (folded_carry_transition b (N + 1) 5 h5E hb.2.2.2.1).1
  have hGB6Bit := carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6)
  have hDelayMod : (8 + carry g (N - 6)) % 10 = 8 + carry g (N - 6) :=
    Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hGB6Bit 8) (by decide : 8 + 1 < 10))
  have hDelay6 : extended g N (N - 6) = 8 + carry g (N - 6) := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG5, hDelayMod] using
      folded_delay_update g N 5 h5N hg.2.2.2.1
  have hE6 : e 6 = 17 + carry g (N - 6) := by
    simpa only [hG6, hGL6, Nat.add_zero, Nat.reduceMod, hDelay6,
      ← Nat.add_assoc, Nat.reduceAdd] using
      folded_emission_overflow g N 6 h6N hcG
  have hHigh : e 6 = 17 ∨ e 6 = 18 := by
    rcases bit_cases _ hGB6Bit with hZero | hOne
    · exact Or.inl (by simpa only [hZero, Nat.add_zero] using hE6)
    · exact Or.inr (by simpa only [hOne, Nat.reduceAdd] using hE6)
  have hEB6 : b 6 = (e 6 + 1) % 10 +
      (e 6 + carry e ((N + 1) - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEL6] using
      folded_emission_no_overflow e (N + 1) 6 h6E he.2.2.2.1 hEFlat
  have hBD6 : d 6 = (b 6 + 1) % 10 +
      (b 6 + carry b ((N + 1) - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBL6] using
      folded_emission_no_overflow b (N + 1) 6 h6E hb.2.2.2.1 hBFlat
  have hDHigh := two_flat_one_high_values (e 6) (b 6) (d 6)
    (carry e ((N + 1) - 7)) (carry b ((N + 1) - 7))
    (carry_bounded e (N + 1) he.2.2.1 ((N + 1) - 7) (Nat.sub_le (N + 1) 7))
    (carry_bounded b (N + 1) hb.2.2.1 ((N + 1) - 7) (Nat.sub_le (N + 1) 7))
    hHigh hEB6 hBD6
  exact (by decide : ¬ 11 ≤ 9) (Nat.le_trans hDHigh hD6)

#print axioms physical_ten_eight_eight_upstream
#print axioms physical_ten_eight_eight_not_nine
end P196.Direct196Nongrowth.Earlier000TenEightEightPhysical
