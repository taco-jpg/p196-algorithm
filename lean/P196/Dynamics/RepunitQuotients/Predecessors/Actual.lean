import P196.Dynamics.RepunitQuotients.Predecessors.Windows

/-! The finite predecessor relation is necessary for every actual X07 quotient step. -/

namespace PaperX07Predecessors

open X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass

def complementOf (q : Nat) : Nat := 10 ^ decimalLength q - q

def prefixOf (q : Nat) : Prefix := outer (decimalLength q) (complementOf q)

theorem quotient_bound (q : Nat) (hq : 0 < q) :
    quotientStep q < 2 * 10 ^ decimalLength q := by
  have hqhi := (decimalLength_bounds q hq).2.2
  have hr := paddedReverse_lt (decimalLength q) (10 ^ decimalLength q - q)
  unfold quotientStep
  omega

theorem quotient_length_growth (q : Nat) (hq : 0 < q) :
    decimalLength q ≤ decimalLength (quotientStep q) ∧
      decimalLength (quotientStep q) ≤ decimalLength q + 1 := by
  have hgt := quotientStep_gt q
  obtain ⟨hm, hlo, hhi⟩ := decimalLength_bounds q hq
  obtain ⟨hm', hlo', hhi'⟩ := decimalLength_bounds (quotientStep q) (by omega)
  have hqmax := quotient_bound q hq
  have hH : 0 < 10 ^ decimalLength q := Nat.pow_pos (by decide)
  constructor
  · by_cases hn : decimalLength q ≤ decimalLength (quotientStep q)
    · exact hn
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 10)
        (show decimalLength (quotientStep q) ≤ decimalLength q - 1 by omega)
      omega
  · by_cases hn : decimalLength (quotientStep q) ≤ decimalLength q + 1
    · exact hn
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 10)
        (show decimalLength q + 1 ≤ decimalLength (quotientStep q) - 1 by omega)
      rw [Nat.pow_succ] at hp
      omega

theorem complement_strict_leading (q : Nat) (hq : 0 < q) (hc : q % 9 = 2) :
    complementOf q < 9 * 10 ^ (decimalLength q - 1) := by
  have hm := (decimalLength_bounds q hq).1
  have hlo := decimalLength_strict_lower q hq hc
  have hp0 : 0 < 10 ^ (decimalLength q - 1) := Nat.pow_pos (by decide)
  have hp : 10 ^ decimalLength q = 10 * 10 ^ (decimalLength q - 1) := by
    rw [show decimalLength q = (decimalLength q - 1) + 1 by omega, Nat.pow_succ]
    simp [Nat.mul_comm, show decimalLength q - 1 + 1 - 1 = decimalLength q - 1 by omega]
  unfold complementOf
  rw [hp]
  omega

theorem actual_step_precedes (q : Nat) (hq : 0 < q) (hc : q % 9 = 2)
    (hm : 4 ≤ decimalLength q) : Precedes (prefixOf q) (prefixOf (quotientStep q)) := by
  have hA : complementOf q < 10 ^ decimalLength q := by
    have hp0 : 0 < 10 ^ decimalLength q := Nat.pow_pos (by decide)
    unfold complementOf
    omega
  have hvalid : Valid (prefixOf q) :=
    outer_valid (decimalLength q) (complementOf q) hm (complement_strict_leading q hq hc)
  have hgt := quotientStep_gt q
  have hq' : 0 < quotientStep q := by omega
  have hc' := quotientStep_mod9 q hq hc
  have hmax := quotient_bound q hq
  have hl := quotient_length_growth q hq
  have hqhi := (decimalLength_bounds q hq).2.2
  have hqhi' := (decimalLength_bounds (quotientStep q) hq').2.2
  have hqlo' := decimalLength_strict_lower (quotientStep q) hq' hc'
  have hstep : quotientStep q = q + 1 + paddedReverse (decimalLength q) (complementOf q) := rfl
  have hAlen : complementOf q + q = 10 ^ decimalLength q := by unfold complementOf; omega
  have hClen : complementOf (quotientStep q) + quotientStep q =
      10 ^ decimalLength (quotientStep q) := by unfold complementOf; omega
  refine ⟨hvalid, ?_⟩
  by_cases heq : decimalLength (quotientStep q) = decimalLength q
  · have hb : (complementOf (quotientStep q) : Int) +
        paddedReverse (decimalLength q) (complementOf q) + 1 =
        (complementOf q : Int) + 9 * (10 ^ decimalLength q : Nat) * bit false := by
      rw [heq] at hClen
      simp only [bit, Bool.false_eq_true, if_false, Int.mul_zero, Int.add_zero]
      omega
    have hC : complementOf (quotientStep q) < 10 ^ decimalLength q := by
      rw [heq] at hClen
      omega
    obtain ⟨b, hwin⟩ := numeric_window (decimalLength q) (complementOf q)
      (complementOf (quotientStep q)) hm hA false hb hC
    refine ⟨false, b, ?_⟩
    simpa only [prefixOf, heq, Bool.false_eq_true, if_false, Nat.add_zero] using hwin
  · have hlen : decimalLength (quotientStep q) = decimalLength q + 1 := by omega
    have hpower : 10 ^ decimalLength (quotientStep q) = 10 * 10 ^ decimalLength q := by
      rw [hlen, Nat.pow_succ, Nat.mul_comm]
    have hlo : 10 ^ decimalLength q < quotientStep q := by
      rwa [hlen, Nat.add_sub_cancel] at hqlo'
    have hb : (complementOf (quotientStep q) : Int) +
        paddedReverse (decimalLength q) (complementOf q) + 1 =
        (complementOf q : Int) + 9 * (10 ^ decimalLength q : Nat) * bit true := by
      rw [hpower] at hClen
      simp only [bit, if_true, Int.mul_one]
      omega
    have hC : 8 * 10 ^ decimalLength q ≤ complementOf (quotientStep q) ∧
        complementOf (quotientStep q) < 9 * 10 ^ decimalLength q := by
      rw [hpower] at hClen
      omega
    obtain ⟨b, hwin⟩ := numeric_window (decimalLength q) (complementOf q)
      (complementOf (quotientStep q)) hm hA true hb hC
    refine ⟨true, b, ?_⟩
    simpa only [prefixOf, hlen, if_true] using hwin

theorem actual_guarded_step_precedes (h q : Nat) (hg : Guarded h q)
    (hm : 4 ≤ decimalLength q) : Precedes (prefixOf q) (prefixOf (quotientStep q)) :=
  actual_step_precedes q hg.1 hg.2.2 hm

end PaperX07Predecessors
