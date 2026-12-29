import P196.Direct196Nongrowth.Earlier000TenElevenFifth
import P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-! SOURCE_ONLY_UNCOMPILED.
The SAME retained Q -> U branch with U4=13 is a direct consumer of
the separately authored low0/reverse1 neutral-nine obstruction.
No terminal low bound or palindrome premise is used. -/
namespace P196.Direct196Nongrowth.Earlier000ElevenFifthUpperTwelve

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.GrowingZeroLowNineTail

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem thirteen_ancestor_ports
    (a q s x y z low : Nat)
    (h : TenElevenAncestorCases a q s x y z low) (ha : a = 13) :
    q = 9 ∧ y = 1 ∧ low = 0 := by
  rcases h with h9 | h10 | h11 | h12 | h13
  · have hA := h9.1
    omega
  · have hA := h10.1
    omega
  · have hA := h11.1
    omega
  · have hA := h12.1
    omega
  · obtain ⟨_ha, hq, _hs, _hx, hy, _hz, hlow⟩ := h13
    exact ⟨hq, hy, hlow⟩

/-- Retain both complete supplied ancestor contracts and append the
reverse-zero consequence on the SAME U row. -/
theorem thirteen_output_reverse_zero
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hK : 5 ≤ K)
    (hHistory : AncestorHistory s q u J K L)
    (hPorts : TenElevenAncestorFifth s q u J K)
    (hU4 : u 4 = 13) :
    AncestorHistory s q u J K L ∧
    TenElevenAncestorFifth s q u J K ∧ carry u (L - 5) = 0 := by
  have hSavedHistory := hHistory
  have hSavedPorts := hPorts
  obtain ⟨_hS3, _hQ3, _hSLow4, _hQLow4, _hSBack4, _hSLow5,
    _hQBack, _hFlat, _hEmit, hCases, _hHigh⟩ := hPorts
  obtain ⟨hQ4, hQBack5, hQLow5⟩ := thirteen_ancestor_ports
    (u 4) (q 4) (s 4) (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5) hCases hU4
  obtain ⟨_hK3, _hJ3, hLK, _hKJ, hMapQ, _hMapS,
    _hIterSQ, _hWholeSQ, hQ, _hS⟩ := hHistory
  have h4K : 4 < K := Nat.lt_of_lt_of_le (by decide : 4 < 5) hK
  have hZero := growing_zero_low_nine_output_reverse_zero q u K L 4
    hq hu hLK h4K hQ.1 hMapQ hQ4 hQLow5 hQBack5
  exact ⟨hSavedHistory, hSavedPorts, hZero⟩

private theorem eleven_upper_core
    (a b c g x y z : Nat)
    (hA : a = 11 ∨ a = 12 ∨ a = 13)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : g + 20 = 2 * c + 1 + z)
    (hNo : a = 13 → x = 0) : g ≤ 12 := by
  rcases hA with h11 | h12 | h13
  · omega
  · omega
  · have hZero := hNo h13
    omega

/-- The complete old fifth profile and the supplied SAME-row reverse-zero
implication are retained. The conclusion uses only the existing balances. -/
theorem physical_eleven_fifth_upper_twelve
    (u : Nat → Nat) (L g4 : Nat)
    (hu : Admissible L u)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hF : TenElevenFifthResult u L 11 g4)
    (hNo : u 4 = 13 → carry u (L - 5) = 0) :
    TenElevenFifthResult u L 11 g4 ∧
    (u 4 = 13 → carry u (L - 5) = 0) ∧ g4 ≤ 12 := by
  have hSaved := hF
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨_hU3, _hV3, _hR3, _hBackU4, _hBackV4, _hBackR4,
    _hLowU4, _hLowV4, _hLowR4, _hLowU5, _hLowV5, _hRange,
    _hVBound, _hRBound, _hA, _hB, _hC, hAB, hBC, hCG, _hTen, hEleven⟩ := hF
  obtain ⟨hCases, _hRLower, hLowR5⟩ := hEleven rfl
  have hBalance : g4 + 20 = 2 * r 4 + 1 + carry r (L - 5) := by
    simpa only [hLowR5, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] using hCG
  have hBound := eleven_upper_core (u 4) (v 4) (r 4) g4
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
    hCases
    (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5))
    hAB hBC hBalance hNo
  exact ⟨hSaved, hNo, hBound⟩

#print axioms thirteen_output_reverse_zero
#print axioms physical_eleven_fifth_upper_twelve
end P196.Direct196Nongrowth.Earlier000ElevenFifthUpperTwelve
