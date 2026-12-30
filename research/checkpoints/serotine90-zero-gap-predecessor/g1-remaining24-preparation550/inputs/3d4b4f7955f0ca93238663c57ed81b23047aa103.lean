import P196.Direct196Nongrowth.Earlier000TenFourthOneScalars
import P196.Direct196Nongrowth.Earlier000TenElevenFifth
import P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth

/-! SOURCE_ONLY_UNCOMPILED.
Original physical G3=10,G4=1 equations and SAME ancestor refinement.
The two original growing B->S bounds are explicit in the raw interface;
the existing original21 wrapper supplies both without any new premise. -/
namespace P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenFourthOneScalars

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem physical_ten_one_fifth_ports
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hP : TenElevenFifthResult u L 10 1) :
    let v := nextColumns u L
    let r := nextColumns v L
    TenElevenFifthResult u L 10 1 ∧
    u 4 = 9 ∧ v 4 = 0 ∧ r 4 = 0 ∧
    carry u (L - 5) = 1 ∧ carry v (L - 5) = 0 ∧ carry r (L - 5) = 0 := by
  have hSaved := hP
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨_hU3, _hV3, _hR3, _hUB4, _hVB4, _hRB4,
    _hUL4, _hVL4, hRL4, _hUL5, _hVL5, _hRange, _hVBound, _hRBound,
    _hA4, _hB4, _hC4, hAB4, hBC4, hCG4, hTen, _hEleven⟩ := hP
  have hRL5 : carry r 5 = (r 4 + 1) / 10 := by
    change (r 4 + carry r 4) / 10 = (r 4 + 1) / 10
    rw [hRL4]
  have hCG4Named : 1 + 10 * carry r 5 =
      2 * r 4 + 1 + carry r (L - 5) := hCG4
  have hCGOne : 1 + 10 * ((r 4 + 1) / 10) =
      2 * r 4 + 1 + carry r (L - 5) := by
    simpa only [hRL5] using hCG4Named
  exact ⟨hSaved, ten_one_fifth_ports (u 4) (v 4) (r 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
    (hTen rfl).2
    (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5))
    hAB4 hBC4 hCGOne⟩

theorem physical_ten_one_sixth_range
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hP : TenElevenFifthResult u L 10 1) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    TenElevenFifthResult u L 10 1 ∧
    (u 5 = 9 ∨ u 5 = 10 ∨ u 5 = 11) ∧
    v 5 ≤ 4 ∧ r 5 ≤ 9 ∧
    (u 5 + 1) / 10 = 1 ∧ v 5 / 10 = 0 ∧ r 5 / 10 = 0 ∧
    v 5 + 20 = 2 * u 5 + 1 + carry u (L - 6) ∧
    r 5 = 2 * v 5 + carry v (L - 6) ∧
    g 5 = 2 * r 5 + carry r (L - 6) ∧
    g 5 + 76 = 8 * u 5 + 4 * carry u (L - 6) +
      2 * carry v (L - 6) + carry r (L - 6) ∧ g 5 ≤ 18 := by
  have hSaved := hP
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨_hSaved, _hU4, _hV4, hR4, hUB5, hVB5, hRB5⟩ :=
    physical_ten_one_fifth_ports u L hu hcU hcV0 hP
  obtain ⟨_hU3, _hV3, _hR3, _hUB4, _hVB4, _hRB4,
    _hUL4, _hVL4, hRL4, hUL5, hVL5, _hRange, _hVBound, _hRBound,
    _hA4, _hB4, _hC4, _hAB4, _hBC4, _hCG4, _hTen, _hEleven⟩ := hP
  have hRL5 : carry r 5 = 0 := by
    have hR4Named : r 4 = 0 := hR4
    have hRL4Named : carry r 4 = 1 := hRL4
    change (r 4 + carry r 4) / 10 = 0
    simp only [hR4Named, hRL4Named, Nat.reduceAdd, Nat.reduceDiv]
  have hi : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
  have hA : 1 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB5] using
      (folded_carry_transition u L 5 hi hu.2.2.2.1).2
  have hB : 0 = (v 5 + carry v (L - 6)) / 10 := by
    have hVB5Named : carry v (L - 5) = 0 := hVB5
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB5Named] using
      (folded_carry_transition v L 5 hi hv.2.2.2.1).2
  have hC : 0 = (r 5 + carry r (L - 6)) / 10 := by
    have hRB5Named : carry r (L - 5) = 0 := hRB5
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRB5Named] using
      (folded_carry_transition r L 5 hi hr.2.2.2.1).2
  have hAB : v 5 = (u 5 + 1) % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL5] using
      folded_emission_no_overflow u L 5 hi hu.2.2.2.1 hcU
  have hBC : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    have hVL5Named : carry v 5 = 0 := hVL5
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL5Named, Nat.add_zero] using
      folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hcV0
  have hCG : g 5 = r 5 % 10 + (r 5 + carry r (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRL5, Nat.add_zero] using
      folded_emission_no_overflow r L 5 hi hr.2.2.2.1 hcR0
  exact ⟨hSaved, one_zero_zero_sixth_range (u 5) (v 5) (r 5) (g 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    (hu.2.2.1 5 hi)
    (carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6))
    hA hB hC hAB hBC hCG⟩

private theorem low_twelve_source_bound
    (s q z : Nat) (hs : s ≤ 13) (hz : z ≤ 1)
    (hBack : 1 = (s + z) / 10)
    (hEmit : q = (s + 1) % 10 + (s + z) % 10) : q ≤ 8 := by
  have hs9 : 9 ≤ s := by omega
  have hLow : (s + 1) / 10 = 1 := by omega
  have hm1 := Nat.mod_add_div (s + 1) 10
  have hm2 := Nat.mod_add_div (s + z) 10
  omega

theorem physical_ten_one_ancestor_sixth
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hu : Admissible L u)
    (hJ : 6 ≤ J)
    (hHistory : AncestorHistory s q u J K L)
    (hPrior : TenElevenAncestorFifth s q u J K)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hFifth : TenElevenFifthResult u L 10 1)
    (hLower : s 4 ≤ s 5 + 10) (hUpper : s 5 ≤ s 4 + 1) :
    AncestorHistory s q u J K L ∧
    TenElevenAncestorFifth s q u J K ∧
    TenElevenFifthResult u L 10 1 ∧
    q 4 = 6 ∧ s 4 = 12 ∧ carry q (K - 4) = 0 ∧
    carry s (J - 5) = 1 ∧ carry q 5 = 0 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧
    ((u 5 = 9 ∧ q 5 = 3 ∧ s 5 = 11 ∧ carry s (J - 6) = 0) ∨
     (u 5 = 10 ∧ q 5 = 4 ∧ s 5 = 11 ∧ carry s (J - 6) = 1) ∨
     (u 5 = 11 ∧ q 5 = 5 ∧ s 5 = 12 ∧ carry s (J - 6) = 0)) := by
  have hSavedHistory := hHistory
  have hSavedPrior := hPrior
  have hSavedFifth := hFifth
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS,
    _hWidthSQ, _hWholeSQ, hQ, hS⟩ := hHistory
  have hQGrow : carry q K = 1 := hQ.1
  have hSFlat : carry s J = 0 := hS.1
  have h4K : 4 < K := by omega
  have h5K : 5 < K := by omega
  have h5J : 5 < J := by omega
  have h5L : 5 < L := by omega
  have hL6 : 6 ≤ L := by omega
  have hPorts := physical_ten_one_fifth_ports u L hu hcU hcV hFifth
  have hU4 : u 4 = 9 := hPorts.2.1
  have hSixth := physical_ten_one_sixth_range u L hu hL6 hcU hcV hcR hFifth
  have hU5Cases : u 5 = 9 ∨ u 5 = 10 ∨ u 5 = 11 := hSixth.2.1
  have hU5Lower : 9 ≤ u 5 := by omega
  have hU5Upper : u 5 ≤ 11 := by omega
  obtain ⟨_hS3, _hQ3, _hSL4, _hQL4, _hSB4, hSL5,
    _hQB4, _hFlat4, _hEmit4, hCases, _hHigh⟩ := hPrior
  have hTwo :
      (q 4 = 6 ∧ s 4 = 12 ∧ carry q (K - 4) = 0 ∧
        carry s (J - 5) = 1 ∧ carry q 5 = 0) ∨
      (q 4 = 15 ∧ s 4 = 17 ∧ carry q (K - 4) = 1 ∧
        carry s (J - 5) = 0 ∧ carry q 5 = 1) := by
    rcases hCases with h9 | h10 | h11 | h12 | h13
    · exact h9.2
    · have hOther := h10.1
      omega
    · have hOther := h11.1
      omega
    · have hOther := h12.1
      omega
    · have hOther := h13.1
      omega
  have hYBound := carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6)
  have hZBound := carry_bounded s J hs.2.2.1 (J - 6) (Nat.sub_le J 6)
  have hXBound := carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5)
  have hSBack5 : carry s (J - 5) = (s 5 + carry s (J - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition s J 5 h5J hs.2.2.2.1).2
  have hQBack5 : carry q (K - 5) = (q 5 + carry q (K - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 5 h5K hq.2.2.2.1).2
  have hSQ : q 5 = (s 5 + 1) % 10 + (s 5 + carry s (J - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSL5, hMapS 5 h5K] using
      folded_emission_no_overflow s J 5 h5J hs.2.2.2.1 hSFlat
  have hDelay5 : extended q K (K - 5) = (q 4 + carry q (K - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 4 h4K hq.2.2.2.1
  have hQU : u 5 = (q 5 + carry q 5) % 10 +
      (q 4 + carry q (K - 5)) % 10 := by
    simpa only [hDelay5, hMapQ 5 h5L] using
      folded_emission_overflow q K 5 h5K hQGrow
  refine ⟨hSavedHistory, hSavedPrior, hSavedFifth, ?_⟩
  rcases hTwo with hLow | hHigh
  · obtain ⟨hQ4, hS4, hQB4Zero, hSB5One, hQL5Zero⟩ := hLow
    have hS13 : s 5 ≤ 13 := by omega
    have hSReverse : 1 = (s 5 + carry s (J - 6)) / 10 := by
      simpa only [hSB5One] using hSBack5
    have hQ5Bound : q 5 ≤ 8 :=
      low_twelve_source_bound (s 5) (q 5) (carry s (J - 6))
        hS13 hZBound hSReverse hSQ
    have hQB5Zero : carry q (K - 5) = 0 := by omega
    have hQReverse : 0 = (q 5 + carry q (K - 6)) / 10 := by
      simpa only [hQB5Zero] using hQBack5
    have hUEmit : u 5 = q 5 % 10 + 6 := by
      simpa only [hQL5Zero, hQ4, hQB5Zero, Nat.add_zero, Nat.reduceMod] using hQU
    have hLowCases := low_twelve_ancestor_sixth_cases (u 5) (q 5) (s 5)
      (carry q (K - 6)) (carry s (J - 6)) hU5Lower hU5Upper
      (hs.2.2.1 5 h5J) hYBound hZBound hSReverse hSQ hQReverse hUEmit
    have hQ5Small : q 5 ≤ 5 := by
      rcases hLowCases with h9 | h10 | h11
      · have hq5 := h9.2.1
        omega
      · have hq5 := h10.2.1
        omega
      · have hq5 := h11.2.1
        omega
    have hQL6Zero : carry q 6 = 0 := by
      change (q 5 + carry q 5) / 10 = 0
      rw [hQL5Zero, Nat.add_zero]
      omega
    exact ⟨hQ4, hS4, hQB4Zero, hSB5One, hQL5Zero, hQB5Zero, hQL6Zero, hLowCases⟩
  · obtain ⟨hQ4, hS4, _hQB4One, hSB5Zero, hQL5One⟩ := hHigh
    have hS7 : 7 ≤ s 5 := by omega
    have hSReverse : 0 = (s 5 + carry s (J - 6)) / 10 := by
      simpa only [hSB5Zero] using hSBack5
    have hUEmit : u 5 = (q 5 + 1) % 10 + (15 + carry q (K - 5)) % 10 := by
      simpa only [hQL5One, hQ4] using hQU
    exact False.elim (high_seventeen_ancestor_impossible (u 5) (q 5) (s 5)
      (carry q (K - 5)) (carry q (K - 6)) (carry s (J - 6))
      hU5Lower hU5Upper hS7 hXBound hYBound hZBound hSReverse hSQ hQBack5 hUEmit)

#print axioms physical_ten_one_fifth_ports
#print axioms physical_ten_one_sixth_range
#print axioms physical_ten_one_ancestor_sixth
end P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical
