import P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction
import P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts

/-! SOURCE_ONLY_NATIVE_PENDING.
The complete supplied-forward history and its actual free delta are retained.
The SAME first-departure tuple is refined by the next physical cell.
No global source35 selector, occurrence, or branch exclusion is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction
open P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_source35_first_departure_combined_bounds
    (k : Nat) (d : Nat → Nat) (W : Nat)
    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (h0 : columnSum d W 0 = 5)
    (h1 : columnSum d W 1 = 2)
    (h2 : columnSum d W 2 = 7)
    (h3 : columnSum d W 3 = 9)
    (r : Nat → Nat)
    (hr : Canonical (orbit 196 (k+1)) r W)
    (hr2 : columnSum r W 2 = 15)
    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :
    ∃ (p : Nat → Nat) (e f : Nat),
      Canonical (orbit 196 (k-1)) p W ∧
      Admissible W (columnSum p W) ∧
      12 ≤ W ∧ 18 ≤ k ∧
      carry (columnSum p W) W = 0 ∧
      nextWidth (columnSum p W) W = W ∧
      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧
      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =
        [2, 11, 3, 4] ∧
      [carry (columnSum p W) 0, carry (columnSum p W) 1,
        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =
        [0, 0, 1, 0, 0] ∧
      [carry (columnSum p W) W, carry (columnSum p W) (W-1),
        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),
        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧
      e ≤ 1 ∧ f ≤ 1 ∧
      columnSum p W 4 = 9+e ∧
      carry (columnSum p W) 5 = e ∧
      carry (columnSum p W) (W-5) = f ∧
      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨
       (e = 1 ∧ columnSum d W 4 = f)) ∧
      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧
    ∃ (q v : Nat → Nat) (V a b c h : Nat),
      8 ≤ W ∧ 9 ≤ (k-1) ∧
      Canonical (orbit 196 (k-2)) q W ∧
      Canonical (orbit 196 (k-3)) v V ∧
      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧
      V+1 = W ∧
      nextWidth (columnSum q W) W = W ∧
      nextWidth (columnSum v V) V = W ∧
      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧
      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧
      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧
      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧
      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,
        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧
      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),
        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =
        [10, 4+9*a, 7+9*b, 4+9*c] ∧
      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,
        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧
      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),
        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧
      9 ≤ W ∧ 11 ≤ (k-1) ∧
      columnSum q W 4 = 14 ∧
      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧
      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧
      carry (columnSum v V) (V-4) = 1 ∧
      carry (columnSum v V) (V-5) = 1 ∧
      carry (columnSum q W) 5 = 1 ∧
      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧
        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧
      12 ≤ W ∧ 17 ≤ (k-1) ∧
      carry (columnSum q W) (W-5) = 0 ∧
      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧
      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧
        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧
        (∀ j, 5 ≤ j → j < i →
          NineCorridorColumn (columnSum v V) (columnSum q W)
            (columnSum p W) (columnSum d W) V W j) ∧
        FirstDepartureProfile (columnSum v V) (columnSum q W)
          (columnSum p W) (columnSum d W) V W i ∧
        i+4 < V ∧ 2*i < V ∧
        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)
          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧
        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨
         (columnSum v V i = 18 ∧
           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧
           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) := by
  obtain ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd,
    hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases,
    heZero, hfOne, hdNine,
    q, v, V, a, b, c, h, hW8, hk9,
    hqcanActual, hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ,
    hqp, hvq, hclock, hqHead, hqLow, hqHigh,
    ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11,
    hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5,
    hqLow5, hFifthTarget, hW12Again, hk17,
    hQHigh5Zero, hpExactNine, hpLow5Zero,
    i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle, hForwardProfile⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction.actual196_source35_first_departure_fourteen_or_eighteen
      k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3
  have hForwardCopy := hForwardProfile
  rcases hForwardCopy with
    ⟨hDLowI, hDHighI, hRHighI, hDepartureCases, hFourteen, hEighteen⟩
  have hCombined :
      (columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨
      (columnSum v V i = 18 ∧
        15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧
        10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15) := by
    rcases hDepartureCases with hVi14 | hVi18
    · rcases hFourteen hVi14 with
        ⟨hQFour, hPNine, hAlphaZero, hBetaOne, hDNine, hRNine⟩
      exact Or.inl ⟨hVi14, hDNine, hRNine⟩
    · have hClockCopy := hclock
      rcases hClockCopy with ⟨_, _, _, hvG, hqNG, _⟩
      obtain ⟨hPortSum, hDLower, hDUpper⟩ :=
        eighteen_departure_reflected_ports_nonzero
          (columnSum v V) (columnSum q W) (columnSum p W) (columnSum d W)
          V W i hvAdm hqAdm hpa hvG hqNG hpNG hVQ hvq hqp hpd
          (by omega) hState hProfile hVi18
      rcases hEighteen hVi18 with
        ⟨hQEight, hPFormula, hDFormula, hRFormula, hRLower, hRUpper⟩
      have hRExact :
          columnSum r W i =
            8 + 4 * carry (columnSum q W) (W-(i+1)) +
              2 * carry (columnSum p W) (W-(i+1)) +
              carry (columnSum d W) (W-(i+1)) := hRFormula
      have hRLowerTen : 10 ≤ columnSum r W i := by omega
      exact Or.inr ⟨hVi18, hDLower, hDUpper, hRLowerTen, hRUpper⟩
  exact ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd,
    hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases,
    heZero, hfOne, hdNine,
    q, v, V, a, b, c, h, hW8, hk9,
    hqcanActual, hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ,
    hqp, hvq, hclock, hqHead, hqLow, hqHigh,
    ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11,
    hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5,
    hqLow5, hFifthTarget, hW12Again, hk17,
    hQHigh5Zero, hpExactNine, hpLow5Zero,
    i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle, hForwardProfile, hCombined⟩

#print axioms actual196_source35_first_departure_combined_bounds

end P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds
