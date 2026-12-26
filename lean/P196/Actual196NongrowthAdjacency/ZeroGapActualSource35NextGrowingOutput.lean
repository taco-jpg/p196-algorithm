import P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds
import P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput

/-!
SOURCE_ONLY_NATIVE_PENDING.
The complete SAME source35 combined return is retained. The supplied canonical
r at k+1 determines its growing successor x at k+2. No first-hit or later
palindrome hypothesis is added, and the selected i and actual delta stay fixed.
The private forward_nine_ports declaration is copied exactly from corrected
Source35 supplier d4eae666; the canonical/prefix block is copied from bd614654.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction
open P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem forward_nine_ports
    (d r : Nat → Nat) (W i : Nat)
    (hd : Admissible W d) (hr : Admissible W r)
    (hdNG : carry d W = 0)
    (hdr : ∀ j, j < W → nextColumns d W j = r j)
    (hi3 : 3 ≤ i) (hiW : i < W)
    (hdLow3 : carry d 3 = 0)
    (hdHigh3 : carry d (W-3) = 1)
    (hrHigh3 : carry r (W-3) = 1)
    (hNines : ∀ j, 3 ≤ j → j < i → d j = 9) :
    carry d i = 0 ∧ carry d (W-i) = 1 ∧ carry r (W-i) = 1 := by
  have hRun : ∀ n, 3+n ≤ i →
      carry d (3+n) = 0 ∧ carry d (W-(3+n)) = 1 ∧
      carry r (W-(3+n)) = 1 := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [Nat.add_zero] using And.intro hdLow3 (And.intro hdHigh3 hrHigh3)
    | succ n ih =>
      intro hn
      obtain ⟨hLow, hHigh, hRHigh⟩ := ih (by omega)
      have hj : 3+n < W := by omega
      have hNine : d (3+n) = 9 := hNines (3+n) (by omega) (by omega)
      have hReflect : W-1-(3+n) = W-((3+n)+1) := by omega
      have hDBound := carry_bounded d W hd.2.2.1
        (W-((3+n)+1)) (Nat.sub_le W ((3+n)+1))
      have hDLow := (folded_carry_transition d W (3+n) hj hd.2.2.2.1).1
      rw [hNine, hLow] at hDLow
      have hLowNext : carry d ((3+n)+1) = 0 := by omega
      have hDHigh := (folded_carry_transition d W (3+n) hj hd.2.2.2.1).2
      rw [hHigh, hNine, hReflect] at hDHigh
      have hHighNext : carry d (W-((3+n)+1)) = 1 := by omega
      have hEmit := next_column_no_overflow d W (3+n) hj hd.2.2.2.1 hdNG
      rw [hdr (3+n) hj, hLowNext, hHigh, hNine, hLow, hReflect,
        hHighNext] at hEmit
      have hRNine : r (3+n) = 9 := by omega
      have hRBound := carry_bounded r W hr.2.2.1
        (W-((3+n)+1)) (Nat.sub_le W ((3+n)+1))
      have hRCell := (folded_carry_transition r W (3+n) hj hr.2.2.2.1).2
      rw [hRHigh, hRNine, hReflect] at hRCell
      have hRHighNext : carry r (W-((3+n)+1)) = 1 := by omega
      have hIndex : 3+Nat.succ n = (3+n)+1 := by omega
      simpa only [hIndex] using And.intro hLowNext (And.intro hHighNext hRHighNext)
  have hIndex : 3+(i-3) = i := by omega
  have h := hRun (i-3) (by omega)
  simpa only [hIndex] using h

theorem actual196_source35_next_growing_output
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
           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧
        (∃ x : Nat → Nat,
          Canonical (orbit 196 (k+2)) x (W+1) ∧
          Admissible (W+1) (columnSum x (W+1)) ∧
          carry (columnSum r W) W = 1 ∧
          nextWidth (columnSum r W) W = W+1 ∧
          (∀ s, s < W+1 →
            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧
          columnSum r W 0 = 10 ∧
          carry (columnSum r W) i = 1 ∧
          carry (columnSum r W) (W-i) = 1 ∧
          columnSum r W (i-1) = 9 ∧
          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧
          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧
          (columnSum v V i = 18 →
            columnSum x (W+1) i + 9 = columnSum r W i ∧
            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧
            ((columnSum d W i = 15 ∧
                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨
             (columnSum d W i = 16 ∧
                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨
             (columnSum d W i = 17 ∧
                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) := by
  obtain ⟨
    p, e, f, hp, hpa, hW12, hk18, hpNG,
    hpWidth, hpd, hpHead, hpLow, hpHigh, he, hf, hp4,
    hpLow5, hpHigh5, hOldCases, heZero, hfOne, hdNine, q, v,
    V, a, b, c, h, hW8, hk9, hqcanActual,
    hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ, hqp, hvq,
    hclock, hqHead, hqLow, hqHigh, ha, hb, hc, hh,
    hvHead, hvLow, hvHigh, hW9, hk11, hq4, hv3, hv4,
    hvLow4, hvLow5, hvHigh4, hvHigh5, hqLow5, hFifthTarget, hW12Again, hk17,
    hQHigh5Zero, hpExactNine, hpLow5Zero, i, hi5, hiV, hiNine, hState,
    hEarlier, hProfile, hiRoom, hiBeforeMiddle, hForwardProfile, hCombined⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds.actual196_source35_first_departure_combined_bounds
      k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3
  have hiW : i < W := by omega
  have hdAdm := NormalizationBridge.canonical_admissible (orbit 196 k) d W hd
  have hrAdm := NormalizationBridge.canonical_admissible (orbit 196 (k+1)) r W hr
  have hdNG : carry (columnSum d W) W = 0 :=
    NormalizationBridge.outer_small_no_overflow (columnSum d W) W hdAdm (by omega)
  have hNextCan := canonical_next_no_overflow (orbit 196 k) d W hd hdNG
  have hTime : step (orbit 196 k) = orbit 196 (k+1) := rfl
  rw [hTime] at hNextCan
  have hOutputEq : ∀ j, j < W → output (columnSum d W) j = r j :=
    value_injective (output (columnSum d W)) r W
      (fun j _ => output_bounded _ j) hr.2.1
      (hNextCan.2.2.2.trans hr.2.2.2.symm)
  have hdr : ∀ j, j < W →
      nextColumns (columnSum d W) W j = columnSum r W j := by
    intro j hj
    have hMirror : W-1-j < W := by omega
    simp only [nextColumns, hdNG, ite_true, columnSum, reflected]
    rw [hOutputEq j hj, hOutputEq (W-1-j) hMirror]
  have hdLow2 : carry (columnSum d W) 2 = 0 := by
    simp [carry, h0, h1]
  have hdLow3 : carry (columnSum d W) 3 = 0 := by
    simp [carry, h0, h1, h2]
  have hReflect2 : W-1-2 = W-3 := by omega
  have hHigh3Bound := carry_bounded (columnSum d W) W hdAdm.2.2.1
    (W-3) (Nat.sub_le W 3)
  have hForward2 := next_column_no_overflow (columnSum d W) W 2
    (by omega) hdAdm.2.2.2.1 hdNG
  rw [hdr 2 (by omega), hr2, hdLow3, h2, hdLow2, hReflect2] at hForward2
  have hdHigh3 : carry (columnSum d W) (W-3) = 1 := by omega
  have hNines : ∀ j, 3 ≤ j → j < i → columnSum d W j = 9 := by
    intro j hj3 hji
    by_cases hThree : j = 3
    · simpa only [hThree] using h3
    · by_cases hFour : j = 4
      · simpa only [hFour] using hdNine
      · exact (hEarlier j (by omega) hji).2.2.2.1
  have hDHigh2Cell :=
    (folded_carry_transition (columnSum d W) W 2 (by omega) hdAdm.2.2.2.1).2
  rw [h2, hReflect2, hdHigh3] at hDHigh2Cell
  have hdHigh2 : carry (columnSum d W) (W-2) = 0 := by omega
  have hReflect1 : W-1-1 = W-2 := by omega
  have hDHigh1Cell :=
    (folded_carry_transition (columnSum d W) W 1 (by omega) hdAdm.2.2.2.1).2
  rw [h1, hReflect1, hdHigh2] at hDHigh1Cell
  have hdHigh1 : carry (columnSum d W) (W-1) = 0 := by omega
  have hdLow0 : carry (columnSum d W) 0 = 0 := rfl
  have hdLow1 : carry (columnSum d W) 1 = 0 := by simp [carry, h0]
  have hRZeroCell := next_column_no_overflow (columnSum d W) W 0
    (by omega) hdAdm.2.2.2.1 hdNG
  rw [hdr 0 (by omega)] at hRZeroCell
  change columnSum r W 0 + 10 * (carry (columnSum d W) 1 +
      carry (columnSum d W) W) =
    2 * columnSum d W 0 + carry (columnSum d W) 0 +
      carry (columnSum d W) (W-1) at hRZeroCell
  rw [h0, hdLow1, hdNG, hdLow0, hdHigh1] at hRZeroCell
  have hRZero : columnSum r W 0 = 10 := by omega
  have hrG : carry (columnSum r W) W = 1 :=
    OverflowNormalizationNine.outer_large_overflow (columnSum r W) W hrAdm (by omega)
  have hRLow2Bound := carry_bounded (columnSum r W) W hrAdm.2.2.1 2 (by omega)
  have hRLow3Cell :=
    (folded_carry_transition (columnSum r W) W 2 (by omega) hrAdm.2.2.2.1).1
  rw [hr2] at hRLow3Cell
  change carry (columnSum r W) 3 =
    (15 + carry (columnSum r W) 2) / 10 at hRLow3Cell
  have hrLow3 : carry (columnSum r W) 3 = 1 := by omega
  have hRNines : ∀ j, 3 ≤ j → j < i → columnSum r W j = 9 := by
    intro j hj3 hji
    have hCurrent := forward_nine_ports (columnSum d W) (columnSum r W) W j
      hdAdm hrAdm hdNG hdr hj3 (by omega) hdLow3 hdHigh3 hrHigh3
      (fun s hs3 hsj => hNines s hs3 (by omega))
    have hNext := forward_nine_ports (columnSum d W) (columnSum r W) W (j+1)
      hdAdm hrAdm hdNG hdr (by omega) (by omega) hdLow3 hdHigh3 hrHigh3
      (fun s hs3 hsj => hNines s hs3 (by omega))
    have hReflect : W-1-j = W-(j+1) := by omega
    have hEmit := next_column_no_overflow (columnSum d W) W j
      (by omega) hdAdm.2.2.2.1 hdNG
    rw [hdr j (by omega), hNines j hj3 hji, hCurrent.1, hNext.1,
      hCurrent.2.1, hReflect, hNext.2.1] at hEmit
    omega
  have hRLowRun : ∀ n, 3+n ≤ i → carry (columnSum r W) (3+n) = 1 := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [Nat.add_zero] using hrLow3
    | succ n ih =>
      intro hn
      have hPreviousLow := ih (by omega)
      have hCell := (folded_carry_transition (columnSum r W) W (3+n)
        (by omega) hrAdm.2.2.2.1).1
      rw [hRNines (3+n) (by omega) (by omega), hPreviousLow] at hCell
      have hNextLow : carry (columnSum r W) ((3+n)+1) = 1 := by omega
      have hIndex : 3+Nat.succ n = (3+n)+1 := by omega
      simpa only [hIndex] using hNextLow
  have hStartFinish : 3+(i-3) = i := by omega
  have hRLow := hRLowRun (i-3) (by omega)
  rw [hStartFinish] at hRLow
  have hRPrevious : columnSum r W (i-1) = 9 :=
    hRNines (i-1) (by omega) (by omega)
  have hForwardCopy := hForwardProfile
  rcases hForwardCopy with
    ⟨hDLowI, hDHighI, hRHighI, hDepartureCases, hFourteen, hEighteen⟩
  have hDeltaBound := carry_bounded (columnSum d W) W hdAdm.2.2.1
    (W-(i+1)) (Nat.sub_le W (i+1))
  let x : Nat → Nat := extended (columnSum r W) W
  have hx : Canonical (orbit 196 (k+2)) x (W+1) := by
    have hCanonical := canonical_next_overflow (orbit 196 (k+1)) r W hr hrG
    have hTimeNext : step (orbit 196 (k+1)) = orbit 196 (k+2) := rfl
    rw [hTimeNext] at hCanonical
    exact hCanonical
  have hxAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (k+2)) x (W+1) hx
  have hRWidth : nextWidth (columnSum r W) W = W+1 := by
    simp only [nextWidth, hrG, Nat.one_ne_zero, if_false]
  have hrx : ∀ s, s < W+1 →
      nextColumns (columnSum r W) W s = columnSum x (W+1) s := by
    intro s hs
    simp only [nextColumns, hrG, Nat.one_ne_zero, if_false, x]
  have hNextBounds : columnSum v V i = 18 →
      columnSum x (W+1) i + 9 = columnSum r W i ∧
      1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧
      ((columnSum d W i = 15 ∧
          columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨
       (columnSum d W i = 16 ∧
          columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨
       (columnSum d W i = 17 ∧
          columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))) := by
    intro hVi18
    have hRanges : 15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧
        10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15 := by
      rcases hCombined with h14 | h18
      · have hVi14 := h14.1
        omega
      · exact h18.2
    have hNext := growing_output_after_nine_departure
      (columnSum r W) W i hrAdm hrG (by omega) hiW
      hRPrevious hRLow hRHighI hRanges.2.2
    rw [hrx i (by omega)] at hNext
    obtain ⟨hXEquation, hXLower, hXUpper⟩ := hNext
    obtain ⟨hQEight, hPFormula, hDFormula, hRFormula, hRLower, hRUpper⟩ :=
      hEighteen hVi18
    have hDExact : columnSum d W i =
        14 + 2 * carry (columnSum q W) (W-(i+1)) +
          carry (columnSum p W) (W-(i+1)) := hDFormula
    have hRExact : columnSum r W i =
        8 + 4 * carry (columnSum q W) (W-(i+1)) +
          2 * carry (columnSum p W) (W-(i+1)) +
          carry (columnSum d W) (W-(i+1)) := hRFormula
    have hMixed : columnSum r W i + 20 =
        2 * columnSum d W i + carry (columnSum d W) (W-(i+1)) := by omega
    have hCases : columnSum d W i = 15 ∨
        columnSum d W i = 16 ∨ columnSum d W i = 17 := by omega
    refine ⟨hXEquation, hXLower, hXUpper, ?_⟩
    rcases hCases with h15 | h16 | h17
    · exact Or.inl ⟨h15, by omega⟩
    · exact Or.inr (Or.inl ⟨h16, by omega⟩)
    · exact Or.inr (Or.inr ⟨h17, by omega⟩)
  have hNextGrowing : (∃ x : Nat → Nat,
          Canonical (orbit 196 (k+2)) x (W+1) ∧
          Admissible (W+1) (columnSum x (W+1)) ∧
          carry (columnSum r W) W = 1 ∧
          nextWidth (columnSum r W) W = W+1 ∧
          (∀ s, s < W+1 →
            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧
          columnSum r W 0 = 10 ∧
          carry (columnSum r W) i = 1 ∧
          carry (columnSum r W) (W-i) = 1 ∧
          columnSum r W (i-1) = 9 ∧
          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧
          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧
          (columnSum v V i = 18 →
            columnSum x (W+1) i + 9 = columnSum r W i ∧
            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧
            ((columnSum d W i = 15 ∧
                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨
             (columnSum d W i = 16 ∧
                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨
             (columnSum d W i = 17 ∧
                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) := by
    exact ⟨x, hx, hxAdm, hrG, hRWidth, hrx, hRZero,
      hRLow, hRHighI, hRPrevious, hRNines, hDeltaBound, hNextBounds⟩
  exact ⟨
    p, e, f, hp, hpa, hW12, hk18, hpNG,
    hpWidth, hpd, hpHead, hpLow, hpHigh, he, hf, hp4,
    hpLow5, hpHigh5, hOldCases, heZero, hfOne, hdNine, q, v,
    V, a, b, c, h, hW8, hk9, hqcanActual,
    hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ, hqp, hvq,
    hclock, hqHead, hqLow, hqHigh, ha, hb, hc, hh,
    hvHead, hvLow, hvHigh, hW9, hk11, hq4, hv3, hv4,
    hvLow4, hvLow5, hvHigh4, hvHigh5, hqLow5, hFifthTarget, hW12Again, hk17,
    hQHigh5Zero, hpExactNine, hpLow5Zero, i, hi5, hiV, hiNine, hState,
    hEarlier, hProfile, hiRoom, hiBeforeMiddle, hForwardProfile, hCombined, hNextGrowing⟩

#print axioms actual196_source35_next_growing_output

end P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput
