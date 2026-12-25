import P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor

/-!
SOURCE_ONLY_NATIVE_PENDING.
A second incoming clock restriction for the accepted thirteen/five/nine entry.
The existing entry theorem retains all three fourth coefficients 6,4,9.
A growing additional predecessor can reach only its third case.
This is a conditional SAME-row restriction, not actual196 occurrence.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem growing_interior_emission
    (r : Nat → Nat) (L i : Nat) (hr : Admissible L r)
    (hi0 : 1 ≤ i) (hi : i < L) (hc : carry r L = 1) :
    nextColumns r L i =
      (r i+carry r i)%10+(r (i-1)+carry r (L-i))%10 := by
  have hidx : L-i < L := by omega
  have hiSym : L-1-(i-1) = L-i := by omega
  have hsym : r (L-i) = r (i-1) := by
    rw [← hiSym]
    exact (hr.2.2.2.1 (i-1) (by omega)).symm
  simpa only [extended, if_pos hidx, output, hsym] using
    folded_emission_overflow r L i hi hc



private theorem growing_twelve_scalar
    (x u h z : Nat) (hx : x ≤ 18) (hu : u ≤ 1)
    (hh : h ≤ 1) (hz : z ≤ 1)
    (hLow : u = (x+1)/10) (hHigh : h = (x+z)/10)
    (hEmit : 12 = (x+1)%10+(15+h)%10) :
    (x = 6 ∧ u = 0 ∧ h = 0) ∨
    (x = 15 ∧ u = 1 ∧ h = 1) := by
  have hBit : h = 0 ∨ h = 1 := by omega
  rcases hBit with hZero | hOne
  · left
    exact ⟨by omega, by omega, hZero⟩
  · right
    exact ⟨by omega, by omega, hOne⟩

private theorem growing_fourteen_scalar
    (p l x u h z : Nat) (hx : x ≤ 18) (hu : u ≤ 1)
    (hh : h ≤ 1) (hz : z ≤ 1)
    (hPrefix : (p = 6 ∧ l = 0) ∨ (p = 15 ∧ l = 1))
    (hLow : u = (x+l)/10) (hHigh : h = (x+z)/10)
    (hEmit : 14 = (x+l)%10+(p+h)%10) :
    (x = 8 ∧ u = 0 ∧ h = 0) ∨
    (x = 17 ∧ u = 1 ∧ h = 1) := by
  have hBit : h = 0 ∨ h = 1 := by omega
  rcases hPrefix with ⟨hp, hl⟩ | ⟨hp, hl⟩
  · rw [hp, hl] at hEmit
    rw [hl] at hLow
    rcases hBit with hZero | hOne
    · left
      exact ⟨by omega, by omega, hZero⟩
    · right
      exact ⟨by omega, by omega, hOne⟩
  · rw [hp, hl] at hEmit
    rw [hl] at hLow
    rcases hBit with hZero | hOne
    · left
      exact ⟨by omega, by omega, hZero⟩
    · right
      exact ⟨by omega, by omega, hOne⟩

private theorem growing_fourth_scalar
    (p l x u h z y : Nat) (hx : x ≤ 18) (hu : u ≤ 1)
    (hh : h ≤ 1) (hz : z ≤ 1)
    (hPrefix : (p = 8 ∧ l = 0) ∨ (p = 17 ∧ l = 1))
    (hLow : u = (x+l)/10) (hHigh : h = (x+z)/10)
    (hEmit : y = (x+l)%10+(p+h)%10) :
    7 ≤ y ∧ (y = 9 →
      ((x = 1 ∧ u = 0 ∧ h = 0) ∨
       (x = 10 ∧ u = 1 ∧ h = 1))) := by
  have hBit : h = 0 ∨ h = 1 := by omega
  rcases hPrefix with ⟨hp, hl⟩ | ⟨hp, hl⟩
  · rw [hp, hl] at hEmit
    rw [hl] at hLow
    rcases hBit with hZero | hOne
    · constructor
      · omega
      · intro hy
        left
        exact ⟨by omega, by omega, hZero⟩
    · constructor
      · omega
      · intro hy
        right
        exact ⟨by omega, by omega, hOne⟩
  · rw [hp, hl] at hEmit
    rw [hl] at hLow
    rcases hBit with hZero | hOne
    · constructor
      · omega
      · intro hy
        left
        exact ⟨by omega, by omega, hZero⟩
    · constructor
      · omega
      · intro hy
        right
        exact ⟨by omega, by omega, hOne⟩

/-- Exact growing-source head and carry correlations behind output6,12,14.
The fourth output is at least7; output9 has source fourth coefficient1 or10.
All quantities refer to the SAME admissible source row. -/
theorem growing_six_twelve_fourteen_prefix_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hqG : carry q L = 1)
    (h0 : nextColumns q L 0 = 6)
    (h1 : nextColumns q L 1 = 12)
    (h2 : nextColumns q L 2 = 14) :
    q 0 = 15 ∧ carry q 1 = 1 ∧
    ((q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨
     (q 1 = 15 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1)) ∧
    ((q 2 = 8 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0) ∨
     (q 2 = 17 ∧ carry q 3 = 1 ∧ carry q (L-2) = 1)) ∧
    7 ≤ nextColumns q L 3 ∧
    (nextColumns q L 3 = 9 →
      ((q 3 = 1 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨
       (q 3 = 10 ∧ carry q 4 = 1 ∧ carry q (L-3) = 1))) := by
  have hb := carry_bounded q L hq.2.2.1
  have hl1B := hb 1 (by omega)
  have hr1B := hb (L-1) (by omega)
  have hr2B := hb (L-2) (by omega)
  have hr3B := hb (L-3) (by omega)
  have hr4B := hb (L-4) (by omega)
  have hq0B := hq.2.2.1 0 (by omega)
  have hq1B := hq.2.2.1 1 (by omega)
  have hq2B := hq.2.2.1 2 (by omega)
  have hq3B := hq.2.2.1 3 (by omega)
  have hOuter := next_column_overflow_outer q L hq.1 hqG
  have hR0 : 1 = (q 0+carry q (L-1))/10 := by
    simpa only [Nat.sub_zero, hqG] using
      (folded_carry_transition q L 0 (by omega) hq.2.2.2.1).2
  have hHead : q 0 = 15 ∧ carry q 1 = 1 := by omega
  have hC1 := folded_carry_transition q L 1 (by omega) hq.2.2.2.1
  have hC2 := folded_carry_transition q L 2 (by omega) hq.2.2.2.1
  have hC3 := folded_carry_transition q L 3 (by omega) hq.2.2.2.1
  have hR1 : carry q (L-1) = (q 1+carry q (L-2))/10 := by
    simpa only [Nat.sub_sub] using hC1.2
  have hR2 : carry q (L-2) = (q 2+carry q (L-3))/10 := by
    simpa only [Nat.sub_sub] using hC2.2
  have hR3 : carry q (L-3) = (q 3+carry q (L-4))/10 := by
    simpa only [Nat.sub_sub] using hC3.2
  have hE1 := growing_interior_emission q L 1 hq (by omega) (by omega) hqG
  change nextColumns q L 1 =
    (q 1+carry q 1)%10+(q 0+carry q (L-1))%10 at hE1
  have hE2 := growing_interior_emission q L 2 hq (by omega) (by omega) hqG
  change nextColumns q L 2 =
    (q 2+carry q 2)%10+(q 1+carry q (L-2))%10 at hE2
  have hE3 := growing_interior_emission q L 3 hq (by omega) (by omega) hqG
  change nextColumns q L 3 =
    (q 3+carry q 3)%10+(q 2+carry q (L-3))%10 at hE3
  have hLow1 : carry q 2 = (q 1+1)/10 := by
    simpa only [hHead.2] using hC1.1
  have hEmit1 : 12 = (q 1+1)%10+(15+carry q (L-1))%10 := by
    simpa only [h1, hHead.1, hHead.2] using hE1
  have hFirst := growing_twelve_scalar
    (q 1) (carry q 2) (carry q (L-1)) (carry q (L-2))
    hq1B (hb 2 (by omega)) hr1B hr2B hLow1 hR1 hEmit1
  have hFirstShort : (q 1 = 6 ∧ carry q 2 = 0) ∨
      (q 1 = 15 ∧ carry q 2 = 1) := by
    rcases hFirst with ⟨hx, hl, _⟩ | ⟨hx, hl, _⟩
    · exact Or.inl ⟨hx, hl⟩
    · exact Or.inr ⟨hx, hl⟩
  have hLow2 : carry q 3 = (q 2+carry q 2)/10 := hC2.1
  have hEmit2 : 14 = (q 2+carry q 2)%10+
      (q 1+carry q (L-2))%10 := by
    simpa only [h2] using hE2
  have hSecond := growing_fourteen_scalar
    (q 1) (carry q 2) (q 2) (carry q 3)
    (carry q (L-2)) (carry q (L-3))
    hq2B (hb 3 (by omega)) hr2B hr3B hFirstShort hLow2 hR2 hEmit2
  have hSecondShort : (q 2 = 8 ∧ carry q 3 = 0) ∨
      (q 2 = 17 ∧ carry q 3 = 1) := by
    rcases hSecond with ⟨hx, hl, _⟩ | ⟨hx, hl, _⟩
    · exact Or.inl ⟨hx, hl⟩
    · exact Or.inr ⟨hx, hl⟩
  have hLow3 : carry q 4 = (q 3+carry q 3)/10 := hC3.1
  have hFourth := growing_fourth_scalar
    (q 2) (carry q 3) (q 3) (carry q 4)
    (carry q (L-3)) (carry q (L-4)) (nextColumns q L 3)
    hq3B (hb 4 (by omega)) hr3B hr4B hSecondShort hLow3 hR3 hE3
  exact ⟨hHead.1, hHead.2, hFirst, hSecond, hFourth.1, hFourth.2⟩


/-- The accepted13,5,9 entry is preserved in full. A further growing
predecessor forces exactly its6,12,14,9 branch, including the correlated
fourth output and the SAME low/reflected carry cuts. -/
theorem thirteen_five_nine_incoming_clock_split
    (q a : Nat → Nat) (Q A : Nat)
    (hq : Admissible Q q) (ha : Admissible A a) (hA : 5 ≤ A)
    (hw : nextWidth q Q = A)
    (hqa : ∀ i, i < A → nextColumns q Q i = a i)
    (h0 : nextColumns a A 0 = 13)
    (h1 : nextColumns a A 1 = 5)
    (h2 : nextColumns a A 2 = 9)
    (h3 : nextColumns a A 3 = 9 ∨ nextColumns a A 3 = 14) :
    ThirteenFiveNinePredecessorEntry a A ∧
    (carry q Q = 0 ∨
      (carry q Q = 1 ∧ a 3 = 9 ∧ nextColumns a A 3 = 9 ∧
        carry a 4 = 1 ∧ carry a (A-4) = 0)) := by
  have hEntry := thirteen_five_nine_predecessor_entry
    a A ha (by omega) h0 h1 h2 h3
  refine ⟨hEntry, ?_⟩
  by_cases hqNG : carry q Q = 0
  · exact Or.inl hqNG
  · right
    have hqb := carry_bounded q Q hq.2.2.1 Q (Nat.le_refl Q)
    have hqG : carry q Q = 1 := by omega
    have hQA : A = Q+1 := by
      simpa only [nextWidth, hqG, Nat.one_ne_zero, if_false] using hw.symm
    have hQ : 4 ≤ Q := by omega
    rcases hEntry with
      ⟨haNG, haWidth, ha0, ha1, ha2, haLow, haHigh, hFourth⟩
    have hq0 : nextColumns q Q 0 = 6 := (hqa 0 (by omega)).trans ha0
    have hq1 : nextColumns q Q 1 = 12 := (hqa 1 (by omega)).trans ha1
    have hq2 : nextColumns q Q 2 = 14 := (hqa 2 (by omega)).trans ha2
    obtain ⟨_, _, _, _, hLower, _⟩ :=
      growing_six_twelve_fourteen_prefix_profile q Q hq hQ hqG hq0 hq1 hq2
    have hq3 := hqa 3 (by omega)
    rcases hFourth with hSix | hFour | hNine
    · omega
    · omega
    · exact ⟨hqG, hNine.2.1, hNine.1, hNine.2.2.1, hNine.2.2.2⟩

#print axioms growing_six_twelve_fourteen_prefix_profile
#print axioms thirteen_five_nine_incoming_clock_split

end P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock
