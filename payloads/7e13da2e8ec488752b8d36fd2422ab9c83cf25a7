import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
Exact local inverses of the two nongrowing twelfth prefixes.
All arithmetic tactics are confined to helpers over opaque Nat values.
No actual orbit row, invariant membership, or accepted dependency is rebuilt.
-/
namespace Direct196Overflow.AZeroThirteenthIncomingCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_indices (K : Nat) (hK : 3 ≤ K) :
    0 < K ∧ 1 < K ∧ 2 < K ∧ 1 ≤ K ∧ 2 ≤ K ∧ 3 ≤ K ∧
      K - 1 - 1 = K - 2 ∧ K - 1 - 2 = K - 3 ∧
      K - 1 + 1 = K ∧ K - 2 + 1 = K - 1 := by
  omega

private theorem scalar_one_of_nonzero (n : Nat) (h : n ≤ 1) (hn : ¬ n = 0) :
    n = 1 := by
  omega

private theorem scalar_ng_two (q low high digit : Nat)
    (hh : high ≤ 1)
    (he : 2 + 10 * low = 2 * q + high)
    (hf : digit + 10 * low = q) :
    q = 1 ∧ low = 0 ∧ high = 0 := by
  omega

private theorem scalar_ng_four (q low high digit : Nat)
    (hh : high ≤ 1)
    (he : 4 + 10 * low = 2 * q + high)
    (hf : digit + 10 * low = q) :
    q = 2 ∧ low = 0 ∧ high = 0 := by
  omega

private theorem scalar_ng_seventeen (q low high digit reflected : Nat)
    (hh : high ≤ 1) (hr : reflected ≤ 9)
    (he : 17 + 10 * low = 2 * q + high)
    (hf : digit + 10 * low = q)
    (hb : reflected = q + high) :
    q = 8 ∧ low = 0 ∧ high = 1 := by
  omega

private theorem scalar_ng_seven_left (q low high digit : Nat)
    (hh : high ≤ 1)
    (he : 7 + 10 * low = 2 * q + high)
    (hf : digit + 10 * low = q) :
    q = 3 ∧ low = 0 ∧ high = 1 := by
  omega

private theorem scalar_ng_seven_right (q low high digit reflected : Nat)
    (hl : low ≤ 1) (hh : high ≤ 1)
    (hd : digit ≤ 9) (hr : reflected ≤ 9)
    (he : 7 + 10 * (low + 1) = 2 * q + high)
    (hf : digit + 10 * low = q)
    (hb : reflected + 10 = q + high) :
    q = 13 ∧ low = 1 ∧ high = 1 := by
  rcases (show low = 0 ∨ low = 1 by omega) with h0 | h1
  · omega
  · omega

private theorem scalar_growing_two_head (q low high reflected : Nat)
    (hl : low ≤ 1) (hh : high ≤ 1)
    (he : 2 + 10 * low = q + 1)
    (hb : reflected + 10 = q + high) :
    q = 11 ∧ low = 1 := by
  omega

private theorem scalar_growing_four_seventeen_impossible
    (q1 q2 low2 low3 high1 high2 reflected1 digit2 : Nat)
    (hl2 : low2 ≤ 1) (hh1 : high1 ≤ 1) (hh2 : high2 ≤ 1)
    (hr1 : reflected1 ≤ 9) (hd2 : digit2 ≤ 9)
    (he1 : 4 + 10 * (low2 + 1) = q1 + 11 + 1 + high1)
    (hb1 : reflected1 + 10 * high1 = q1 + high2)
    (he2 : 17 + 10 * (low3 + high1) = q2 + q1 + low2 + high2)
    (hf2 : digit2 + 10 * low3 = q2 + low2) : False := by
  rcases (show low2 = 0 ∨ low2 = 1 by omega) with h0 | h1
  · have hBack : high1 = 0 := by omega
    omega
  · have hBack : high1 = 1 := by omega
    omega

private theorem scalar_growing_seven_seven
    (q1 q2 low2 low3 high1 high2 high3 reflected1 reflected2 : Nat)
    (hl2 : low2 ≤ 1) (hl3 : low3 ≤ 1)
    (hh1 : high1 ≤ 1) (hh2 : high2 ≤ 1) (hh3 : high3 ≤ 1)
    (hr1 : reflected1 ≤ 9) (hr2 : reflected2 ≤ 9)
    (he1 : 7 + 10 * (low2 + 1) = q1 + 11 + 1 + high1)
    (hb1 : reflected1 + 10 * high1 = q1 + high2)
    (he2 : 7 + 10 * (low3 + high1) = q2 + q1 + low2 + high2)
    (hb2 : reflected2 + 10 * high2 = q2 + high3) :
    ((q1 = 5 ∧ low2 = 0 ∧ high1 = 0) ∨
      (q1 = 14 ∧ low2 = 1 ∧ high1 = 1)) ∧
    ((q2 = 2 ∧ low3 = 0 ∧ high2 = 0) ∨
      (q2 = 11 ∧ low3 = 1 ∧ high2 = 1)) := by
  have hSame1 : low2 = high1 := by
    rcases (show low2 = 0 ∨ low2 = 1 by omega) with h0 | h1 <;> omega
  have hReduced : q2 + high2 = 2 + 10 * low3 := by omega
  have hSame2 : low3 = high2 := by
    rcases (show low3 = 0 ∨ low3 = 1 by omega) with h0 | h1 <;> omega
  constructor
  · rcases (show low2 = 0 ∨ low2 = 1 by omega) with h0 | h1
    · exact Or.inl ⟨by omega, h0, by omega⟩
    · exact Or.inr ⟨by omega, h1, by omega⟩
  · rcases (show low3 = 0 ∨ low3 = 1 by omega) with h0 | h1
    · exact Or.inl ⟨by omega, h0, by omega⟩
    · exact Or.inr ⟨by omega, h1, by omega⟩

/-- A predecessor of [2,4,17] is necessarily nongrowing [1,2,8],
with all six first-three low/reflected carry ports fixed. -/
theorem incoming_two_four_seventeen
    (q : Nat → Nat) (K : Nat)
    (hb : ∀ i, i < K → q i ≤ 18)
    (hs : ∀ i, i < K → q i = q (K - 1 - i))
    (hK : 3 ≤ K)
    (h0 : nextColumns q K 0 = 2) (h1 : nextColumns q K 1 = 4)
    (h2 : nextColumns q K 2 = 17) :
    carry q K = 0 ∧ q 0 = 1 ∧ q 1 = 2 ∧ q 2 = 8 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
      carry q (K - 1) = 0 ∧ carry q (K - 2) = 0 ∧
      carry q (K - 3) = 1 := by
  obtain ⟨hk0,hk1,hk2,hl1,hl2,hl3,hi1,hi2,hg1,hg2⟩ :=
    scalar_indices K hK
  have hc0 : carry q 0 = 0 := rfl
  have hBound := carry_bounded q K hb
  have hEnd := hBound K (Nat.le_refl K)
  have hL1 := hBound 1 hl1
  have hL2 := hBound 2 hl2
  have hH1 := hBound (K - 1) (Nat.sub_le K 1)
  have hH2 := hBound (K - 2) (Nat.sub_le K 2)
  have hH3 := hBound (K - 3) (Nat.sub_le K 3)
  have f0 := column_equation q 0
  have f1 := column_equation q 1
  have f2 := column_equation q 2
  have b0 := back_column_equation q K 0 hs hk0
  have b1 := back_column_equation q K 1 hs hk1
  have b2 := back_column_equation q K 2 hs hk2
  simp only [Nat.zero_add,hc0,Nat.add_zero] at f0
  simp only [Nat.reduceAdd] at f1 f2
  simp only [backOutput,backCarry,Nat.sub_zero,Nat.zero_add] at b0
  simp only [backOutput,backCarry,Nat.reduceAdd,hi1] at b1
  simp only [backOutput,backCarry,Nat.reduceAdd,hi2] at b2
  by_cases hNG : carry q K = 0
  · have e0 := next_column_no_overflow q K 0 hk0 hs hNG
    have e1 := next_column_no_overflow q K 1 hk1 hs hNG
    have e2 := next_column_no_overflow q K 2 hk2 hs hNG
    simp only [Nat.zero_add,Nat.sub_zero,hNG,hc0,Nat.add_zero,h0] at e0
    simp only [Nat.reduceAdd,hi1,h1] at e1
    simp only [Nat.reduceAdd,hi2,h2] at e2
    obtain ⟨hq0,hLow1,hHigh1⟩ :=
      scalar_ng_two (q 0) (carry q 1) (carry q (K - 1))
        (output q 0) hH1 e0 f0
    obtain ⟨hq1,hLow2,hHigh2⟩ :=
      scalar_ng_four (q 1) (carry q 2) (carry q (K - 2))
        (output q 1) hH2
        (by simpa only [hLow1,hHigh1,Nat.add_zero] using e1)
        (by simpa only [hLow1,Nat.add_zero] using f1)
    obtain ⟨hq2,hLow3,hHigh3⟩ :=
      scalar_ng_seventeen (q 2) (carry q 3) (carry q (K - 3))
        (output q 2) (output q (K - 3)) hH3
        (output_bounded q (K - 3))
        (by simpa only [hLow2,hHigh2,Nat.add_zero] using e2)
        (by simpa only [hLow2,Nat.add_zero] using f2)
        (by simpa only [hHigh2,Nat.mul_zero,Nat.add_zero] using b2)
    exact ⟨hNG,hq0,hq1,hq2,hLow1,hLow2,hLow3,hHigh1,hHigh2,hHigh3⟩
  · have hG := scalar_one_of_nonzero (carry q K) hEnd hNG
    have e0 := next_column_overflow_outer q K hk0 hG
    have e1 := next_column_overflow_interior q K 1 (by decide) hk1 hs hG
    have e2 := next_column_overflow_interior q K 2 (by decide) hk2 hs hG
    simp only [h0] at e0
    simp only [Nat.reduceAdd,Nat.reduceSub,hg1,hG,h1] at e1
    simp only [Nat.reduceAdd,Nat.reduceSub,hg2,h2] at e2
    obtain ⟨hq0,hLow1⟩ :=
      scalar_growing_two_head (q 0) (carry q 1) (carry q (K - 1))
        (output q (K - 1)) hL1 hH1 e0
        (by simpa only [hG,Nat.mul_one] using b0)
    exact False.elim
      (scalar_growing_four_seventeen_impossible
        (q 1) (q 2) (carry q 2) (carry q 3)
        (carry q (K - 1)) (carry q (K - 2))
        (output q (K - 2)) (output q 2)
        hL2 hH1 hH2 (output_bounded q (K - 2)) (output_bounded q 2)
        (by simpa only [hq0,hLow1] using e1) b1 e2 f2)

/-- Before any actual-orbit invariant is used, [2,7,7] has one
nongrowing predecessor and four correlated growing predecessor profiles.
No value is asserted for the growing branch's third reflected carry. -/
theorem incoming_two_seven_seven
    (q : Nat → Nat) (K : Nat)
    (hb : ∀ i, i < K → q i ≤ 18)
    (hs : ∀ i, i < K → q i = q (K - 1 - i))
    (hK : 3 ≤ K)
    (h0 : nextColumns q K 0 = 2) (h1 : nextColumns q K 1 = 7)
    (h2 : nextColumns q K 2 = 7) :
    (carry q K = 0 ∧ q 0 = 1 ∧ q 1 = 3 ∧ q 2 = 13 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
      carry q (K - 1) = 0 ∧ carry q (K - 2) = 1 ∧
      carry q (K - 3) = 1) ∨
    (carry q K = 1 ∧ q 0 = 11 ∧ carry q 1 = 1 ∧
      ((q 1 = 5 ∧ carry q 2 = 0 ∧ carry q (K - 1) = 0) ∨
        (q 1 = 14 ∧ carry q 2 = 1 ∧ carry q (K - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (K - 2) = 0) ∨
        (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (K - 2) = 1))) := by
  obtain ⟨hk0,hk1,hk2,hl1,hl2,hl3,hi1,hi2,hg1,hg2⟩ :=
    scalar_indices K hK
  have hc0 : carry q 0 = 0 := rfl
  have hBound := carry_bounded q K hb
  have hEnd := hBound K (Nat.le_refl K)
  have hL1 := hBound 1 hl1
  have hL2 := hBound 2 hl2
  have hL3 := hBound 3 hl3
  have hH1 := hBound (K - 1) (Nat.sub_le K 1)
  have hH2 := hBound (K - 2) (Nat.sub_le K 2)
  have hH3 := hBound (K - 3) (Nat.sub_le K 3)
  have f0 := column_equation q 0
  have f1 := column_equation q 1
  have f2 := column_equation q 2
  have b0 := back_column_equation q K 0 hs hk0
  have b1 := back_column_equation q K 1 hs hk1
  have b2 := back_column_equation q K 2 hs hk2
  simp only [Nat.zero_add,hc0,Nat.add_zero] at f0
  simp only [Nat.reduceAdd] at f1 f2
  simp only [backOutput,backCarry,Nat.sub_zero,Nat.zero_add] at b0
  simp only [backOutput,backCarry,Nat.reduceAdd,hi1] at b1
  simp only [backOutput,backCarry,Nat.reduceAdd,hi2] at b2
  by_cases hNG : carry q K = 0
  · have e0 := next_column_no_overflow q K 0 hk0 hs hNG
    have e1 := next_column_no_overflow q K 1 hk1 hs hNG
    have e2 := next_column_no_overflow q K 2 hk2 hs hNG
    simp only [Nat.zero_add,Nat.sub_zero,hNG,hc0,Nat.add_zero,h0] at e0
    simp only [Nat.reduceAdd,hi1,h1] at e1
    simp only [Nat.reduceAdd,hi2,h2] at e2
    obtain ⟨hq0,hLow1,hHigh1⟩ :=
      scalar_ng_two (q 0) (carry q 1) (carry q (K - 1))
        (output q 0) hH1 e0 f0
    obtain ⟨hq1,hLow2,hHigh2⟩ :=
      scalar_ng_seven_left (q 1) (carry q 2) (carry q (K - 2))
        (output q 1) hH2
        (by simpa only [hLow1,hHigh1,Nat.add_zero] using e1)
        (by simpa only [hLow1,Nat.add_zero] using f1)
    obtain ⟨hq2,hLow3,hHigh3⟩ :=
      scalar_ng_seven_right (q 2) (carry q 3) (carry q (K - 3))
        (output q 2) (output q (K - 3)) hL3 hH3
        (output_bounded q 2) (output_bounded q (K - 3))
        (by simpa only [hLow2,hHigh2,Nat.add_zero] using e2)
        (by simpa only [hLow2,Nat.add_zero] using f2)
        (by simpa only [hHigh2,Nat.mul_one] using b2)
    exact Or.inl
      ⟨hNG,hq0,hq1,hq2,hLow1,hLow2,hLow3,hHigh1,hHigh2,hHigh3⟩
  · have hG := scalar_one_of_nonzero (carry q K) hEnd hNG
    have e0 := next_column_overflow_outer q K hk0 hG
    have e1 := next_column_overflow_interior q K 1 (by decide) hk1 hs hG
    have e2 := next_column_overflow_interior q K 2 (by decide) hk2 hs hG
    simp only [h0] at e0
    simp only [Nat.reduceAdd,Nat.reduceSub,hg1,hG,h1] at e1
    simp only [Nat.reduceAdd,Nat.reduceSub,hg2,h2] at e2
    obtain ⟨hq0,hLow1⟩ :=
      scalar_growing_two_head (q 0) (carry q 1) (carry q (K - 1))
        (output q (K - 1)) hL1 hH1 e0
        (by simpa only [hG,Nat.mul_one] using b0)
    have hRows :=
      scalar_growing_seven_seven
        (q 1) (q 2) (carry q 2) (carry q 3)
        (carry q (K - 1)) (carry q (K - 2)) (carry q (K - 3))
        (output q (K - 2)) (output q (K - 3))
        hL2 hL3 hH1 hH2 hH3
        (output_bounded q (K - 2)) (output_bounded q (K - 3))
        (by simpa only [hq0,hLow1] using e1) b1 e2 b2
    exact Or.inr ⟨hG,hq0,hLow1,hRows.1,hRows.2⟩

#print axioms incoming_two_four_seventeen
#print axioms incoming_two_seven_seven

end Direct196Overflow.AZeroThirteenthIncomingCore
