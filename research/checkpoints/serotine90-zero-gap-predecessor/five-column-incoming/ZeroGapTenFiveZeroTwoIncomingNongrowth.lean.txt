import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
Two exact nongrowing inverse-prefix lemmas for the retained pumped u word.
The first preserves the actual source coefficients and carry identities.
The second rejects another nongrowing incoming row. Growing cases are separate.
No census, chosen canonical split, or actual196 occurrence is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem cell_ten_zero_zero
    (x nextLow nextHigh : Nat)
    (hx : x ≤ 18) (hLowBit : nextLow ≤ 1) (hHighBit : nextHigh ≤ 1)
    (hLow : nextLow = (x+0)/10)
    (hHigh : 0 = (x+nextHigh)/10)
    (hEmit : 10 = (x+0)%10+(x+nextHigh)%10) :
    x = 5 ∧ nextLow = 0 ∧ nextHigh = 0 := by
  have hLowCases : nextLow = 0 ∨ nextLow = 1 := by omega
  have hHighCases : nextHigh = 0 ∨ nextHigh = 1 := by omega
  rcases hLowCases with hLow0 | hLow1
  · rcases hHighCases with hHigh0 | hHigh1
    · exact ⟨by omega, hLow0, hHigh0⟩
    · omega
  · rcases hHighCases with hHigh0 | hHigh1
    · omega
    · omega

private theorem cell_five_zero_zero
    (x nextLow nextHigh : Nat)
    (hx : x ≤ 18) (hLowBit : nextLow ≤ 1) (hHighBit : nextHigh ≤ 1)
    (hLow : nextLow = (x+0)/10)
    (hHigh : 0 = (x+nextHigh)/10)
    (hEmit : 5 = (x+0)%10+(x+nextHigh)%10) :
    x = 2 ∧ nextLow = 0 ∧ nextHigh = 1 := by
  have hLowCases : nextLow = 0 ∨ nextLow = 1 := by omega
  have hHighCases : nextHigh = 0 ∨ nextHigh = 1 := by omega
  rcases hLowCases with hLow0 | hLow1
  · rcases hHighCases with hHigh0 | hHigh1
    · omega
    · exact ⟨by omega, hLow0, hHigh1⟩
  · rcases hHighCases with hHigh0 | hHigh1
    · omega
    · omega

private theorem cell_zero_zero_one
    (x nextLow nextHigh : Nat)
    (hx : x ≤ 18) (hLowBit : nextLow ≤ 1) (hHighBit : nextHigh ≤ 1)
    (hLow : nextLow = (x+0)/10)
    (hHigh : 1 = (x+nextHigh)/10)
    (hEmit : 0 = (x+0)%10+(x+nextHigh)%10) :
    x = 10 ∧ nextLow = 1 ∧ nextHigh = 0 := by
  have hLowCases : nextLow = 0 ∨ nextLow = 1 := by omega
  have hHighCases : nextHigh = 0 ∨ nextHigh = 1 := by omega
  rcases hLowCases with hLow0 | hLow1
  · rcases hHighCases with hHigh0 | hHigh1
    · omega
    · omega
  · rcases hHighCases with hHigh0 | hHigh1
    · exact ⟨by omega, hLow1, hHigh0⟩
    · omega

private theorem cell_nine_one_zero
    (x nextLow nextHigh : Nat)
    (hx : x ≤ 18) (hLowBit : nextLow ≤ 1) (hHighBit : nextHigh ≤ 1)
    (hLow : nextLow = (x+1)/10)
    (hHigh : 0 = (x+nextHigh)/10)
    (hEmit : 9 = (x+1)%10+(x+nextHigh)%10) :
    (x = 4 ∧ nextLow = 0 ∧ nextHigh = 0) ∨ (x = 9 ∧ nextLow = 1 ∧ nextHigh = 0) := by
  have hLowCases : nextLow = 0 ∨ nextLow = 1 := by omega
  have hHighCases : nextHigh = 0 ∨ nextHigh = 1 := by omega
  rcases hLowCases with hLow0 | hLow1
  · rcases hHighCases with hHigh0 | hHigh1
    · exact Or.inl ⟨by omega, hLow0, hHigh0⟩
    · omega
  · rcases hHighCases with hHigh0 | hHigh1
    · exact Or.inr ⟨by omega, hLow1, hHigh0⟩
    · omega

private theorem cell_zero_zero_zero
    (x nextLow nextHigh : Nat)
    (hx : x ≤ 18) (hLowBit : nextLow ≤ 1) (hHighBit : nextHigh ≤ 1)
    (hLow : nextLow = (x+0)/10)
    (hHigh : 0 = (x+nextHigh)/10)
    (hEmit : 0 = (x+0)%10+(x+nextHigh)%10) :
    x = 0 ∧ nextLow = 0 ∧ nextHigh = 0 := by
  have hLowCases : nextLow = 0 ∨ nextLow = 1 := by omega
  have hHighCases : nextHigh = 0 ∨ nextHigh = 1 := by omega
  rcases hLowCases with hLow0 | hLow1
  · rcases hHighCases with hHigh0 | hHigh1
    · exact ⟨by omega, hLow0, hHigh0⟩
    · omega
  · rcases hHighCases with hHigh0 | hHigh1
    · omega
    · omega

private theorem cell_zero_one_zero
    (x nextLow nextHigh : Nat)
    (hx : x ≤ 18) (hLowBit : nextLow ≤ 1) (hHighBit : nextHigh ≤ 1)
    (hLow : nextLow = (x+1)/10)
    (hHigh : 0 = (x+nextHigh)/10)
    (hEmit : 0 = (x+1)%10+(x+nextHigh)%10) :
    False := by
  have hLowCases : nextLow = 0 ∨ nextLow = 1 := by omega
  have hHighCases : nextHigh = 0 ∨ nextHigh = 1 := by omega
  rcases hLowCases with hLow0 | hLow1
  · rcases hHighCases with hHigh0 | hHigh1
    · omega
    · omega
  · rcases hHighCases with hHigh0 | hHigh1
    · omega
    · omega

private theorem cell_two_zero_one
    (x nextLow nextHigh : Nat)
    (hx : x ≤ 18) (hLowBit : nextLow ≤ 1) (hHighBit : nextHigh ≤ 1)
    (hLow : nextLow = (x+0)/10)
    (hHigh : 1 = (x+nextHigh)/10)
    (hEmit : 2 = (x+0)%10+(x+nextHigh)%10) :
    x = 11 ∧ nextLow = 1 ∧ nextHigh = 0 := by
  have hLowCases : nextLow = 0 ∨ nextLow = 1 := by omega
  have hHighCases : nextHigh = 0 ∨ nextHigh = 1 := by omega
  rcases hLowCases with hLow0 | hLow1
  · rcases hHighCases with hHigh0 | hHigh1
    · omega
    · omega
  · rcases hHighCases with hHigh0 | hHigh1
    · exact ⟨by omega, hLow1, hHigh0⟩
    · omega

private theorem cell_ten_one_zero
    (x nextLow nextHigh : Nat)
    (hx : x ≤ 18) (hLowBit : nextLow ≤ 1) (hHighBit : nextHigh ≤ 1)
    (hLow : nextLow = (x+1)/10)
    (hHigh : 0 = (x+nextHigh)/10)
    (hEmit : 10 = (x+1)%10+(x+nextHigh)%10) :
    x = 4 ∧ nextLow = 0 ∧ nextHigh = 1 := by
  have hLowCases : nextLow = 0 ∨ nextLow = 1 := by omega
  have hHighCases : nextHigh = 0 ∨ nextHigh = 1 := by omega
  rcases hLowCases with hLow0 | hLow1
  · rcases hHighCases with hHigh0 | hHigh1
    · omega
    · exact ⟨by omega, hLow0, hHigh1⟩
  · rcases hHighCases with hHigh0 | hHigh1
    · omega
    · omega

private theorem cell_four_zero_one
    (x nextLow nextHigh : Nat)
    (hx : x ≤ 18) (hLowBit : nextLow ≤ 1) (hHighBit : nextHigh ≤ 1)
    (hLow : nextLow = (x+0)/10)
    (hHigh : 1 = (x+nextHigh)/10)
    (hEmit : 4 = (x+0)%10+(x+nextHigh)%10) :
    x = 12 ∧ nextLow = 1 ∧ nextHigh = 0 := by
  have hLowCases : nextLow = 0 ∨ nextLow = 1 := by omega
  have hHighCases : nextHigh = 0 ∨ nextHigh = 1 := by omega
  rcases hLowCases with hLow0 | hLow1
  · rcases hHighCases with hHigh0 | hHigh1
    · omega
    · omega
  · rcases hHighCases with hHigh0 | hHigh1
    · exact ⟨by omega, hLow1, hHigh0⟩
    · omega

private theorem physical_cell
    (q : Nat → Nat) (L i lo high out : Nat)
    (hq : Admissible L q) (hi : i < L) (hNG : carry q L = 0)
    (hlo : carry q i = lo) (hhigh : carry q (L-i) = high)
    (hout : nextColumns q L i = out) :
    carry q (i+1) = (q i+lo)/10 ∧
    high = (q i+carry q (L-(i+1)))/10 ∧
    out = (q i+lo)%10+(q i+carry q (L-(i+1)))%10 := by
  have hindex : L-1-i = L-(i+1) := by omega
  have hc := folded_carry_transition q L i hi hq.2.2.2.1
  have he := folded_emission_no_overflow q L i hi hq.2.2.2.1 hNG
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hlo] using hc.1
  · simpa only [hhigh, hindex] using hc.2
  · exact hout.symm.trans (by simpa only [hlo, hindex] using he)

/-- A full physical nongrowing incoming row to prefix10,5,0,9,0 has this exact five-coefficient prefix. -/
theorem nongrowing_ten_five_zero_nine_zero_forces_five_two_ten_four_zero
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L) (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 5)
    (h2 : nextColumns q L 2 = 0)
    (h3 : nextColumns q L 3 = 9)
    (h4 : nextColumns q L 4 = 0) :
    q 0 = 5 ∧ q 1 = 2 ∧ q 2 = 10 ∧ q 3 = 4 ∧ q 4 = 0 := by
  have hb := carry_bounded q L hq.2.2.1
  have c0 := physical_cell q L 0 0 0 10
    hq (by omega) hNG (by rfl) (by simpa only [Nat.sub_zero] using hNG) h0
  obtain ⟨x0, l1, r1⟩ := cell_ten_zero_zero (q 0) (carry q 1) (carry q (L-1))
    (hq.2.2.1 0 (by omega)) (hb 1 (by omega))
    (hb (L-1) (by omega)) c0.1 c0.2.1 c0.2.2
  have c1 := physical_cell q L 1 0 0 5
    hq (by omega) hNG l1 r1 h1
  obtain ⟨x1, l2, r2⟩ := cell_five_zero_zero (q 1) (carry q 2) (carry q (L-2))
    (hq.2.2.1 1 (by omega)) (hb 2 (by omega))
    (hb (L-2) (by omega)) c1.1 c1.2.1 c1.2.2
  have c2 := physical_cell q L 2 0 1 0
    hq (by omega) hNG l2 r2 h2
  obtain ⟨x2, l3, r3⟩ := cell_zero_zero_one (q 2) (carry q 3) (carry q (L-3))
    (hq.2.2.1 2 (by omega)) (hb 3 (by omega))
    (hb (L-3) (by omega)) c2.1 c2.2.1 c2.2.2
  have c3 := physical_cell q L 3 1 0 9
    hq (by omega) hNG l3 r3 h3
  have hs3 := cell_nine_one_zero (q 3) (carry q 4) (carry q (L-4))
    (hq.2.2.1 3 (by omega)) (hb 4 (by omega))
    (hb (L-4) (by omega)) c3.1 c3.2.1 c3.2.2
  rcases hs3 with ⟨x3, l4, r4⟩ | ⟨x3, l4, r4⟩
  ·
    have c4 := physical_cell q L 4 0 0 0
      hq (by omega) hNG l4 r4 h4
    obtain ⟨x4, l5, r5⟩ := cell_zero_zero_zero (q 4) (carry q 5) (carry q (L-5))
      (hq.2.2.1 4 (by omega)) (hb 5 (by omega))
      (hb (L-5) (by omega)) c4.1 c4.2.1 c4.2.2
    exact ⟨x0, x1, x2, x3, x4⟩
  ·
    have c4 := physical_cell q L 4 1 0 0
      hq (by omega) hNG l4 r4 h4
    exact False.elim (cell_zero_one_zero (q 4) (carry q 5) (carry q (L-5))
      (hq.2.2.1 4 (by omega)) (hb 5 (by omega))
      (hb (L-5) (by omega)) c4.1 c4.2.1 c4.2.2)

/-- Prefix5,2,10,4,0 has no admissible nongrowing incoming row. -/
theorem nongrowing_five_two_ten_four_zero_impossible
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L) (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 5)
    (h1 : nextColumns q L 1 = 2)
    (h2 : nextColumns q L 2 = 10)
    (h3 : nextColumns q L 3 = 4)
    (h4 : nextColumns q L 4 = 0) :
    False := by
  have hb := carry_bounded q L hq.2.2.1
  have c0 := physical_cell q L 0 0 0 5
    hq (by omega) hNG (by rfl) (by simpa only [Nat.sub_zero] using hNG) h0
  obtain ⟨x0, l1, r1⟩ := cell_five_zero_zero (q 0) (carry q 1) (carry q (L-1))
    (hq.2.2.1 0 (by omega)) (hb 1 (by omega))
    (hb (L-1) (by omega)) c0.1 c0.2.1 c0.2.2
  have c1 := physical_cell q L 1 0 1 2
    hq (by omega) hNG l1 r1 h1
  obtain ⟨x1, l2, r2⟩ := cell_two_zero_one (q 1) (carry q 2) (carry q (L-2))
    (hq.2.2.1 1 (by omega)) (hb 2 (by omega))
    (hb (L-2) (by omega)) c1.1 c1.2.1 c1.2.2
  have c2 := physical_cell q L 2 1 0 10
    hq (by omega) hNG l2 r2 h2
  obtain ⟨x2, l3, r3⟩ := cell_ten_one_zero (q 2) (carry q 3) (carry q (L-3))
    (hq.2.2.1 2 (by omega)) (hb 3 (by omega))
    (hb (L-3) (by omega)) c2.1 c2.2.1 c2.2.2
  have c3 := physical_cell q L 3 0 1 4
    hq (by omega) hNG l3 r3 h3
  obtain ⟨x3, l4, r4⟩ := cell_four_zero_one (q 3) (carry q 4) (carry q (L-4))
    (hq.2.2.1 3 (by omega)) (hb 4 (by omega))
    (hb (L-4) (by omega)) c3.1 c3.2.1 c3.2.2
  have c4 := physical_cell q L 4 1 0 0
    hq (by omega) hNG l4 r4 h4
  exact cell_zero_one_zero (q 4) (carry q 5) (carry q (L-5))
    (hq.2.2.1 4 (by omega)) (hb 5 (by omega))
    (hb (L-5) (by omega)) c4.1 c4.2.1 c4.2.2

#print axioms nongrowing_ten_five_zero_nine_zero_forces_five_two_ten_four_zero
#print axioms nongrowing_five_two_ten_four_zero_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth
