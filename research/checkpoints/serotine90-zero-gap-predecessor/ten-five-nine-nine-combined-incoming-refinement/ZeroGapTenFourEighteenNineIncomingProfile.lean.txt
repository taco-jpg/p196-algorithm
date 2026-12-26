import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.

A genuine folded successor with prefix10/4/18/9 forces the SAME incoming
row to be nongrowing with prefix5/2/9/4 and the exact displayed carry cuts.
The target-width premise remains explicit. The reflected fourth carry
cannot coincide with any of the five zero low cuts, so the source width
is at least9. No incoming existence, orbit occurrence or earlier time
is assumed. The growing source-width3 boundary uses only columns1 and2.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem ten_four_eighteen_nine_incoming_profile
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 4)
    (h2 : nextColumns q L 2 = 18)
    (h3 : nextColumns q L 3 = 9) :
    4 ≤ L ∧ 9 ≤ L ∧ carry q L = 0 ∧
    q 0 = 5 ∧ q 1 = 2 ∧ q 2 = 9 ∧ q 3 = 4 ∧
    carry q 1 = 0 ∧ carry q 2 = 0 ∧
    carry q 3 = 0 ∧ carry q 4 = 0 ∧
    carry q (L - 1) = 0 ∧ carry q (L - 2) = 0 ∧
    carry q (L - 3) = 0 ∧ carry q (L - 4) = 1 := by
  have cb := carry_bounded q L hq.2.2.1
  have hClockBound := cb L (Nat.le_refl L)
  have hClock : carry q L = 0 ∨ carry q L = 1 := by omega
  have hNG : carry q L = 0 := by
    rcases hClock with hNG | hG
    · exact hNG
    · have hWV : 4 ≤ L + 1 := by
        simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
      have hi1 : 1 < L := by omega
      have hi2 : 2 < L := by omega
      have ix1 : L - 1 - 1 = L - 2 := by omega
      have hb0 := hq.2.2.1 0 hq.1
      have hb1 := hq.2.2.1 1 hi1
      have hh1 := cb (L - 1) (Nat.sub_le _ _)
      have hh2 := cb (L - 2) (Nat.sub_le _ _)
      have he0 := next_column_overflow_outer q L hq.1 hG
      rw [h0] at he0
      have hq0 : q 0 = 9 := by omega
      have hl1 : carry q 1 = 0 := by omega
      have ht0 : (q 0 + carry q (L - 1)) / 10 = 1 := by
        have h := (folded_carry_transition q L 0 hq.1 hq.2.2.2.1).2
        simpa only [Nat.sub_zero, hG] using h.symm
      have hh1eq : carry q (L - 1) = 1 := by
        rw [hq0] at ht0
        omega
      have hd0 :
          extended q L (L - 1) = (9 + carry q (L - 1)) % 10 := by
        have h := folded_delay_update q L 0 hq.1 hq.2.2.2.1
        simpa only [Nat.zero_add, Nat.sub_zero, hq0] using h
      have he1 : q 1 % 10 = 4 := by
        have h := folded_emission_overflow q L 1 hi1 hG
        rw [h1, hl1, hd0, hh1eq] at h
        omega
      have ht1 : (q 1 + carry q (L - 2)) / 10 = 1 := by
        have h := (folded_carry_transition q L 1 hi1 hq.2.2.2.1).2
        simpa only [ix1, hh1eq] using h.symm
      have hq1 : q 1 = 14 := by omega
      have hl2 : carry q 2 = 1 := by
        change (q 1 + carry q 1) / 10 = 1
        rw [hq1, hl1]
      have hd1 :
          extended q L (L - 2) =
            (q 1 + carry q (L - 2)) % 10 := by
        have h := folded_delay_update q L 1 hi1 hq.2.2.2.1
        simpa only [ix1] using h
      have he2 :
          (q 2 + 1) % 10 + (14 + carry q (L - 2)) % 10 = 18 := by
        have h := (folded_emission_overflow q L 2 hi2 hG).symm.trans h2
        simpa only [hl2, hd1, hq1] using h
      omega
  have hL : 4 ≤ L := by
    simpa [nextWidth, hNG] using hW
  have hl0 : carry q 0 = 0 := rfl
  have hb0 := hq.2.2.1 0 hq.1
  have hh1 := cb (L - 1) (Nat.sub_le _ _)
  have ht0 : (q 0 + carry q (L - 1)) / 10 = 0 := by
    have h := (folded_carry_transition q L 0 hq.1 hq.2.2.2.1).2
    simpa only [Nat.sub_zero, hNG] using h.symm
  have he0 : q 0 % 10 + (q 0 + carry q (L - 1)) % 10 = 10 := by
    have h := (folded_emission_no_overflow q L 0 hq.1 hq.2.2.2.1 hNG).symm.trans h0
    simpa only [Nat.sub_zero, hl0, Nat.add_zero] using h
  have hq0 : q 0 = 5 := by omega
  have hh1eq : carry q (L - 1) = 0 := by omega
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq0, hl0]
  have hi1 : 1 < L := by omega
  have ix1 : L - 1 - 1 = L - 2 := by omega
  have hb1 := hq.2.2.1 1 hi1
  have hh2 := cb (L - 2) (Nat.sub_le _ _)
  have ht1 : (q 1 + carry q (L - 2)) / 10 = 0 := by
    have h := (folded_carry_transition q L 1 hi1 hq.2.2.2.1).2
    simpa only [ix1, hh1eq] using h.symm
  have he1 : q 1 % 10 + (q 1 + carry q (L - 2)) % 10 = 4 := by
    have h := (folded_emission_no_overflow q L 1 hi1 hq.2.2.2.1 hNG).symm.trans h1
    simpa only [ix1, hl1, Nat.add_zero] using h
  have hq1 : q 1 = 2 := by omega
  have hh2eq : carry q (L - 2) = 0 := by omega
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hl1]
  have hi2 : 2 < L := by omega
  have ix2 : L - 1 - 2 = L - 3 := by omega
  have hb2 := hq.2.2.1 2 hi2
  have hh3 := cb (L - 3) (Nat.sub_le _ _)
  have ht2 : (q 2 + carry q (L - 3)) / 10 = 0 := by
    have h := (folded_carry_transition q L 2 hi2 hq.2.2.2.1).2
    simpa only [ix2, hh2eq] using h.symm
  have he2 : q 2 % 10 + (q 2 + carry q (L - 3)) % 10 = 18 := by
    have h := (folded_emission_no_overflow q L 2 hi2 hq.2.2.2.1 hNG).symm.trans h2
    simpa only [ix2, hl2, Nat.add_zero] using h
  have hq2 : q 2 = 9 := by omega
  have hh3eq : carry q (L - 3) = 0 := by omega
  have hl3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hq2, hl2]
  have hi3 : 3 < L := by omega
  have ix3 : L - 1 - 3 = L - 4 := by omega
  have hb3 := hq.2.2.1 3 hi3
  have hh4 := cb (L - 4) (Nat.sub_le _ _)
  have ht3 : (q 3 + carry q (L - 4)) / 10 = 0 := by
    have h := (folded_carry_transition q L 3 hi3 hq.2.2.2.1).2
    simpa only [ix3, hh3eq] using h.symm
  have he3 : q 3 % 10 + (q 3 + carry q (L - 4)) % 10 = 9 := by
    have h := (folded_emission_no_overflow q L 3 hi3 hq.2.2.2.1 hNG).symm.trans h3
    simpa only [ix3, hl3, Nat.add_zero] using h
  have hq3 : q 3 = 4 := by omega
  have hh4eq : carry q (L - 4) = 1 := by omega
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hq3, hl3]
  have hL9 : 9 ≤ L := by
    by_cases hlarge : 9 ≤ L
    · exact hlarge
    · have hindex :
          L - 4 = 0 ∨ L - 4 = 1 ∨ L - 4 = 2 ∨
          L - 4 = 3 ∨ L - 4 = 4 := by omega
      have hzero : carry q (L - 4) = 0 := by
        rcases hindex with hi | hi | hi | hi | hi
        · simpa only [hi] using hl0
        · simpa only [hi] using hl1
        · simpa only [hi] using hl2
        · simpa only [hi] using hl3
        · simpa only [hi] using hl4
      omega
  exact ⟨hL, hL9, hNG, hq0, hq1, hq2, hq3,
    hl1, hl2, hl3, hl4, hh1eq, hh2eq, hh3eq, hh4eq⟩

#print axioms ten_four_eighteen_nine_incoming_profile

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile
