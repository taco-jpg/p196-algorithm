import P196.Foundations.LychrelDigitSums

/-!
Six full actual controls show that either value of one additional earlier carry
still permits every second-pair class 0, 2, 9 in the same 0001000 suffix.
Each statement retains the literal ten-row orbit, all canonical widths, every
actual carry, first palindrome9, both full pair words, and every residue.
No statement asserts membership in the orbit of196.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace P196.Actual196NongrowthAdjacency.OuterElevenEarlierControls

open Lychrel196 DecimalDigits

/-- The actual decimal digit at a least-significant-first position. -/
def digits (n i : Nat) : Nat := (n / 10 ^ i) % 10

private theorem digits_bounded (n i : Nat) : digits n i ≤ 9 := by
  have h := Nat.mod_lt (n / 10 ^ i) (by decide : 0 < 10)
  unfold digits
  omega

/-- Separate the universal digit bound from the finite canonical certificate. -/
private theorem canonical_of_certificate (n L : Nat)
    (h : 0 < L ∧ 0 < digits n (L - 1) ∧ value (digits n) L = n) :
    Canonical n (digits n) L := by
  exact ⟨h.1, fun i _ => digits_bounded n i, h.2.1, h.2.2⟩

/-- Earlier nongrowth, with Q at time5 and Q(1)=0. -/
theorem earlier_nongrowth_second_zero :
    0 < 103659974 ∧
    (List.range 10).map (orbit 103659974) =
      [103659974, 583616275, 1156232660, 1818559171, 3538117352, 6075235705, 11150561411, 22567066522, 45133143044, 89167276198] ∧
    (
      Canonical (orbit 103659974 0) (digits (orbit 103659974 0)) 9 ∧
      Canonical (orbit 103659974 1) (digits (orbit 103659974 1)) 9 ∧
      Canonical (orbit 103659974 2) (digits (orbit 103659974 2)) 10 ∧
      Canonical (orbit 103659974 3) (digits (orbit 103659974 3)) 10 ∧
      Canonical (orbit 103659974 4) (digits (orbit 103659974 4)) 10 ∧
      Canonical (orbit 103659974 5) (digits (orbit 103659974 5)) 10 ∧
      Canonical (orbit 103659974 6) (digits (orbit 103659974 6)) 11 ∧
      Canonical (orbit 103659974 7) (digits (orbit 103659974 7)) 11 ∧
      Canonical (orbit 103659974 8) (digits (orbit 103659974 8)) 11 ∧
      Canonical (orbit 103659974 9) (digits (orbit 103659974 9)) 11) ∧
    [
      carry (columnSum (digits (orbit 103659974 0)) 9) 9,
      carry (columnSum (digits (orbit 103659974 1)) 9) 9,
      carry (columnSum (digits (orbit 103659974 2)) 10) 10,
      carry (columnSum (digits (orbit 103659974 3)) 10) 10,
      carry (columnSum (digits (orbit 103659974 4)) 10) 10,
      carry (columnSum (digits (orbit 103659974 5)) 10) 10,
      carry (columnSum (digits (orbit 103659974 6)) 11) 11,
      carry (columnSum (digits (orbit 103659974 7)) 11) 11,
      carry (columnSum (digits (orbit 103659974 8)) 11) 11] = [0, 1, 0, 0, 0, 1, 0, 0, 0] ∧
    (Palindrome (orbit 103659974 9) ∧
      ∀ t : Nat, t < 9 → ¬ Palindrome (orbit 103659974 t)) ∧
    (List.range 10).map (columnSum (digits (orbit 103659974 2)) 10) =
      [1, 7, 11, 8, 5, 5, 8, 11, 7, 1] ∧
    (List.range 10).map (columnSum (digits (orbit 103659974 5)) 10) =
      [11, 0, 14, 10, 5, 5, 10, 14, 0, 11] ∧
    (∀ t : Nat, t ≤ 9 →
      orbit 103659974 t % 3 ≠ 0 ∧ orbit 103659974 t % 11 = 0) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply canonical_of_certificate
      decide
  · decide
  · constructor
    · decide
    · have h : ∀ t : Fin 9, ¬ Palindrome (orbit 103659974 t.val) := by decide
      intro t ht
      exact h ⟨t, ht⟩
  · decide
  · decide
  · have h : ∀ t : Fin 10,
        orbit 103659974 t.val % 3 ≠ 0 ∧ orbit 103659974 t.val % 11 = 0 := by decide
    intro t ht
    exact h ⟨t, by omega⟩

/-- Earlier nongrowth, with Q at time5 and Q(1)=2. -/
theorem earlier_nongrowth_second_two :
    0 < 10020719434 ∧
    (List.range 10).map (orbit 10020719434) =
      [10020719434, 53512421435, 106924842970, 186173272571, 361445644252, 613892188415, 1128773486731, 2505617264942, 5000244429994, 9999488849999] ∧
    (
      Canonical (orbit 10020719434 0) (digits (orbit 10020719434 0)) 11 ∧
      Canonical (orbit 10020719434 1) (digits (orbit 10020719434 1)) 11 ∧
      Canonical (orbit 10020719434 2) (digits (orbit 10020719434 2)) 12 ∧
      Canonical (orbit 10020719434 3) (digits (orbit 10020719434 3)) 12 ∧
      Canonical (orbit 10020719434 4) (digits (orbit 10020719434 4)) 12 ∧
      Canonical (orbit 10020719434 5) (digits (orbit 10020719434 5)) 12 ∧
      Canonical (orbit 10020719434 6) (digits (orbit 10020719434 6)) 13 ∧
      Canonical (orbit 10020719434 7) (digits (orbit 10020719434 7)) 13 ∧
      Canonical (orbit 10020719434 8) (digits (orbit 10020719434 8)) 13 ∧
      Canonical (orbit 10020719434 9) (digits (orbit 10020719434 9)) 13) ∧
    [
      carry (columnSum (digits (orbit 10020719434 0)) 11) 11,
      carry (columnSum (digits (orbit 10020719434 1)) 11) 11,
      carry (columnSum (digits (orbit 10020719434 2)) 12) 12,
      carry (columnSum (digits (orbit 10020719434 3)) 12) 12,
      carry (columnSum (digits (orbit 10020719434 4)) 12) 12,
      carry (columnSum (digits (orbit 10020719434 5)) 12) 12,
      carry (columnSum (digits (orbit 10020719434 6)) 13) 13,
      carry (columnSum (digits (orbit 10020719434 7)) 13) 13,
      carry (columnSum (digits (orbit 10020719434 8)) 13) 13] = [0, 1, 0, 0, 0, 1, 0, 0, 0] ∧
    (Palindrome (orbit 10020719434 9) ∧
      ∀ t : Nat, t < 9 → ¬ Palindrome (orbit 10020719434 t)) ∧
    (List.range 12).map (columnSum (digits (orbit 10020719434 2)) 12) =
      [1, 7, 15, 11, 6, 12, 12, 6, 11, 15, 7, 1] ∧
    (List.range 12).map (columnSum (digits (orbit 10020719434 5)) 12) =
      [11, 2, 7, 16, 17, 3, 3, 17, 16, 7, 2, 11] ∧
    (∀ t : Nat, t ≤ 9 →
      orbit 10020719434 t % 3 ≠ 0 ∧ orbit 10020719434 t % 11 = 0) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply canonical_of_certificate
      decide
  · decide
  · constructor
    · decide
    · have h : ∀ t : Fin 9, ¬ Palindrome (orbit 10020719434 t.val) := by decide
      intro t ht
      exact h ⟨t, ht⟩
  · decide
  · decide
  · have h : ∀ t : Fin 10,
        orbit 10020719434 t.val % 3 ≠ 0 ∧ orbit 10020719434 t.val % 11 = 0 := by decide
    intro t ht
    exact h ⟨t, by omega⟩

/-- Earlier nongrowth, with Q at time5 and Q(1)=9. -/
theorem earlier_nongrowth_second_nine :
    0 < 10801934 ∧
    (List.range 10).map (orbit 10801934) =
      [10801934, 54712735, 108434480, 192869281, 375837572, 651576145, 1193251301, 2224775212, 4350549434, 8699999968] ∧
    (
      Canonical (orbit 10801934 0) (digits (orbit 10801934 0)) 8 ∧
      Canonical (orbit 10801934 1) (digits (orbit 10801934 1)) 8 ∧
      Canonical (orbit 10801934 2) (digits (orbit 10801934 2)) 9 ∧
      Canonical (orbit 10801934 3) (digits (orbit 10801934 3)) 9 ∧
      Canonical (orbit 10801934 4) (digits (orbit 10801934 4)) 9 ∧
      Canonical (orbit 10801934 5) (digits (orbit 10801934 5)) 9 ∧
      Canonical (orbit 10801934 6) (digits (orbit 10801934 6)) 10 ∧
      Canonical (orbit 10801934 7) (digits (orbit 10801934 7)) 10 ∧
      Canonical (orbit 10801934 8) (digits (orbit 10801934 8)) 10 ∧
      Canonical (orbit 10801934 9) (digits (orbit 10801934 9)) 10) ∧
    [
      carry (columnSum (digits (orbit 10801934 0)) 8) 8,
      carry (columnSum (digits (orbit 10801934 1)) 8) 8,
      carry (columnSum (digits (orbit 10801934 2)) 9) 9,
      carry (columnSum (digits (orbit 10801934 3)) 9) 9,
      carry (columnSum (digits (orbit 10801934 4)) 9) 9,
      carry (columnSum (digits (orbit 10801934 5)) 9) 9,
      carry (columnSum (digits (orbit 10801934 6)) 10) 10,
      carry (columnSum (digits (orbit 10801934 7)) 10) 10,
      carry (columnSum (digits (orbit 10801934 8)) 10) 10] = [0, 1, 0, 0, 0, 1, 0, 0, 0] ∧
    (Palindrome (orbit 10801934 9) ∧
      ∀ t : Nat, t < 9 → ¬ Palindrome (orbit 10801934 t)) ∧
    (List.range 9).map (columnSum (digits (orbit 10801934 2)) 9) =
      [1, 8, 12, 8, 6, 8, 12, 8, 1] ∧
    (List.range 9).map (columnSum (digits (orbit 10801934 5)) 9) =
      [11, 9, 2, 11, 14, 11, 2, 9, 11] ∧
    (∀ t : Nat, t ≤ 9 →
      orbit 10801934 t % 3 ≠ 0 ∧ orbit 10801934 t % 11 = 0) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply canonical_of_certificate
      decide
  · decide
  · constructor
    · decide
    · have h : ∀ t : Fin 9, ¬ Palindrome (orbit 10801934 t.val) := by decide
      intro t ht
      exact h ⟨t, ht⟩
  · decide
  · decide
  · have h : ∀ t : Fin 10,
        orbit 10801934 t.val % 3 ≠ 0 ∧ orbit 10801934 t.val % 11 = 0 := by decide
    intro t ht
    exact h ⟨t, by omega⟩

/-- Earlier growth, with Q at time5 and Q(1)=0. -/
theorem earlier_growth_second_zero :
    0 < 170054698 ∧
    (List.range 10).map (orbit 170054698) =
      [170054698, 1066504769, 10740561370, 18057066071, 35123141152, 60237273305, 110574546511, 226220021522, 451340044144, 892780087298] ∧
    (
      Canonical (orbit 170054698 0) (digits (orbit 170054698 0)) 9 ∧
      Canonical (orbit 170054698 1) (digits (orbit 170054698 1)) 10 ∧
      Canonical (orbit 170054698 2) (digits (orbit 170054698 2)) 11 ∧
      Canonical (orbit 170054698 3) (digits (orbit 170054698 3)) 11 ∧
      Canonical (orbit 170054698 4) (digits (orbit 170054698 4)) 11 ∧
      Canonical (orbit 170054698 5) (digits (orbit 170054698 5)) 11 ∧
      Canonical (orbit 170054698 6) (digits (orbit 170054698 6)) 12 ∧
      Canonical (orbit 170054698 7) (digits (orbit 170054698 7)) 12 ∧
      Canonical (orbit 170054698 8) (digits (orbit 170054698 8)) 12 ∧
      Canonical (orbit 170054698 9) (digits (orbit 170054698 9)) 12) ∧
    [
      carry (columnSum (digits (orbit 170054698 0)) 9) 9,
      carry (columnSum (digits (orbit 170054698 1)) 10) 10,
      carry (columnSum (digits (orbit 170054698 2)) 11) 11,
      carry (columnSum (digits (orbit 170054698 3)) 11) 11,
      carry (columnSum (digits (orbit 170054698 4)) 11) 11,
      carry (columnSum (digits (orbit 170054698 5)) 11) 11,
      carry (columnSum (digits (orbit 170054698 6)) 12) 12,
      carry (columnSum (digits (orbit 170054698 7)) 12) 12,
      carry (columnSum (digits (orbit 170054698 8)) 12) 12] = [1, 1, 0, 0, 0, 1, 0, 0, 0] ∧
    (Palindrome (orbit 170054698 9) ∧
      ∀ t : Nat, t < 9 → ¬ Palindrome (orbit 170054698 t)) ∧
    (List.range 11).map (columnSum (digits (orbit 170054698 2)) 11) =
      [1, 7, 10, 5, 6, 10, 6, 5, 10, 7, 1] ∧
    (List.range 11).map (columnSum (digits (orbit 170054698 5)) 11) =
      [11, 0, 5, 6, 14, 4, 14, 6, 5, 0, 11] ∧
    (∀ t : Nat, t ≤ 9 →
      orbit 170054698 t % 3 ≠ 0 ∧ orbit 170054698 t % 11 = 0) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply canonical_of_certificate
      decide
  · decide
  · constructor
    · decide
    · have h : ∀ t : Fin 9, ¬ Palindrome (orbit 170054698 t.val) := by decide
      intro t ht
      exact h ⟨t, ht⟩
  · decide
  · decide
  · have h : ∀ t : Fin 10,
        orbit 170054698 t.val % 3 ≠ 0 ∧ orbit 170054698 t.val % 11 = 0 := by decide
    intro t ht
    exact h ⟨t, by omega⟩

/-- Earlier growth, with Q at time5 and Q(1)=2. -/
theorem earlier_growth_second_two :
    0 < 1700040298 ∧
    (List.range 10).map (orbit 1700040298) =
      [1700040298, 10620440369, 106924842970, 186173272571, 361445644252, 613892188415, 1128773486731, 2505617264942, 5000244429994, 9999488849999] ∧
    (
      Canonical (orbit 1700040298 0) (digits (orbit 1700040298 0)) 10 ∧
      Canonical (orbit 1700040298 1) (digits (orbit 1700040298 1)) 11 ∧
      Canonical (orbit 1700040298 2) (digits (orbit 1700040298 2)) 12 ∧
      Canonical (orbit 1700040298 3) (digits (orbit 1700040298 3)) 12 ∧
      Canonical (orbit 1700040298 4) (digits (orbit 1700040298 4)) 12 ∧
      Canonical (orbit 1700040298 5) (digits (orbit 1700040298 5)) 12 ∧
      Canonical (orbit 1700040298 6) (digits (orbit 1700040298 6)) 13 ∧
      Canonical (orbit 1700040298 7) (digits (orbit 1700040298 7)) 13 ∧
      Canonical (orbit 1700040298 8) (digits (orbit 1700040298 8)) 13 ∧
      Canonical (orbit 1700040298 9) (digits (orbit 1700040298 9)) 13) ∧
    [
      carry (columnSum (digits (orbit 1700040298 0)) 10) 10,
      carry (columnSum (digits (orbit 1700040298 1)) 11) 11,
      carry (columnSum (digits (orbit 1700040298 2)) 12) 12,
      carry (columnSum (digits (orbit 1700040298 3)) 12) 12,
      carry (columnSum (digits (orbit 1700040298 4)) 12) 12,
      carry (columnSum (digits (orbit 1700040298 5)) 12) 12,
      carry (columnSum (digits (orbit 1700040298 6)) 13) 13,
      carry (columnSum (digits (orbit 1700040298 7)) 13) 13,
      carry (columnSum (digits (orbit 1700040298 8)) 13) 13] = [1, 1, 0, 0, 0, 1, 0, 0, 0] ∧
    (Palindrome (orbit 1700040298 9) ∧
      ∀ t : Nat, t < 9 → ¬ Palindrome (orbit 1700040298 t)) ∧
    (List.range 12).map (columnSum (digits (orbit 1700040298 2)) 12) =
      [1, 7, 15, 11, 6, 12, 12, 6, 11, 15, 7, 1] ∧
    (List.range 12).map (columnSum (digits (orbit 1700040298 5)) 12) =
      [11, 2, 7, 16, 17, 3, 3, 17, 16, 7, 2, 11] ∧
    (∀ t : Nat, t ≤ 9 →
      orbit 1700040298 t % 3 ≠ 0 ∧ orbit 1700040298 t % 11 = 0) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply canonical_of_certificate
      decide
  · decide
  · constructor
    · decide
    · have h : ∀ t : Fin 9, ¬ Palindrome (orbit 1700040298 t.val) := by decide
      intro t ht
      exact h ⟨t, ht⟩
  · decide
  · decide
  · have h : ∀ t : Fin 10,
        orbit 1700040298 t.val % 3 ≠ 0 ∧ orbit 1700040298 t.val % 11 = 0 := by decide
    intro t ht
    exact h ⟨t, by omega⟩

/-- Earlier growth, with Q at time5 and Q(1)=9. -/
theorem earlier_growth_second_nine :
    0 < 170073398 ∧
    (List.range 10).map (orbit 170073398) =
      [170073398, 1063443469, 10706887070, 17785747771, 35560506542, 60121013095, 119152025201, 221672277112, 433444553234, 865799997568] ∧
    (
      Canonical (orbit 170073398 0) (digits (orbit 170073398 0)) 9 ∧
      Canonical (orbit 170073398 1) (digits (orbit 170073398 1)) 10 ∧
      Canonical (orbit 170073398 2) (digits (orbit 170073398 2)) 11 ∧
      Canonical (orbit 170073398 3) (digits (orbit 170073398 3)) 11 ∧
      Canonical (orbit 170073398 4) (digits (orbit 170073398 4)) 11 ∧
      Canonical (orbit 170073398 5) (digits (orbit 170073398 5)) 11 ∧
      Canonical (orbit 170073398 6) (digits (orbit 170073398 6)) 12 ∧
      Canonical (orbit 170073398 7) (digits (orbit 170073398 7)) 12 ∧
      Canonical (orbit 170073398 8) (digits (orbit 170073398 8)) 12 ∧
      Canonical (orbit 170073398 9) (digits (orbit 170073398 9)) 12) ∧
    [
      carry (columnSum (digits (orbit 170073398 0)) 9) 9,
      carry (columnSum (digits (orbit 170073398 1)) 10) 10,
      carry (columnSum (digits (orbit 170073398 2)) 11) 11,
      carry (columnSum (digits (orbit 170073398 3)) 11) 11,
      carry (columnSum (digits (orbit 170073398 4)) 11) 11,
      carry (columnSum (digits (orbit 170073398 5)) 11) 11,
      carry (columnSum (digits (orbit 170073398 6)) 12) 12,
      carry (columnSum (digits (orbit 170073398 7)) 12) 12,
      carry (columnSum (digits (orbit 170073398 8)) 12) 12] = [1, 1, 0, 0, 0, 1, 0, 0, 0] ∧
    (Palindrome (orbit 170073398 9) ∧
      ∀ t : Nat, t < 9 → ¬ Palindrome (orbit 170073398 t)) ∧
    (List.range 11).map (columnSum (digits (orbit 170073398 2)) 11) =
      [1, 7, 7, 7, 14, 16, 14, 7, 7, 7, 1] ∧
    (List.range 11).map (columnSum (digits (orbit 170073398 5)) 11) =
      [11, 9, 1, 5, 2, 0, 2, 5, 1, 9, 11] ∧
    (∀ t : Nat, t ≤ 9 →
      orbit 170073398 t % 3 ≠ 0 ∧ orbit 170073398 t % 11 = 0) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply canonical_of_certificate
      decide
  · decide
  · constructor
    · decide
    · have h : ∀ t : Fin 9, ¬ Palindrome (orbit 170073398 t.val) := by decide
      intro t ht
      exact h ⟨t, ht⟩
  · decide
  · decide
  · have h : ∀ t : Fin 10,
        orbit 170073398 t.val % 3 ≠ 0 ∧ orbit 170073398 t.val % 11 = 0 := by decide
    intro t ht
    exact h ⟨t, by omega⟩

end P196.Actual196NongrowthAdjacency.OuterElevenEarlierControls
