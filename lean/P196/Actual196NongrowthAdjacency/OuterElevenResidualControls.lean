import P196.Foundations.LychrelDigitSums

/-!
Exact positive control trajectories for the three remaining second-pair classes.
Every row below is the actual reverse-and-add orbit of its displayed seed.
The literal carry clock is 10001000, and the first palindrome occurs at time 8.
These finite controls make no assertion about the orbit of 196.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace P196.Actual196NongrowthAdjacency.OuterElevenResidualControls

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

/-- Exact actual control with Q at time 4, Q(0)=11, and Q(1)=0. -/
theorem second_zero_control :
    0 < 10029569 ∧
    (List.range 9).map (orbit 10029569) =
      [10029569, 106621570, 181748171, 353595352, 607190705, 1114282411, 2257106522, 4513124044, 8917337198] ∧
    (
      Canonical (orbit 10029569 0) (digits (orbit 10029569 0)) 8 ∧
      Canonical (orbit 10029569 1) (digits (orbit 10029569 1)) 9 ∧
      Canonical (orbit 10029569 2) (digits (orbit 10029569 2)) 9 ∧
      Canonical (orbit 10029569 3) (digits (orbit 10029569 3)) 9 ∧
      Canonical (orbit 10029569 4) (digits (orbit 10029569 4)) 9 ∧
      Canonical (orbit 10029569 5) (digits (orbit 10029569 5)) 10 ∧
      Canonical (orbit 10029569 6) (digits (orbit 10029569 6)) 10 ∧
      Canonical (orbit 10029569 7) (digits (orbit 10029569 7)) 10 ∧
      Canonical (orbit 10029569 8) (digits (orbit 10029569 8)) 10) ∧
    [
      carry (columnSum (digits (orbit 10029569 0)) 8) 8,
      carry (columnSum (digits (orbit 10029569 1)) 9) 9,
      carry (columnSum (digits (orbit 10029569 2)) 9) 9,
      carry (columnSum (digits (orbit 10029569 3)) 9) 9,
      carry (columnSum (digits (orbit 10029569 4)) 9) 9,
      carry (columnSum (digits (orbit 10029569 5)) 10) 10,
      carry (columnSum (digits (orbit 10029569 6)) 10) 10,
      carry (columnSum (digits (orbit 10029569 7)) 10) 10] = [1, 0, 0, 0, 1, 0, 0, 0] ∧
    (Palindrome (orbit 10029569 8) ∧
      ∀ t : Nat, t < 8 → ¬ Palindrome (orbit 10029569 t)) ∧
    (List.range 9).map (columnSum (digits (orbit 10029569 1)) 9) =
      [1, 7, 11, 7, 4, 7, 11, 7, 1] ∧
    (List.range 9).map (columnSum (digits (orbit 10029569 4)) 9) =
      [11, 0, 14, 1, 18, 1, 14, 0, 11] ∧
    (∀ t : Nat, t ≤ 8 →
      orbit 10029569 t % 3 ≠ 0 ∧ orbit 10029569 t % 11 = 0) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply canonical_of_certificate
      decide
  · decide
  · constructor
    · decide
    · have h : ∀ t : Fin 8, ¬ Palindrome (orbit 10029569 t.val) := by decide
      intro t ht
      exact h ⟨t, ht⟩
  · decide
  · decide
  · have h : ∀ t : Fin 9,
        orbit 10029569 t.val % 3 ≠ 0 ∧ orbit 10029569 t.val % 11 = 0 := by decide
    intro t ht
    exact h ⟨t, by omega⟩

/-- Exact actual control with Q at time 4, Q(0)=11, and Q(1)=2. -/
theorem second_two_control :
    0 < 10000651969 ∧
    (List.range 9).map (orbit 10000651969) =
      [10000651969, 106916251970, 186068871571, 361247732252, 613485474415, 1127960058731, 2506460755942, 5002031401994, 9993072703999] ∧
    (
      Canonical (orbit 10000651969 0) (digits (orbit 10000651969 0)) 11 ∧
      Canonical (orbit 10000651969 1) (digits (orbit 10000651969 1)) 12 ∧
      Canonical (orbit 10000651969 2) (digits (orbit 10000651969 2)) 12 ∧
      Canonical (orbit 10000651969 3) (digits (orbit 10000651969 3)) 12 ∧
      Canonical (orbit 10000651969 4) (digits (orbit 10000651969 4)) 12 ∧
      Canonical (orbit 10000651969 5) (digits (orbit 10000651969 5)) 13 ∧
      Canonical (orbit 10000651969 6) (digits (orbit 10000651969 6)) 13 ∧
      Canonical (orbit 10000651969 7) (digits (orbit 10000651969 7)) 13 ∧
      Canonical (orbit 10000651969 8) (digits (orbit 10000651969 8)) 13) ∧
    [
      carry (columnSum (digits (orbit 10000651969 0)) 11) 11,
      carry (columnSum (digits (orbit 10000651969 1)) 12) 12,
      carry (columnSum (digits (orbit 10000651969 2)) 12) 12,
      carry (columnSum (digits (orbit 10000651969 3)) 12) 12,
      carry (columnSum (digits (orbit 10000651969 4)) 12) 12,
      carry (columnSum (digits (orbit 10000651969 5)) 13) 13,
      carry (columnSum (digits (orbit 10000651969 6)) 13) 13,
      carry (columnSum (digits (orbit 10000651969 7)) 13) 13] = [1, 0, 0, 0, 1, 0, 0, 0] ∧
    (Palindrome (orbit 10000651969 8) ∧
      ∀ t : Nat, t < 8 → ¬ Palindrome (orbit 10000651969 t)) ∧
    (List.range 12).map (columnSum (digits (orbit 10000651969 1)) 12) =
      [1, 7, 15, 10, 6, 8, 8, 6, 10, 15, 7, 1] ∧
    (List.range 12).map (columnSum (digits (orbit 10000651969 4)) 12) =
      [11, 2, 7, 8, 15, 9, 9, 15, 8, 7, 2, 11] ∧
    (∀ t : Nat, t ≤ 8 →
      orbit 10000651969 t % 3 ≠ 0 ∧ orbit 10000651969 t % 11 = 0) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply canonical_of_certificate
      decide
  · decide
  · constructor
    · decide
    · have h : ∀ t : Fin 8, ¬ Palindrome (orbit 10000651969 t.val) := by decide
      intro t ht
      exact h ⟨t, ht⟩
  · decide
  · decide
  · have h : ∀ t : Fin 9,
        orbit 10000651969 t.val % 3 ≠ 0 ∧ orbit 10000651969 t.val % 11 = 0 := by decide
    intro t ht
    exact h ⟨t, by omega⟩

/-- Exact actual control with Q at time 4, Q(0)=11, and Q(1)=9. -/
theorem second_nine_control :
    0 < 1056979 ∧
    (List.range 9).map (orbit 1056979) =
      [1056979, 10853480, 19289281, 37587572, 65166145, 119332301, 222566212, 435231434, 869363968] ∧
    (
      Canonical (orbit 1056979 0) (digits (orbit 1056979 0)) 7 ∧
      Canonical (orbit 1056979 1) (digits (orbit 1056979 1)) 8 ∧
      Canonical (orbit 1056979 2) (digits (orbit 1056979 2)) 8 ∧
      Canonical (orbit 1056979 3) (digits (orbit 1056979 3)) 8 ∧
      Canonical (orbit 1056979 4) (digits (orbit 1056979 4)) 8 ∧
      Canonical (orbit 1056979 5) (digits (orbit 1056979 5)) 9 ∧
      Canonical (orbit 1056979 6) (digits (orbit 1056979 6)) 9 ∧
      Canonical (orbit 1056979 7) (digits (orbit 1056979 7)) 9 ∧
      Canonical (orbit 1056979 8) (digits (orbit 1056979 8)) 9) ∧
    [
      carry (columnSum (digits (orbit 1056979 0)) 7) 7,
      carry (columnSum (digits (orbit 1056979 1)) 8) 8,
      carry (columnSum (digits (orbit 1056979 2)) 8) 8,
      carry (columnSum (digits (orbit 1056979 3)) 8) 8,
      carry (columnSum (digits (orbit 1056979 4)) 8) 8,
      carry (columnSum (digits (orbit 1056979 5)) 9) 9,
      carry (columnSum (digits (orbit 1056979 6)) 9) 9,
      carry (columnSum (digits (orbit 1056979 7)) 9) 9] = [1, 0, 0, 0, 1, 0, 0, 0] ∧
    (Palindrome (orbit 1056979 8) ∧
      ∀ t : Nat, t < 8 → ¬ Palindrome (orbit 1056979 t)) ∧
    (List.range 8).map (columnSum (digits (orbit 1056979 1)) 8) =
      [1, 8, 12, 8, 8, 12, 8, 1] ∧
    (List.range 8).map (columnSum (digits (orbit 1056979 4)) 8) =
      [11, 9, 2, 12, 12, 2, 9, 11] ∧
    (∀ t : Nat, t ≤ 8 →
      orbit 1056979 t % 3 ≠ 0 ∧ orbit 1056979 t % 11 = 0) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply canonical_of_certificate
      decide
  · decide
  · constructor
    · decide
    · have h : ∀ t : Fin 8, ¬ Palindrome (orbit 1056979 t.val) := by decide
      intro t ht
      exact h ⟨t, ht⟩
  · decide
  · decide
  · have h : ∀ t : Fin 9,
        orbit 1056979 t.val % 3 ≠ 0 ∧ orbit 1056979 t.val % 11 = 0 := by decide
    intro t ht
    exact h ⟨t, by omega⟩

end P196.Actual196NongrowthAdjacency.OuterElevenResidualControls
