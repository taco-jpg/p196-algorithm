import P196.Direct196Overflow.ASecondZeroSurvivors

/-!
Precise tail-dependent widths for the remaining A second-predecessor rows.
The existing four/one survivor lists are reused unchanged. Reflection of the
same admissible source and its even central coefficient supply the bounds.
The all-even [14,14] tail is retained for the separately owned guarded
even-prefix width argument; no earlier-palindrome premise is used here.
-/
namespace Direct196Overflow.AZeroTailWidth

open DecimalDigits FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

private theorem tail_first (m a b : Nat) :
    (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 3) 0 = a := by
  change (List.replicate m 0 ++ [a,b]).getD m 0 = a
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

private theorem tail_second (m a b : Nat) :
    (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 4) 0 = b := by
  change (List.replicate m 0 ++ [a,b]).getD (m + 1) 0 = b
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp

/-- At the two boundary widths the actual reflected tail entries coincide,
or the second one is the even centre, respectively. -/
theorem tail_boundary (q : Nat → Nat) (K m a b : Nat)
    (ha : Admissible K q) (hfit : m + 5 ≤ K)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    (K = 2 * m + 8 → a = b) ∧
      (K = 2 * m + 9 → b % 2 = 0) := by
  have hfirst : q (m + 3) = a :=
    (ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b])
      hp (m + 3) (by omega)).trans (tail_first m a b)
  have hsecond : q (m + 4) = b :=
    (ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b])
      hp (m + 4) (by omega)).trans (tail_second m a b)
  constructor
  · intro hK
    have hs := ha.2.2.2.1 (m + 3) (by omega)
    rw [hfirst,show K - 1 - (m + 3) = m + 4 by omega,hsecond] at hs
    exact hs
  · intro hK
    have hc := ha.2.2.2.2 (m + 4) (by omega) (by omega)
    simpa only [hsecond] using hc

/-- Retain the exact four source rows, while strengthening each mixed/odd
tail's final width L. The source itself has the original width L-1. -/
theorem zero_follower_widths (q : Nat → Nat) (L m : Nat)
    (ha : Admissible (L - 1) q) (hbase : 2 * m + 9 ≤ L)
    (hp : wordPrefix q (m + 5) ∈ ASecondZeroSurvivors.rowsZeroSurvivors m) :
    (wordPrefix q (m + 5) = ZeroGapASecond.join [14,14,0] m 0 [5,5] ∧
      (L = 2 * m + 9 ∨ 2 * m + 11 ≤ L)) ∨
    (wordPrefix q (m + 5) = ZeroGapASecond.join [14,14,0] m 0 [5,14] ∧
      2 * m + 10 ≤ L) ∨
    (wordPrefix q (m + 5) = ZeroGapASecond.join [14,14,0] m 0 [14,5] ∧
      2 * m + 11 ≤ L) ∨
    wordPrefix q (m + 5) = ZeroGapASecond.join [14,14,0] m 0 [14,14] := by
  rw [(ASecondZeroSurvivors.zero_survivors_explicit m).1] at hp
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h55 | h514 | h145 | h1414
  · have hb := tail_boundary q (L - 1) m 5 5 ha (by omega) h55
    have hne : L ≠ 2 * m + 10 := by
      intro hw
      have he := hb.2 (by omega)
      omega
    exact Or.inl ⟨h55,by omega⟩
  · have hb := tail_boundary q (L - 1) m 5 14 ha (by omega) h514
    have hne : L ≠ 2 * m + 9 := by
      intro hw
      have he := hb.1 (by omega)
      omega
    exact Or.inr (Or.inl ⟨h514,by omega⟩)
  · have hb := tail_boundary q (L - 1) m 14 5 ha (by omega) h145
    have hne9 : L ≠ 2 * m + 9 := by
      intro hw
      have he := hb.1 (by omega)
      omega
    have hne10 : L ≠ 2 * m + 10 := by
      intro hw
      have he := hb.2 (by omega)
      omega
    exact Or.inr (Or.inr (Or.inl ⟨h145,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr h1414))

/-- The sole follower-eleven tail has odd entry9 at the excluded centre. -/
theorem eleven_follower_width (q : Nat → Nat) (L m : Nat)
    (ha : Admissible (L - 1) q) (hbase : 2 * m + 10 ≤ L)
    (hp : wordPrefix q (m + 5) ∈ ASecondZeroSurvivors.rowsElevenSurvivors m) :
    2 * m + 11 ≤ L := by
  rw [(ASecondZeroSurvivors.zero_survivors_explicit m).2] at hp
  have hrow : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,9] := by
    simpa only [List.mem_singleton] using hp
  have hb := tail_boundary q (L - 1) m 5 9 ha (by omega) hrow
  have hne : L ≠ 2 * m + 10 := by
    intro hw
    have he := hb.2 (by omega)
    omega
  omega

#print axioms tail_boundary
#print axioms zero_follower_widths
#print axioms eleven_follower_width

end Direct196Overflow.AZeroTailWidth
