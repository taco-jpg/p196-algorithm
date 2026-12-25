import P196.Foundations.LychrelDigitSums

/-!
Necessary immediate predecessor structure for the13,5,9 branch arising in
the nongrowth9,9,10,9 ancestry analysis. The theorem uses actual cells only.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private structure NongrowthCell (x l u h z y : Nat) : Prop where
  coefficient_bound : x ≤ 18
  low_bound : l ≤ 1
  next_low_bound : u ≤ 1
  high_bound : h ≤ 1
  next_high_bound : z ≤ 1
  low_equation : u = (x+l)/10
  high_equation : h = (x+z)/10
  emission : y = (x+l)%10+(x+z)%10

private theorem actual_nongrowth_cell
    (a : Nat → Nat) (L i : Nat) (ha : Admissible L a)
    (hi : i < L) (hc : carry a L = 0) :
    NongrowthCell (a i) (carry a i) (carry a (i+1))
      (carry a (L-i)) (carry a (L-(i+1))) (nextColumns a L i) := by
  have hb := carry_bounded a L ha.2.2.1
  have hr : L-1-i = L-(i+1) := by omega
  have ht := folded_carry_transition a L i hi ha.2.2.2.1
  refine ⟨ha.2.2.1 i hi, hb i (by omega), hb (i+1) (by omega),
    hb (L-i) (by omega), hb (L-(i+1)) (by omega), ht.1, ?_, ?_⟩
  · simpa only [hr] using ht.2
  · simpa only [hr] using
      folded_emission_no_overflow a L i hi ha.2.2.2.1 hc


private theorem thirteen_at_zero_zero
    {x u z : Nat} (hc : NongrowthCell x 0 u 0 z 13) :
    x = 6 ∧ u = 0 ∧ z = 1 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem five_at_zero_one
    {x u z : Nat} (hc : NongrowthCell x 0 u 1 z 5) :
    x = 12 ∧ u = 1 ∧ z = 1 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem nine_at_one_one
    {x u z : Nat} (hc : NongrowthCell x 1 u 1 z 9) :
    x = 14 ∧ u = 1 ∧ z = 0 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem fourteen_at_one_zero
    {x u z : Nat} (hc : NongrowthCell x 1 u 0 z 14) :
    x = 6 ∧ u = 0 ∧ z = 1 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem nine_at_one_zero
    {x u z : Nat} (hc : NongrowthCell x 1 u 0 z 9) :
    (x = 4 ∧ u = 0 ∧ z = 0) ∨ (x = 9 ∧ u = 1 ∧ z = 0) := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  by_cases hu0 : u = 0
  · left
    omega
  · right
    omega

/-- The source word, actual nongrowth clock, width and all four low/reflected
cuts remain correlated with the SAME target fourth coefficient. -/
def ThirteenFiveNinePredecessorEntry (a : Nat → Nat) (L : Nat) : Prop :=
  carry a L = 0 ∧ nextWidth a L = L ∧
  a 0 = 6 ∧ a 1 = 12 ∧ a 2 = 14 ∧
  (carry a 1 = 0 ∧ carry a 2 = 1 ∧ carry a 3 = 1) ∧
  (carry a (L-1) = 1 ∧ carry a (L-2) = 1 ∧ carry a (L-3) = 0) ∧
  ((nextColumns a L 3 = 14 ∧ a 3 = 6 ∧
      carry a 4 = 0 ∧ carry a (L-4) = 1) ∨
   (nextColumns a L 3 = 9 ∧ a 3 = 4 ∧
      carry a 4 = 0 ∧ carry a (L-4) = 0) ∨
   (nextColumns a L 3 = 9 ∧ a 3 = 9 ∧
      carry a 4 = 1 ∧ carry a (L-4) = 0))

/-- Output13,5,9,14 has necessary source6,12,14,6. Output13,5,9,9
has necessary source6,12,14,4 or6,12,14,9. All cases are nongrowing.
The statement does not assert that any source occurs on the196 orbit. -/
theorem thirteen_five_nine_predecessor_entry
    (a : Nat → Nat) (L : Nat) (ha : Admissible L a) (hL : 4 ≤ L)
    (h0 : nextColumns a L 0 = 13)
    (h1 : nextColumns a L 1 = 5)
    (h2 : nextColumns a L 2 = 9)
    (h3 : nextColumns a L 3 = 9 ∨ nextColumns a L 3 = 14) :
    ThirteenFiveNinePredecessorEntry a L := by
  have hc0 : carry a L = 0 := by
    by_cases hn : carry a L = 0
    · exact hn
    · exfalso
      have hb := carry_bounded a L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry a L = 1 := by omega
      have ho := next_column_overflow_outer a L ha.1 hg
      have hl : carry a 1 = a 0 / 10 := rfl
      rw [h0, hl] at ho
      omega
  have hw : nextWidth a L = L := by
    simp only [nextWidth, hc0, if_pos]
  have c0 := actual_nongrowth_cell a L 0 ha (by omega) hc0
  change NongrowthCell (a 0) 0 (carry a 1) (carry a L)
    (carry a (L-1)) (nextColumns a L 0) at c0
  rw [hc0, h0] at c0
  obtain ⟨ha0, hl1, hr1⟩ := thirteen_at_zero_zero c0
  have c1 := actual_nongrowth_cell a L 1 ha (by omega) hc0
  change NongrowthCell (a 1) (carry a 1) (carry a 2) (carry a (L-1))
    (carry a (L-2)) (nextColumns a L 1) at c1
  rw [hl1, hr1, h1] at c1
  obtain ⟨ha1, hl2, hr2⟩ := five_at_zero_one c1
  have c2 := actual_nongrowth_cell a L 2 ha (by omega) hc0
  change NongrowthCell (a 2) (carry a 2) (carry a 3) (carry a (L-2))
    (carry a (L-3)) (nextColumns a L 2) at c2
  rw [hl2, hr2, h2] at c2
  obtain ⟨ha2, hl3, hr3⟩ := nine_at_one_one c2
  have c3 := actual_nongrowth_cell a L 3 ha (by omega) hc0
  change NongrowthCell (a 3) (carry a 3) (carry a 4) (carry a (L-3))
    (carry a (L-4)) (nextColumns a L 3) at c3
  rw [hl3, hr3] at c3
  refine ⟨hc0, hw, ha0, ha1, ha2, ⟨hl1, hl2, hl3⟩,
    ⟨hr1, hr2, hr3⟩, ?_⟩
  rcases h3 with h9 | h14
  · rw [h9] at c3
    rcases nine_at_one_zero c3 with ⟨ha3, hl4, hr4⟩ | ⟨ha3, hl4, hr4⟩
    · exact Or.inr (Or.inl ⟨h9, ha3, hl4, hr4⟩)
    · exact Or.inr (Or.inr ⟨h9, ha3, hl4, hr4⟩)
  · rw [h14] at c3
    obtain ⟨ha3, hl4, hr4⟩ := fourteen_at_one_zero c3
    exact Or.inl ⟨h14, ha3, hl4, hr4⟩

#print axioms thirteen_five_nine_predecessor_entry

end P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor
