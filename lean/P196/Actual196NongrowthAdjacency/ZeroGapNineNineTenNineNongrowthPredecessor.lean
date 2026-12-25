import P196.Foundations.LychrelDigitSums

/-!
Necessary source coefficients and correlated actual carry cuts for a
nongrowth successor whose first four coefficients are9,9,10,9.
This is one supplied-edge statement, without a predecessor existence or
orbit occurrence claim.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def NineNineTenNineNongrowthEntry (a : Nat → Nat) (L : Nat) : Prop :=
  carry a L = 0 ∧ a 0 = 4 ∧
  carry a 1 = 0 ∧ carry a (L-1) = 1 ∧
  carry a (L-2) = 1 ∧ carry a 3 = 1 ∧ carry a (L-4) = 0 ∧
  ((a 1 = 9 ∧ a 2 = 15 ∧ carry a 2 = 0 ∧ carry a (L-3) = 0 ∧
      ((a 3 = 4 ∧ carry a 4 = 0) ∨ (a 3 = 9 ∧ carry a 4 = 1))) ∨
   (a 1 = 14 ∧ a 2 = 14 ∧ a 3 = 14 ∧
      carry a 2 = 1 ∧ carry a (L-3) = 1 ∧ carry a 4 = 1))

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

private theorem outer_nine
    {x u z : Nat} (hc : NongrowthCell x 0 u 0 z 9) :
    x = 4 ∧ u = 0 ∧ z = 1 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem nine_at_zero_one
    {x u z : Nat} (hc : NongrowthCell x 0 u 1 z 9) :
    (x = 9 ∧ u = 0 ∧ z = 1) ∨
    (x = 14 ∧ u = 1 ∧ z = 1) := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem ten_at_zero_one
    {x u z : Nat} (hc : NongrowthCell x 0 u 1 z 10) :
    x = 15 ∧ u = 1 ∧ z = 0 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem ten_at_one_one
    {x u z : Nat} (hc : NongrowthCell x 1 u 1 z 10) :
    x = 14 ∧ u = 1 ∧ z = 1 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem nine_at_one_zero
    {x u z : Nat} (hc : NongrowthCell x 1 u 0 z 9) :
    (x = 4 ∧ u = 0 ∧ z = 0) ∨
    (x = 9 ∧ u = 1 ∧ z = 0) := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem nine_at_one_one
    {x u z : Nat} (hc : NongrowthCell x 1 u 1 z 9) :
    x = 14 ∧ u = 1 ∧ z = 0 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

/-- An actual nongrowth successor beginning9,9,10,9 has one of three
correlated source heads. The literal low and reflected carry cuts are retained,
including the distinct outgoing carry in the source-fourth9 case. -/
theorem nine_nine_ten_nine_nongrowth_predecessor_entry
    (a : Nat → Nat) (L : Nat)
    (ha : Admissible L a) (hL : 4 ≤ L)
    (hc : carry a L = 0)
    (h0 : nextColumns a L 0 = 9)
    (h1 : nextColumns a L 1 = 9)
    (h2 : nextColumns a L 2 = 10)
    (h3 : nextColumns a L 3 = 9) :
    NineNineTenNineNongrowthEntry a L := by
  have hz : carry a 0 = 0 := rfl
  have c0 : NongrowthCell (a 0) 0 (carry a 1) 0 (carry a (L-1)) 9 := by
    simpa only [Nat.sub_zero, hz, hc, h0] using
      actual_nongrowth_cell a L 0 ha (by omega) hc
  obtain ⟨ha0, hl1, hh1⟩ := outer_nine c0
  have c1 : NongrowthCell (a 1) 0 (carry a 2) 1 (carry a (L-2)) 9 := by
    simpa only [hl1, hh1, h1] using
      actual_nongrowth_cell a L 1 ha (by omega) hc
  rcases nine_at_zero_one c1 with ⟨ha1, hl2, hh2⟩ | ⟨ha1, hl2, hh2⟩
  · have c2 : NongrowthCell (a 2) 0 (carry a 3) 1 (carry a (L-3)) 10 := by
      simpa only [hl2, hh2, h2] using
        actual_nongrowth_cell a L 2 ha (by omega) hc
    obtain ⟨ha2, hl3, hh3⟩ := ten_at_zero_one c2
    have c3 : NongrowthCell (a 3) 1 (carry a 4) 0 (carry a (L-4)) 9 := by
      simpa only [hl3, hh3, h3] using
        actual_nongrowth_cell a L 3 ha (by omega) hc
    rcases nine_at_one_zero c3 with ⟨ha3, hl4, hh4⟩ | ⟨ha3, hl4, hh4⟩
    · exact ⟨hc, ha0, hl1, hh1, hh2, hl3, hh4,
        Or.inl ⟨ha1, ha2, hl2, hh3, Or.inl ⟨ha3, hl4⟩⟩⟩
    · exact ⟨hc, ha0, hl1, hh1, hh2, hl3, hh4,
        Or.inl ⟨ha1, ha2, hl2, hh3, Or.inr ⟨ha3, hl4⟩⟩⟩
  · have c2 : NongrowthCell (a 2) 1 (carry a 3) 1 (carry a (L-3)) 10 := by
      simpa only [hl2, hh2, h2] using
        actual_nongrowth_cell a L 2 ha (by omega) hc
    obtain ⟨ha2, hl3, hh3⟩ := ten_at_one_one c2
    have c3 : NongrowthCell (a 3) 1 (carry a 4) 1 (carry a (L-4)) 9 := by
      simpa only [hl3, hh3, h3] using
        actual_nongrowth_cell a L 3 ha (by omega) hc
    obtain ⟨ha3, hl4, hh4⟩ := nine_at_one_one c3
    exact ⟨hc, ha0, hl1, hh1, hh2, hl3, hh4,
      Or.inr ⟨ha1, ha2, ha3, hl2, hh3, hl4⟩⟩

#print axioms nine_nine_ten_nine_nongrowth_predecessor_entry

end P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor
