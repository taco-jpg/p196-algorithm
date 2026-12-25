import P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor

/-!
A nongrowth successor beginning 2,7,7,7 determines the preceding four
coefficients and their actual low/reflected carry cuts. The public profile
is reused from the accepted second-predecessor module.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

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

private theorem two_at_zero_zero
    {x u z : Nat} (hc : NongrowthCell x 0 u 0 z 2) :
    x = 1 ∧ u = 0 ∧ z = 0 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem seven_at_zero_zero
    {x u z : Nat} (hc : NongrowthCell x 0 u 0 z 7) :
    x = 3 ∧ u = 0 ∧ z = 1 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem seven_at_zero_one
    {x u z : Nat} (hc : NongrowthCell x 0 u 1 z 7) :
    x = 13 ∧ u = 1 ∧ z = 1 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

private theorem seven_at_one_one
    {x u z : Nat} (hc : NongrowthCell x 1 u 1 z 7) :
    x = 13 ∧ u = 1 ∧ z = 0 := by
  rcases hc with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  omega

/-- The SAME actual nongrowth source has coefficient prefix 1,3,13,13,
low carries 0,0,1,1 and reflected carries 0,1,1,0. -/
theorem two_seven_seven_seven_nongrowth_predecessor_entry
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hc : carry q L = 0)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 7)
    (h3 : nextColumns q L 3 = 7) :
    PrefixCarryProfile q L 1 3 13 13 0 0 1 1 0 1 1 0 := by
  have hindices : 0 < L ∧ 1 < L ∧ 2 < L ∧ 3 < L := by
    clear ha hc h0 h1 h2 h3
    omega
  rcases hindices with ⟨hi0, hi1, hi2, hi3⟩
  have hz : carry q 0 = 0 := rfl
  have c0 : NongrowthCell (q 0) 0 (carry q 1) 0 (carry q (L-1)) 2 := by
    simpa only [Nat.sub_zero, hz, hc, h0] using
      actual_nongrowth_cell q L 0 ha hi0 hc
  obtain ⟨hq0, hl1, hr1⟩ := two_at_zero_zero c0
  have c1 : NongrowthCell (q 1) 0 (carry q 2) 0 (carry q (L-2)) 7 := by
    simpa only [hl1, hr1, h1] using
      actual_nongrowth_cell q L 1 ha hi1 hc
  obtain ⟨hq1, hl2, hr2⟩ := seven_at_zero_zero c1
  have c2 : NongrowthCell (q 2) 0 (carry q 3) 1 (carry q (L-3)) 7 := by
    simpa only [hl2, hr2, h2] using
      actual_nongrowth_cell q L 2 ha hi2 hc
  obtain ⟨hq2, hl3, hr3⟩ := seven_at_zero_one c2
  have c3 : NongrowthCell (q 3) 1 (carry q 4) 1 (carry q (L-4)) 7 := by
    simpa only [hl3, hr3, h3] using
      actual_nongrowth_cell q L 3 ha hi3 hc
  obtain ⟨hq3, hl4, hr4⟩ := seven_at_one_one c3
  exact ⟨hq0, hq1, hq2, hq3, hl1, hl2, hl3, hl4, hr1, hr2, hr3, hr4⟩

#print axioms two_seven_seven_seven_nongrowth_predecessor_entry

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor
