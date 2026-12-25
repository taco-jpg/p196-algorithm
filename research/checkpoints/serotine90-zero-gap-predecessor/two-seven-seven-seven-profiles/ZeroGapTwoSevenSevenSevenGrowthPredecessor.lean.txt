import P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor

/-!
A growth successor beginning 2,7,7,7 determines the preceding four
coefficients in terms of the SAME actual reflected carry cuts.
The necessary profile retains every reflected bit, including the final cut.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem outer_two
    (x u z : Nat) (hx : x ≤ 18) (hz : z ≤ 1)
    (hh : (x+z)/10 = 1) (he : 2+10*u = x+1) :
    x = 11 ∧ u = 1 := by
  have hxl : 9 ≤ x := by omega
  have hu : u = 1 := by omega
  exact ⟨by omega, hu⟩

private theorem shifted_seven
    (x u p r k : Nat) (hk : k ≤ 7)
    (he : 7+10*(u+p) = x+((7-k)+9*p)+p+r) :
    x+r = k+10*u := by
  omega

private theorem select_from_high
    (x k u h z : Nat)
    (hk : k ≤ 9) (hu : u ≤ 1) (hh : h ≤ 1) (hz : z ≤ 1)
    (hquot : h = (x+z)/10) (he : x+h = k+10*u) :
    x = k+9*h ∧ u = h := by
  have hcases : h = 0 ∨ h = 1 := by omega
  rcases hcases with hh0 | hh1
  · subst hh0
    have hx : x ≤ 9 := by omega
    have hu0 : u = 0 := by omega
    exact ⟨by omega, hu0⟩
  · subst hh1
    have hx : 9 ≤ x := by omega
    have hu1 : u = 1 := by omega
    exact ⟨by omega, hu1⟩

/-- A growth output prefix 2,7,7,7 has the SAME-source coefficient prefix
11, 5+9*r1, 2+9*r2, 5+9*r3, where every ri is its literal reflected carry.
The low cuts are 1,r1,r2,r3; the final reflected cut remains the actual r4. -/
theorem two_seven_seven_seven_growth_predecessor_entry
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hc : carry q L = 1)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 7)
    (h3 : nextColumns q L 3 = 7) :
    PrefixCarryProfile q L
      11 (5+9*carry q (L-1)) (2+9*carry q (L-2)) (5+9*carry q (L-3))
      1 (carry q (L-1)) (carry q (L-2)) (carry q (L-3))
      (carry q (L-1)) (carry q (L-2)) (carry q (L-3)) (carry q (L-4)) := by
  have hindices : 0 < L ∧ 1 < L ∧ 2 < L ∧ 3 < L := by
    clear ha hc h0 h1 h2 h3
    omega
  rcases hindices with ⟨hi0, hi1, hi2, hi3⟩
  have hsteps :
      L-1+1 = L ∧ L-2+1 = L-1 ∧ L-3+1 = L-2 := by
    clear ha hc h0 h1 h2 h3
    omega
  rcases hsteps with ⟨hp1, hp2, hp3⟩
  have hb := carry_bounded q L ha.2.2.1
  have hl2B : carry q 2 ≤ 1 := hb 2 (by omega)
  have hl3B : carry q 3 ≤ 1 := hb 3 (by omega)
  have hl4B : carry q 4 ≤ 1 := hb 4 hL
  have hr1B : carry q (L-1) ≤ 1 := hb (L-1) (by omega)
  have hr2B : carry q (L-2) ≤ 1 := hb (L-2) (by omega)
  have hr3B : carry q (L-3) ≤ 1 := hb (L-3) (by omega)
  have hr4B : carry q (L-4) ≤ 1 := hb (L-4) (by omega)

  have hback0 : (q 0+carry q (L-1))/10 = 1 := by
    simpa only [Nat.sub_zero, hc] using
      (folded_carry_transition q L 0 hi0 ha.2.2.2.1).2.symm
  have he0 := next_column_overflow_outer q L hi0 hc
  rw [h0] at he0
  obtain ⟨hq0, hl1⟩ := outer_two (q 0) (carry q 1) (carry q (L-1))
    (ha.2.2.1 0 hi0) hr1B hback0 he0

  have hback1 : carry q (L-1) = (q 1+carry q (L-2))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition q L 1 hi1 ha.2.2.2.1).2
  have he1 := next_column_overflow_interior q L 1 (by decide) hi1 ha.2.2.2.1 hc
  change nextColumns q L 1+10*(carry q 2+carry q (L-1+1)) =
    q 1+q 0+carry q 1+carry q (L-1) at he1
  rw [h1, hp1, hc, hq0, hl1] at he1
  have hs1 := shifted_seven (q 1) (carry q 2) 1 (carry q (L-1)) 5
    (by decide) he1
  obtain ⟨hq1, hl2⟩ := select_from_high
    (q 1) 5 (carry q 2) (carry q (L-1)) (carry q (L-2))
    (by decide) hl2B hr1B hr2B hback1 hs1

  have hback2 : carry q (L-2) = (q 2+carry q (L-3))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition q L 2 hi2 ha.2.2.2.1).2
  have he2 := next_column_overflow_interior q L 2 (by decide) hi2 ha.2.2.2.1 hc
  change nextColumns q L 2+10*(carry q 3+carry q (L-2+1)) =
    q 2+q 1+carry q 2+carry q (L-2) at he2
  rw [h2, hp2, hq1, hl2] at he2
  have hs2 := shifted_seven (q 2) (carry q 3)
    (carry q (L-1)) (carry q (L-2)) 2 (by decide) he2
  obtain ⟨hq2, hl3⟩ := select_from_high
    (q 2) 2 (carry q 3) (carry q (L-2)) (carry q (L-3))
    (by decide) hl3B hr2B hr3B hback2 hs2

  have hback3 : carry q (L-3) = (q 3+carry q (L-4))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition q L 3 hi3 ha.2.2.2.1).2
  have he3 := next_column_overflow_interior q L 3 (by decide) hi3 ha.2.2.2.1 hc
  change nextColumns q L 3+10*(carry q 4+carry q (L-3+1)) =
    q 3+q 2+carry q 3+carry q (L-3) at he3
  rw [h3, hp3, hq2, hl3] at he3
  have hs3 := shifted_seven (q 3) (carry q 4)
    (carry q (L-2)) (carry q (L-3)) 5 (by decide) he3
  obtain ⟨hq3, hl4⟩ := select_from_high
    (q 3) 5 (carry q 4) (carry q (L-3)) (carry q (L-4))
    (by decide) hl4B hr3B hr4B hback3 hs3

  exact ⟨hq0, hq1, hq2, hq3, hl1, hl2, hl3, hl4, rfl, rfl, rfl, rfl⟩

#print axioms two_seven_seven_seven_growth_predecessor_entry

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor
