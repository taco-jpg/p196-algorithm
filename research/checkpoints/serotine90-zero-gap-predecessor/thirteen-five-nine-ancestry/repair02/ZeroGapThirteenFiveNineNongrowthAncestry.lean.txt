import P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor

/-!
SOURCE_ONLY_NATIVE_PENDING.
The nongrowing incoming branch of the accepted 13,5,9 predecessor entry.
Every ancestry conclusion retains all supplied finite-width joins. In
particular, the forced earlier growth clock requires the extra r -> h edge;
an immediate nongrowing h -> q edge is not excluded by itself.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor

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

private theorem growing_interior_emission
    (r : Nat → Nat) (L i : Nat) (hr : Admissible L r)
    (hi0 : 1 ≤ i) (hi : i < L) (hc : carry r L = 1) :
    nextColumns r L i =
      (r i+carry r i)%10+(r (i-1)+carry r (L-i))%10 := by
  have hidx : L-i < L := by omega
  have hiSym : L-1-(i-1) = L-i := by omega
  have hsym : r (L-i) = r (i-1) := by
    rw [← hiSym]
    exact (hr.2.2.2.1 (i-1) (by omega)).symm
  simpa only [extended, if_pos hidx, output, hsym] using
    folded_emission_overflow r L i hi hc

/-- Correlated source coefficients and all four actual low/reflected cuts. -/
def SixTwelveFourteenNongrowthEntry (q : Nat → Nat) (L : Nat) : Prop :=
  carry q L = 0 ∧ nextWidth q L = L ∧
  q 0 = 3 ∧ q 1 = 6 ∧ q 2 = 7 ∧
  (carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ carry q 4 = 0) ∧
  (carry q (L-1) = 0 ∧ carry q (L-2) = 0 ∧ carry q (L-3) = 0) ∧
  ((nextColumns q L 3 = 6 ∧ q 3 = 3 ∧ carry q (L-4) = 0) ∨
   (nextColumns q L 3 = 4 ∧ q 3 = 2 ∧ carry q (L-4) = 0) ∨
   (nextColumns q L 3 = 9 ∧ q 3 = 4 ∧ carry q (L-4) = 1))

/-- This is a necessary physical predecessor profile, with no orbit claim. -/
theorem nongrowth_six_twelve_fourteen_predecessor_entry
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hqNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 6)
    (h1 : nextColumns q L 1 = 12)
    (h2 : nextColumns q L 2 = 14)
    (h3 : nextColumns q L 3 = 6 ∨ nextColumns q L 3 = 4 ∨
      nextColumns q L 3 = 9) :
    SixTwelveFourteenNongrowthEntry q L := by
  have hw : nextWidth q L = L := by
    simp only [nextWidth, hqNG, if_pos]
  have c0 := actual_nongrowth_cell q L 0 hq (by omega) hqNG
  change NongrowthCell (q 0) 0 (carry q 1) (carry q L)
    (carry q (L-1)) (nextColumns q L 0) at c0
  rw [hqNG, h0] at c0
  have hfirst : q 0 = 3 ∧ carry q 1 = 0 ∧ carry q (L-1) = 0 := by
    rcases c0 with ⟨hx, _, huB, _, hz, hu, hh, he⟩
    omega
  obtain ⟨hq0, hl1, hr1⟩ := hfirst
  have c1 := actual_nongrowth_cell q L 1 hq (by omega) hqNG
  change NongrowthCell (q 1) (carry q 1) (carry q 2) (carry q (L-1))
    (carry q (L-2)) (nextColumns q L 1) at c1
  rw [hl1, hr1, h1] at c1
  have hsecond : q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-2) = 0 := by
    rcases c1 with ⟨hx, _, huB, _, hz, hu, hh, he⟩
    omega
  obtain ⟨hq1, hl2, hr2⟩ := hsecond
  have c2 := actual_nongrowth_cell q L 2 hq (by omega) hqNG
  change NongrowthCell (q 2) (carry q 2) (carry q 3) (carry q (L-2))
    (carry q (L-3)) (nextColumns q L 2) at c2
  rw [hl2, hr2, h2] at c2
  have hthird : q 2 = 7 ∧ carry q 3 = 0 ∧ carry q (L-3) = 0 := by
    rcases c2 with ⟨hx, _, huB, _, hz, hu, hh, he⟩
    omega
  obtain ⟨hq2, hl3, hr3⟩ := hthird
  have c3 := actual_nongrowth_cell q L 3 hq (by omega) hqNG
  change NongrowthCell (q 3) (carry q 3) (carry q 4) (carry q (L-3))
    (carry q (L-4)) (nextColumns q L 3) at c3
  rw [hl3, hr3] at c3
  rcases c3 with ⟨hx, _, huB, _, hz, hu, hh, he⟩
  have hl4 : carry q 4 = 0 := by
    rcases h3 with h6 | h4 | h9 <;> omega
  refine ⟨hqNG, hw, hq0, hq1, hq2, ⟨hl1, hl2, hl3, hl4⟩,
    ⟨hr1, hr2, hr3⟩, ?_⟩
  rcases h3 with h6 | h4 | h9
  · exact Or.inl ⟨h6, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨h4, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨h9, by omega, by omega⟩)

private theorem one_thirteen_not_next_columns
    (r : Nat → Nat) (R : Nat) (hr : Admissible R r) (hR : 2 ≤ R)
    (h0 : nextColumns r R 0 = 1)
    (h1 : nextColumns r R 1 = 13) : False := by
  by_cases hrNG : carry r R = 0
  · have c0 := actual_nongrowth_cell r R 0 hr hr.1 hrNG
    change NongrowthCell (r 0) 0 (carry r 1) (carry r R)
      (carry r (R-1)) (nextColumns r R 0) at c0
    rw [hrNG, h0] at c0
    rcases c0 with ⟨hx, _, huB, _, hz, hu, hh, he⟩
    have hpositive := hr.2.1
    omega
  · have hbound := carry_bounded r R hr.2.2.1 R (Nat.le_refl R)
    have hrG : carry r R = 1 := by omega
    have hOuter := next_column_overflow_outer r R hr.1 hrG
    have hl1 : carry r 1 = r 0/10 := by simp only [carry, Nat.add_zero]
    have hx := hr.2.2.1 0 hr.1
    have hpositive := hr.2.1
    have hr0 : r 0 = 10 := by omega
    have hb := carry_bounded r R hr.2.2.1 (R-1) (by omega)
    have he := growing_interior_emission r R 1 hr (by decide) (by omega) hrG
    change nextColumns r R 1 =
      (r 1+carry r 1)%10+(r 0+carry r (R-1))%10 at he
    have hmod : (r 1+carry r 1)%10 < 10 := Nat.mod_lt _ (by decide)
    rw [h1, hr0] at he
    omega

private theorem two_incoming_three_six_forces_growth
    (r h : Nat → Nat) (R H Q : Nat)
    (hr : Admissible R r) (hh : Admissible H h) (hQ : 4 ≤ Q)
    (hwRH : nextWidth r R = H)
    (hrh : ∀ i, i < H → nextColumns r R i = h i)
    (hwHQ : nextWidth h H = Q)
    (h0 : nextColumns h H 0 = 3)
    (h1 : nextColumns h H 1 = 6) : carry h H = 1 := by
  have hb := carry_bounded h H hh.2.2.1 H (Nat.le_refl H)
  by_cases hhNG : carry h H = 0
  · have hHQ : H = Q := by
      simpa only [nextWidth, hhNG, if_pos] using hwHQ
    have hH : 4 ≤ H := by omega
    have hR : 2 ≤ R := by
      unfold nextWidth at hwRH
      split at hwRH <;> omega
    have c0 := actual_nongrowth_cell h H 0 hh hh.1 hhNG
    change NongrowthCell (h 0) 0 (carry h 1) (carry h H)
      (carry h (H-1)) (nextColumns h H 0) at c0
    rw [hhNG, h0] at c0
    have hout : h 0 = 1 ∧ carry h 1 = 0 ∧ carry h (H-1) = 1 := by
      rcases c0 with ⟨hx, _, huB, _, hz, hu, hhigh, he⟩
      omega
    obtain ⟨hh0, hl1, hr1⟩ := hout
    have c1 := actual_nongrowth_cell h H 1 hh (by omega) hhNG
    change NongrowthCell (h 1) (carry h 1) (carry h 2) (carry h (H-1))
      (carry h (H-2)) (nextColumns h H 1) at c1
    rw [hl1, hr1, h1] at c1
    have hh1 : h 1 = 13 := by
      rcases c1 with ⟨hx, _, huB, _, hz, hu, hhigh, he⟩
      omega
    exact False.elim (one_thirteen_not_next_columns r R hr hR
      ((hrh 0 (by omega)).trans hh0) ((hrh 1 (by omega)).trans hh1))
  · omega

/-- The first two interior alternatives retain their own actual carry cuts.
The fourth output is at least 3; output 3 forces the displayed 13,9 tail. -/
def ThreeSixSevenGrowingEntry (h : Nat → Nat) (L : Nat) : Prop :=
  carry h L = 1 ∧ nextWidth h L = L+1 ∧
  h 0 = 12 ∧ carry h 1 = 1 ∧
  ((h 1 = 3 ∧ carry h 2 = 0 ∧ carry h (L-1) = 0) ∨
   (h 1 = 12 ∧ carry h 2 = 1 ∧ carry h (L-1) = 1)) ∧
  ((h 2 = 4 ∧ carry h 3 = 0 ∧ carry h (L-2) = 0) ∨
   (h 2 = 13 ∧ carry h 3 = 1 ∧ carry h (L-2) = 1)) ∧
  3 ≤ nextColumns h L 3 ∧
  (nextColumns h L 3 = 3 →
    h 2 = 13 ∧ h 3 = 9 ∧ carry h 3 = 1 ∧ carry h 4 = 1 ∧
      carry h (L-3) = 0 ∧ carry h (L-4) = 0)

private theorem growing_six_scalar
    (x u r z : Nat) (hx : x ≤ 18) (hr : r ≤ 1) (hz : z ≤ 1)
    (hu : u = (x+1)/10) (hh : r = (x+z)/10)
    (he : 6 = (x+1)%10+(12+r)%10) :
    (x = 3 ∧ u = 0 ∧ r = 0) ∨ (x = 12 ∧ u = 1 ∧ r = 1) := by
  have hrcases : r = 0 ∨ r = 1 := by omega
  rcases hrcases with hr0 | hr1
  · subst hr0
    change 6 = (x+1)%10+2 at he
    have hx3 : x = 3 := by omega
    have hu0 : u = 0 := by simpa only [hx3] using hu
    exact Or.inl ⟨hx3, hu0, rfl⟩
  · subst hr1
    change 6 = (x+1)%10+3 at he
    have hx12 : x = 12 := by omega
    have hu1 : u = 1 := by simpa only [hx12] using hu
    exact Or.inr ⟨hx12, hu1, rfl⟩

private theorem growing_seven_scalar
    (x l d u r z : Nat) (hx : x ≤ 18) (hr : r ≤ 1) (hz : z ≤ 1)
    (hprev : (d = 3 ∧ l = 0) ∨ (d = 12 ∧ l = 1))
    (hu : u = (x+l)/10) (hh : r = (x+z)/10)
    (he : 7 = (x+l)%10+(d+r)%10) :
    (x = 4 ∧ u = 0 ∧ r = 0) ∨ (x = 13 ∧ u = 1 ∧ r = 1) := by
  have hrcases : r = 0 ∨ r = 1 := by omega
  rcases hprev with ⟨hd3, hl0⟩ | ⟨hd12, hl1⟩
  · subst hd3
    subst hl0
    rcases hrcases with hr0 | hr1
    · subst hr0
      change 7 = x%10+3 at he
      change u = x/10 at hu
      have hx4 : x = 4 := by omega
      have hu0 : u = 0 := by simpa only [hx4] using hu
      exact Or.inl ⟨hx4, hu0, rfl⟩
    · subst hr1
      change 7 = x%10+4 at he
      change u = x/10 at hu
      have hx13 : x = 13 := by omega
      have hu1 : u = 1 := by simpa only [hx13] using hu
      exact Or.inr ⟨hx13, hu1, rfl⟩
  · subst hd12
    subst hl1
    rcases hrcases with hr0 | hr1
    · subst hr0
      change 7 = (x+1)%10+2 at he
      have hx4 : x = 4 := by omega
      have hu0 : u = 0 := by simpa only [hx4] using hu
      exact Or.inl ⟨hx4, hu0, rfl⟩
    · subst hr1
      change 7 = (x+1)%10+3 at he
      have hx13 : x = 13 := by omega
      have hu1 : u = 1 := by simpa only [hx13] using hu
      exact Or.inr ⟨hx13, hu1, rfl⟩

private theorem growing_three_scalar
    (x u r z : Nat) (hx : x ≤ 18) (hr : r ≤ 1) (hz : z ≤ 1)
    (hu : u = (x+1)/10) (hh : r = (x+z)/10)
    (he : 3 = (x+1)%10+(13+r)%10) :
    x = 9 ∧ u = 1 ∧ r = 0 ∧ z = 0 := by
  have hrcases : r = 0 ∨ r = 1 := by omega
  rcases hrcases with hr0 | hr1
  · subst hr0
    change 3 = (x+1)%10+3 at he
    have hx9 : x = 9 := by omega
    have hu1 : u = 1 := by simpa only [hx9] using hu
    have hz0 : z = 0 := by
      rw [hx9] at hh
      omega
    exact ⟨hx9, hu1, rfl, hz0⟩
  · subst hr1
    change 3 = (x+1)%10+4 at he
    omega

theorem growing_three_six_seven_predecessor_entry
    (h : Nat → Nat) (L : Nat) (hh : Admissible L h) (hL : 4 ≤ L)
    (hhG : carry h L = 1)
    (h0 : nextColumns h L 0 = 3)
    (h1 : nextColumns h L 1 = 6)
    (h2 : nextColumns h L 2 = 7) :
    ThreeSixSevenGrowingEntry h L := by
  have hb := carry_bounded h L hh.2.2.1
  have hx0 := hh.2.2.1 0 hh.1
  have hl1Bound := hb 1 (by omega)
  have hr1Bound := hb (L-1) (by omega)
  have hl1Eq : carry h 1 = h 0/10 := by simp only [carry, Nat.add_zero]
  have hh0Eq : 1 = (h 0+carry h (L-1))/10 := by
    simpa only [Nat.sub_zero, hhG] using
      (folded_carry_transition h L 0 hh.1 hh.2.2.2.1).2
  have hOuter := next_column_overflow_outer h L hh.1 hhG
  have hhead : h 0 = 12 ∧ carry h 1 = 1 := by omega
  obtain ⟨hh0, hl1⟩ := hhead
  have hw : nextWidth h L = L+1 := by
    simp only [nextWidth, hhG, Nat.one_ne_zero, if_false]
  have hx1 := hh.2.2.1 1 (by omega)
  have hr2Bound := hb (L-2) (by omega)
  have hl2Eq : carry h 2 = (h 1+carry h 1)/10 := rfl
  have hh1Eq : carry h (L-1) = (h 1+carry h (L-2))/10 := by
    have heq : L-1-1 = L-2 := by omega
    simpa only [heq] using
      (folded_carry_transition h L 1 (by omega) hh.2.2.2.1).2
  have he1 := growing_interior_emission h L 1 hh (by decide) (by omega) hhG
  change nextColumns h L 1 =
    (h 1+carry h 1)%10+(h 0+carry h (L-1))%10 at he1
  rw [h1, hh0, hl1] at he1
  have hfirst :
      (h 1 = 3 ∧ carry h 2 = 0 ∧ carry h (L-1) = 0) ∨
      (h 1 = 12 ∧ carry h 2 = 1 ∧ carry h (L-1) = 1) := by
    exact growing_six_scalar
      (h 1) (carry h 2) (carry h (L-1)) (carry h (L-2))
      hx1 hr1Bound hr2Bound
      (by simpa only [hl1] using hl2Eq) hh1Eq he1
  have hx2 := hh.2.2.1 2 (by omega)
  have hr3Bound := hb (L-3) (by omega)
  have hl3Eq : carry h 3 = (h 2+carry h 2)/10 := rfl
  have hh2Eq : carry h (L-2) = (h 2+carry h (L-3))/10 := by
    have heq : L-1-2 = L-3 := by omega
    simpa only [heq] using
      (folded_carry_transition h L 2 (by omega) hh.2.2.2.1).2
  have he2 := growing_interior_emission h L 2 hh (by decide) (by omega) hhG
  change nextColumns h L 2 =
    (h 2+carry h 2)%10+(h 1+carry h (L-2))%10 at he2
  rw [h2] at he2
  have hsecond :
      (h 2 = 4 ∧ carry h 3 = 0 ∧ carry h (L-2) = 0) ∨
      (h 2 = 13 ∧ carry h 3 = 1 ∧ carry h (L-2) = 1) := by
    exact growing_seven_scalar
      (h 2) (carry h 2) (h 1) (carry h 3)
      (carry h (L-2)) (carry h (L-3))
      hx2 hr2Bound hr3Bound
      (by
        rcases hfirst with ⟨hx, hl, _⟩ | ⟨hx, hl, _⟩
        · exact Or.inl ⟨hx, hl⟩
        · exact Or.inr ⟨hx, hl⟩)
      hl3Eq hh2Eq he2
  have he3 := growing_interior_emission h L 3 hh (by decide) (by omega) hhG
  change nextColumns h L 3 =
    (h 3+carry h 3)%10+(h 2+carry h (L-3))%10 at he3
  have hLower : 3 ≤ nextColumns h L 3 := by
    rcases hsecond with ⟨hh2, hl3, hr2⟩ | ⟨hh2, hl3, hr2⟩
    · rw [hh2] at he3
      omega
    · rw [hh2] at he3
      omega
  refine ⟨hhG, hw, hh0, hl1, hfirst, hsecond, hLower, ?_⟩
  intro heq3
  have hx3 := hh.2.2.1 3 (by omega)
  have hr4Bound := hb (L-4) (by omega)
  have hl4Eq : carry h 4 = (h 3+carry h 3)/10 := rfl
  have hh3Eq : carry h (L-3) = (h 3+carry h (L-4))/10 := by
    have heq : L-1-3 = L-4 := by omega
    simpa only [heq] using
      (folded_carry_transition h L 3 (by omega) hh.2.2.2.1).2
  rcases hsecond with ⟨hh2, hl3, hr2⟩ | ⟨hh2, hl3, hr2⟩
  · rw [heq3, hh2] at he3
    omega
  · rw [heq3, hh2, hl3] at he3
    obtain ⟨hh3, hl4, hr3, hr4⟩ := growing_three_scalar
      (h 3) (carry h 4) (carry h (L-3)) (carry h (L-4))
      hx3 hr3Bound hr4Bound
      (by simpa only [hl3] using hl4Eq) hh3Eq he3
    exact ⟨hh2, hh3, hl3, hl4, hr3, hr4⟩


private theorem growing_nine_trap_impossible
    (h q : Nat → Nat) (L Q : Nat)
    (hh : Admissible L h) (hq : Admissible Q q) (hL : 4 ≤ L)
    (hQ : Q = L+1) (hhG : carry h L = 1)
    (hjoin : ∀ i, i < Q → nextColumns h L i = q i)
    (h0 : h 0 = 12) (h3 : h 3 = 9)
    (hl4 : carry h 4 = 1) (hr4 : carry h (L-4) = 0)
    (hq4 : carry q (Q-4) = 0) : False := by
  have advance (i : Nat) (hi0 : 4 ≤ i) (hi : i < L)
      (hprev : h (i-1) = 9) (hlow : carry h i = 1)
      (hhigh : carry h (L-i) = 0) (hqhigh : carry q (Q-i) = 0) :
      h i = 9 ∧ carry h (i+1) = 1 ∧
        carry h (L-(i+1)) = 0 ∧ carry q (Q-(i+1)) = 0 := by
    have hiQ : i < Q := by omega
    have hx := hh.2.2.1 i hi
    have hz := carry_bounded h L hh.2.2.1 (L-(i+1)) (by omega)
    have hlowEq : carry h (i+1) = (h i+carry h i)/10 := rfl
    have hhighEq := (folded_carry_transition h L i hi hh.2.2.2.1).2
    have hqhighEq := (folded_carry_transition q Q i hiQ hq.2.2.2.1).2
    have hindH : L-1-i = L-(i+1) := by omega
    have hindQ : Q-1-i = Q-(i+1) := by omega
    rw [hindH, hhigh] at hhighEq
    rw [hindQ, hqhigh] at hqhighEq
    have he := growing_interior_emission h L i hh (by omega) hi hhG
    rw [hprev, hlow, hhigh] at he
    have hj := hjoin i hiQ
    exact ⟨by omega, by omega, by omega, by omega⟩
  have strip : ∀ n, n+4 ≤ L →
      h (n+3) = 9 ∧ carry h (n+4) = 1 ∧
        carry h (L-(n+4)) = 0 ∧ carry q (Q-(n+4)) = 0 := by
    intro n
    induction n with
    | zero =>
        intro hn
        exact ⟨h3, hl4, hr4, hq4⟩
    | succ n ih =>
        intro hn
        obtain ⟨hprev, hlow, hhigh, hqhigh⟩ := ih (by omega)
        have hpred : n+4-1 = n+3 := by omega
        have hprev' : h (n+4-1) = 9 := by
          simpa only [hpred] using hprev
        have hn0 : Nat.succ n+3 = n+4 := by omega
        have hn1 : Nat.succ n+4 = n+4+1 := by omega
        rw [hn0, hn1]
        exact advance (n+4) (by omega) (by omega) hprev' hlow hhigh hqhigh
  have hlast := (strip (L-4) (by omega)).1
  have hindex : L-4+3 = L-1 := by omega
  rw [hindex] at hlast
  have hsym := hh.2.2.2.1 0 hh.1
  simp only [Nat.sub_zero] at hsym
  omega

/-- Three supplied, complete predecessor joins force the a3=9 branch.
The a3=4 branch violates the growing fourth-output bound. The a3=6
branch forces the nine trap to the far endpoint and violates symmetry.
The accepted entry, new profiles, and all actual clocks remain correlated. -/
theorem thirteen_five_nine_nongrowth_ancestry_entry
    (r h q a : Nat → Nat) (R H Q A : Nat)
    (hr : Admissible R r) (hh : Admissible H h)
    (hq : Admissible Q q) (ha : Admissible A a) (hA : 5 ≤ A)
    (hwRH : nextWidth r R = H)
    (hrh : ∀ i, i < H → nextColumns r R i = h i)
    (hwHQ : nextWidth h H = Q)
    (hhq : ∀ i, i < Q → nextColumns h H i = q i)
    (hwQA : nextWidth q Q = A)
    (hqa : ∀ i, i < A → nextColumns q Q i = a i)
    (hqNG : carry q Q = 0)
    (h0 : nextColumns a A 0 = 13)
    (h1 : nextColumns a A 1 = 5)
    (h2 : nextColumns a A 2 = 9)
    (h3 : nextColumns a A 3 = 9 ∨ nextColumns a A 3 = 14) :
    ThirteenFiveNinePredecessorEntry a A ∧
    SixTwelveFourteenNongrowthEntry q Q ∧
    ThreeSixSevenGrowingEntry h H ∧ carry r R = 0 ∧
    R = H ∧ A = Q ∧ Q = H+1 ∧
    nextColumns a A 3 = 9 ∧ a 3 = 9 ∧ q 3 = 4 ∧
    carry a 4 = 1 ∧ carry a (A-4) = 0 ∧
    carry q 4 = 0 ∧ carry q (Q-4) = 1 := by
  have hEntry := thirteen_five_nine_predecessor_entry
    a A ha (by omega) h0 h1 h2 h3
  have hQA : Q = A := by
    simpa only [nextWidth, hqNG, if_pos] using hwQA
  have hQ : 5 ≤ Q := by omega
  rcases hEntry with
    ⟨haNG, haWidth, ha0, ha1, ha2, haLow, haHigh, hFourth⟩
  have hRetained : ThirteenFiveNinePredecessorEntry a A :=
    ⟨haNG, haWidth, ha0, ha1, ha2, haLow, haHigh, hFourth⟩
  have hq0 : nextColumns q Q 0 = 6 := (hqa 0 (by omega)).trans ha0
  have hq1 : nextColumns q Q 1 = 12 := (hqa 1 (by omega)).trans ha1
  have hq2 : nextColumns q Q 2 = 14 := (hqa 2 (by omega)).trans ha2
  have hq3 : nextColumns q Q 3 = 6 ∨ nextColumns q Q 3 = 4 ∨
      nextColumns q Q 3 = 9 := by
    have he := hqa 3 (by omega)
    rcases hFourth with hSix | hFour | hNine
    · exact Or.inl (he.trans hSix.2.1)
    · exact Or.inr (Or.inl (he.trans hFour.2.1))
    · exact Or.inr (Or.inr (he.trans hNine.2.1))
  have hQEntry := nongrowth_six_twelve_fourteen_predecessor_entry
    q Q hq (by omega) hqNG hq0 hq1 hq2 hq3
  have hqHead0 : q 0 = 3 := hQEntry.2.2.1
  have hqHead1 : q 1 = 6 := hQEntry.2.2.2.1
  have hqHead2 : q 2 = 7 := hQEntry.2.2.2.2.1
  have hh0 : nextColumns h H 0 = 3 := (hhq 0 (by omega)).trans hqHead0
  have hh1 : nextColumns h H 1 = 6 := (hhq 1 (by omega)).trans hqHead1
  have hh2 : nextColumns h H 2 = 7 := (hhq 2 (by omega)).trans hqHead2
  have hhG := two_incoming_three_six_forces_growth
    r h R H Q hr hh (by omega) hwRH hrh hwHQ hh0 hh1
  have hHQ : Q = H+1 := by
    simpa only [nextWidth, hhG, Nat.one_ne_zero, if_false] using hwHQ.symm
  have hH : 4 ≤ H := by omega
  have hHEntry := growing_three_six_seven_predecessor_entry
    h H hh hH hhG hh0 hh1 hh2
  have hhHead0 : h 0 = 12 := hHEntry.2.2.1
  have hrNG : carry r R = 0 := by
    by_cases hn : carry r R = 0
    · exact hn
    · have hb := carry_bounded r R hr.2.2.1 R (Nat.le_refl R)
      have hrG : carry r R = 1 := by omega
      have ho := next_column_overflow_outer r R hr.1 hrG
      have hl : carry r 1 = r 0/10 := by simp only [carry, Nat.add_zero]
      have hx := hr.2.2.1 0 hr.1
      have hy : nextColumns r R 0 = 12 := (hrh 0 (by omega)).trans hhHead0
      omega
  have hRH : R = H := by
    simpa only [nextWidth, hrNG, if_pos] using hwRH
  have hLower : 3 ≤ nextColumns h H 3 := hHEntry.2.2.2.2.2.2.1
  have hThree := hHEntry.2.2.2.2.2.2.2
  have hCorr := hQEntry.2.2.2.2.2.2.2
  have hqa3 := hqa 3 (by omega)
  have hhq3 := hhq 3 (by omega)
  refine ⟨hRetained, hQEntry, hHEntry, hrNG, hRH, hQA.symm, hHQ, ?_⟩
  rcases hFourth with hSix | hFour | hNine
  · have haFourth : a 3 = 6 := hSix.2.1
    have hqFourth : q 3 = 3 ∧ carry q (Q-4) = 0 := by
      rcases hCorr with ⟨hy, hx, hc⟩ | ⟨hy, hx, hc⟩ | ⟨hy, hx, hc⟩ <;> omega
    have hhFourth : nextColumns h H 3 = 3 := hhq3.trans hqFourth.1
    obtain ⟨hh2', hh3', hl3, hl4, hr3, hr4⟩ := hThree hhFourth
    exact False.elim (growing_nine_trap_impossible h q H Q hh hq hH hHQ
      hhG hhq hhHead0 hh3' hl4 hr4 hqFourth.2)
  · have haFourth : a 3 = 4 := hFour.2.1
    have hqFourth : q 3 = 2 := by
      rcases hCorr with ⟨hy, hx, hc⟩ | ⟨hy, hx, hc⟩ | ⟨hy, hx, hc⟩ <;> omega
    omega
  · have haFourth : a 3 = 9 := hNine.2.1
    have hqFourth : q 3 = 4 ∧ carry q (Q-4) = 1 := by
      rcases hCorr with ⟨hy, hx, hc⟩ | ⟨hy, hx, hc⟩ | ⟨hy, hx, hc⟩ <;> omega
    have hlq4 : carry q 4 = 0 := hQEntry.2.2.2.2.2.1.2.2.2
    exact ⟨hNine.1, hNine.2.1, hqFourth.1, hNine.2.2.1,
      hNine.2.2.2, hlq4, hqFourth.2⟩

/-- A literal immediate NG -> NG -> NG chain. It has no asserted earlier
row and is not asserted to occur on the actual 196 orbit. -/
def immediateControlH : Nat → Nat
  | 0 => 1
  | 1 => 13
  | 2 => 3
  | 3 => 1
  | 4 => 13
  | 5 => 13
  | 6 => 1
  | 7 => 3
  | 8 => 13
  | 9 => 1
  | _ => 0

def immediateControlQ : Nat → Nat
  | 0 => 3
  | 1 => 6
  | 2 => 7
  | 3 => 3
  | 4 => 7
  | 5 => 7
  | 6 => 3
  | 7 => 7
  | 8 => 6
  | 9 => 3
  | _ => 0

def immediateControlA : Nat → Nat
  | 0 => 6
  | 1 => 12
  | 2 => 14
  | 3 => 6
  | 4 => 14
  | 5 => 14
  | 6 => 6
  | 7 => 14
  | 8 => 12
  | 9 => 6
  | _ => 0

private theorem checked_ten (P : Nat → Prop) [DecidablePred P]
    (h : (List.range 10).all (fun i => decide (P i)) = true) :
    ∀ i, i < 10 → P i := by
  intro i hi
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_range.mpr hi))

private theorem admissible_ten
    (s : Nat → Nat) (h0 : 0 < s 0)
    (hb : (List.range 10).all (fun i => decide (s i ≤ 18)) = true)
    (hs : (List.range 10).all (fun i => decide (s i = s (10-1-i))) = true) :
    Admissible 10 s := by
  refine ⟨by decide, h0, checked_ten (fun i => s i ≤ 18) hb,
    checked_ten (fun i => s i = s (10-1-i)) hs, ?_⟩
  intro i hi hmid
  omega

/-- This control validates the necessity of retaining the extra r -> h
premise in the ancestry theorem. Its a3=6 and q3=3 branch is physical. -/
theorem immediate_nongrowth_three_row_control :
    Admissible 10 immediateControlH ∧
    Admissible 10 immediateControlQ ∧
    Admissible 10 immediateControlA ∧
    carry immediateControlH 10 = 0 ∧
    carry immediateControlQ 10 = 0 ∧
    carry immediateControlA 10 = 0 ∧
    nextWidth immediateControlH 10 = 10 ∧
    nextWidth immediateControlQ 10 = 10 ∧
    nextWidth immediateControlA 10 = 10 ∧
    (∀ i, i < 10 → nextColumns immediateControlH 10 i = immediateControlQ i) ∧
    (∀ i, i < 10 → nextColumns immediateControlQ 10 i = immediateControlA i) ∧
    ThirteenFiveNinePredecessorEntry immediateControlA 10 ∧
    SixTwelveFourteenNongrowthEntry immediateControlQ 10 ∧
    immediateControlH 0 = 1 ∧ immediateControlH 1 = 13 ∧
    immediateControlQ 3 = 3 ∧ immediateControlA 3 = 6 ∧
    nextColumns immediateControlA 10 3 = 14 := by
  have hh : Admissible 10 immediateControlH :=
    admissible_ten immediateControlH (by decide) (by decide) (by decide)
  have hq : Admissible 10 immediateControlQ :=
    admissible_ten immediateControlQ (by decide) (by decide) (by decide)
  have ha : Admissible 10 immediateControlA :=
    admissible_ten immediateControlA (by decide) (by decide) (by decide)
  exact ⟨hh, hq, ha, by decide, by decide, by decide,
    by decide, by decide, by decide,
    checked_ten (fun i => nextColumns immediateControlH 10 i = immediateControlQ i)
      (by decide),
    checked_ten (fun i => nextColumns immediateControlQ 10 i = immediateControlA i)
      (by decide),
    thirteen_five_nine_predecessor_entry immediateControlA 10 ha (by decide)
      (by decide) (by decide) (by decide) (Or.inr (by decide)),
    nongrowth_six_twelve_fourteen_predecessor_entry immediateControlQ 10 hq
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by decide)),
    by decide, by decide, by decide, by decide, by decide⟩

#print axioms nongrowth_six_twelve_fourteen_predecessor_entry
#print axioms growing_three_six_seven_predecessor_entry
#print axioms thirteen_five_nine_nongrowth_ancestry_entry
#print axioms immediate_nongrowth_three_row_control

end P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry
