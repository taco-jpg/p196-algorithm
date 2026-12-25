import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor

/-!
The next nine after a nongrowth2777 branch couples three actual layers.
This module refines fifth columns and carry cuts on the SAME rows.
No ancestor existence, original196 occurrence, or generic277 bound is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem fifth_cell_scalar
    (x t h z u v B P : Nat)
    (_hx : x ≤ 18) (_ht : t ≤ 1) (_hh : h ≤ 1)
    (_hz : z ≤ 1) (_hu : u ≤ 1) (_hv : v ≤ 1)
    (_hq : h = (x+z)/10)
    (_hB : B = (x+t)%10 + (5+9*t+h)%10)
    (_hr : 0 = (B+u)/10)
    (_hP : P = B%10 + (B+u)%10)
    (_hp : 0 = (P+v)/10)
    (_hout : 9 = (P+1)%10 + (P+v)%10) :
    t = 1 ∧ h = 0 ∧ x = 9 ∧ z = 0 ∧ B = 4 ∧ u = 1 ∧
    P = 9 ∧ v = 0 ∧ (x+t)/10 = 1 ∧ B/10 = 0 ∧ (P+1)/10 = 1 := by
  have htCases : t = 0 ∨ t = 1 := by omega
  have hhCases : h = 0 ∨ h = 1 := by omega
  have hzCases : z = 0 ∨ z = 1 := by omega
  have huCases : u = 0 ∨ u = 1 := by omega
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases htCases with rfl | rfl <;>
    rcases hhCases with rfl | rfl <;>
    rcases hzCases with rfl | rfl <;>
    rcases huCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;> omega

/-- The next output nine forces the fifth columns and literal carry cuts.
The incoming2777 profile and the next row's fourth cuts remain explicit
ports supplied by the actual-history producer. All rows and joins are SAME. -/
theorem growth_two_nongrowth_nine_fifth_entry
    (q r p : Nat → Nat) (L W V : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hL : 5 ≤ L)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ i, i < W → nextColumns q L i = r i)
    (hV : nextWidth r W = V)
    (hrp : ∀ i, i < V → nextColumns r W i = p i)
    (hrprofile : PrefixCarryProfile r W 2 7 7 7 0 0 0 0 0 0 0 0)
    (hpLow4 : carry p 4 = 1) (hpHigh4 : carry p (V-4) = 0)
    (hout : nextColumns p V 4 = 9) :
    q 3 = 14 ∧ q 4 = 9 ∧ r 4 = 4 ∧ p 4 = 9 ∧
    carry q 4 = 1 ∧ carry q 5 = 1 ∧
    carry q (L-3) = 1 ∧ carry q (L-4) = 0 ∧ carry q (L-5) = 0 ∧
    carry r 5 = 0 ∧ carry r (W-5) = 1 ∧
    carry p 5 = 1 ∧ carry p (V-5) = 0 := by
  have hWeq : W = L+1 := by
    simpa [nextWidth, hqG] using hW.symm
  have hVeq : V = W := by
    simpa [nextWidth, hrNG] using hV.symm
  have hiq : 4 < L := by omega
  have hir : 4 < W := by omega
  have hip : 4 < V := by omega
  rcases hrprofile with ⟨hr0, hr1, hr2, hr3, _, _, _, hrl4, _, _, _, hrr4⟩
  have hqprofile := two_seven_seven_seven_growth_predecessor_entry
    q L hq (by omega) hqG
    ((hqr 0 (by omega)).trans hr0)
    ((hqr 1 (by omega)).trans hr1)
    ((hqr 2 (by omega)).trans hr2)
    ((hqr 3 (by omega)).trans hr3)
  rcases hqprofile with ⟨_, _, _, hqa3, _, _, _, hql4, _, _, _, _⟩
  have hqbound := carry_bounded q L hq.2.2.1
  have hrbound := carry_bounded r W hr.2.2.1
  have hpbound := carry_bounded p V hp.2.2.1

  have hqHigh : carry q (L-4) = (q 4+carry q (L-5))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition q L 4 hiq hq.2.2.2.1).2
  have hsym3 : q (L-4) = q 3 := by
    simpa only [Nat.sub_sub] using (hq.2.2.2.1 3 (by omega)).symm
  have hidx : L-4 < L := by omega
  have hB : r 4 =
      (q 4+carry q (L-3))%10 +
      (5+9*carry q (L-3)+carry q (L-4))%10 := by
    have he := (hqr 4 hir).symm.trans
      (folded_emission_overflow q L 4 hiq hqG)
    simpa only [extended, if_pos hidx, output, hsym3, hqa3, hql4] using he

  have hrHigh : 0 = (r 4+carry r (W-5))/10 := by
    simpa only [Nat.sub_sub, hrr4] using
      (folded_carry_transition r W 4 hir hr.2.2.2.1).2
  have hP : p 4 = (r 4)%10 + (r 4+carry r (W-5))%10 := by
    have he := (hrp 4 hip).symm.trans
      (folded_emission_no_overflow r W 4 hir hr.2.2.2.1 hrNG)
    simpa only [Nat.sub_sub, hrl4, Nat.add_zero] using he

  have hpHigh : 0 = (p 4+carry p (V-5))/10 := by
    simpa only [Nat.sub_sub, hpHigh4] using
      (folded_carry_transition p V 4 hip hp.2.2.2.1).2
  have heOut : 9 = (p 4+1)%10 + (p 4+carry p (V-5))%10 := by
    simpa only [Nat.sub_sub, hout, hpLow4] using
      folded_emission_no_overflow p V 4 hip hp.2.2.2.1 hpNG

  obtain ⟨ht, hh, hx, hz, hB4, hu, hP9, hv, hqLow, hrLow, hpLow⟩ :=
    fifth_cell_scalar (q 4) (carry q (L-3)) (carry q (L-4))
      (carry q (L-5)) (carry r (W-5)) (carry p (V-5)) (r 4) (p 4)
      (hq.2.2.1 4 hiq)
      (hqbound (L-3) (by omega)) (hqbound (L-4) (by omega))
      (hqbound (L-5) (by omega)) (hrbound (W-5) (by omega))
      (hpbound (V-5) (by omega))
      hqHigh hB hrHigh hP hpHigh heOut
  have hq3 : q 3 = 14 := by omega
  have hq5 : carry q 5 = 1 := by
    have he := (folded_carry_transition q L 4 hiq hq.2.2.2.1).1
    rw [hql4] at he
    exact he.trans hqLow
  have hr5 : carry r 5 = 0 := by
    have he := (folded_carry_transition r W 4 hir hr.2.2.2.1).1
    rw [hrl4, Nat.add_zero] at he
    exact he.trans hrLow
  have hp5 : carry p 5 = 1 := by
    have he := (folded_carry_transition p V 4 hip hp.2.2.2.1).1
    rw [hpLow4] at he
    exact he.trans hpLow
  exact ⟨hq3, hx, hB4, hP9, hql4.trans ht, hq5, ht, hh, hz,
    hr5, hu, hp5, hv⟩

#print axioms growth_two_nongrowth_nine_fifth_entry

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation
