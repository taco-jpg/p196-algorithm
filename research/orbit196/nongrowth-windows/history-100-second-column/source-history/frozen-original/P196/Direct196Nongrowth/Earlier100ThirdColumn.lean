import P196.Direct196Nongrowth.Earlier100SecondColumn

/-!
Third-column restrictions for the surviving earlier100 arm with source
second coefficient seven and output outer coefficient eleven. Every row is
the actual normalized image of the same admissible source. The equations
retain all four relevant reflected carries; no finite-prefix realization
or first-hit contradiction is asserted.
-/
namespace P196.Direct196Nongrowth.Earlier100ThirdColumn

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier100SecondColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- Here x,y,z,w are U2,V2,R2,G2. The carries a,b,c,d are respectively
U(L-2), V(L-2), R(L-2), U(L-3). V,R,G have width L+1. -/
def ThirdRelations (x y z w a b c d : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧
  a = (x + d) / 10 ∧
  y + 10 * (x / 10) = x + 7 + a ∧
  1 = (y + b) / 10 ∧
  z + 10 * (y / 10 + 1) = 2 * y + b ∧
  1 = (z + c) / 10 ∧
  w + 10 * (z / 10 + 1) = 2 * z + c

/-- The retained source choices are necessary, with no claim that every
choice extends to a complete physical word. -/
def SourceThirdCases (x : Nat) : Prop :=
  x = 2 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨
  x = 11 ∨ x = 16 ∨ x = 17 ∨ x = 18

private theorem scalar_bounds
    (x y z w a b c d : Nat) (h : ThirdRelations x y z w a b c d) :
    y ≤ 17 ∧ z ≤ 15 ∧ w ≤ 11 ∧ SourceThirdCases x := by
  rcases h with ⟨hx, ha, hb, hc, hd, haEq, hyEq, hyOuter, hzEq, hzOuter, hwEq⟩
  have hy : y ≤ 17 := by omega
  have hz : z ≤ 15 := by omega
  have hw : w ≤ 11 := by omega
  have hyChoice : y = 9 ∨ 14 ≤ y := by
    by_cases hy9 : y ≤ 9
    · omega
    · have hyDiv : y / 10 = 1 := by omega
      rw [hyDiv] at hzEq
      omega
  have hxChoice : SourceThirdCases x := by
    unfold SourceThirdCases
    by_cases hx9 : x ≤ 9
    · have hxDiv : x / 10 = 0 := by omega
      rw [hxDiv] at hyEq
      omega
    · have hxDiv : x / 10 = 1 := by omega
      have haOne : a = 1 := by omega
      rw [hxDiv, haOne] at hyEq
      omega
  exact ⟨hy, hz, hw, hxChoice⟩

/-- Exact third-column equations and strict bounds in the physical100
G-head-eleven arm, conditional only on source second seven. -/
theorem physical100_eleven_third_restrictions
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L)
    (hu0 : u 0 = 11) (hu1 : u 1 = 7)
    (hcU : carry u L = 1)
    (hcV : carry (nextColumns u L) (L + 1) = 0)
    (hcR : carry (nextColumns (nextColumns u L) (L + 1)) (L + 1) = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) (L + 1)) (L + 1) 0 = 11) :
    let v := nextColumns u L
    let r := nextColumns v (L + 1)
    let g := nextColumns r (L + 1)
    v 1 = 9 ∧ r 1 = 9 ∧ g 1 = 9 ∧ carry u (L - 1) = 0 ∧
    ThirdRelations (u 2) (v 2) (r 2) (g 2)
      (carry u (L - 2)) (carry v (L - 2))
      (carry r (L - 2)) (carry u (L - 3)) ∧
    v 2 ≤ 17 ∧ r 2 ≤ 15 ∧ g 2 ≤ 11 ∧ SourceThirdCases (u 2) := by
  let v := nextColumns u L
  let r := nextColumns v (L + 1)
  let g := nextColumns r (L + 1)
  change carry v (L + 1) = 0 at hcV
  change carry r (L + 1) = 0 at hcR
  change g 0 = 11 at hG
  obtain ⟨hv0, hr0, hvBack, hProfile⟩ := physical100_second_profiles
    u L hu (by omega) hu0 hcU hcV hcR (Or.inr hG)
  change v 0 = 2 at hv0
  change r 0 = 5 at hr0
  obtain ⟨_, hv1, hr1, hg1, hvBackOne, hrBackOne⟩ := eleven_profile
    (u 1) (v 1) (r 1) (g 0) (g 1)
    (carry u (L - 1)) (carry v (L - 1)) (carry r (L - 1)) hProfile hG
  have hv : Admissible (L + 1) v := by
    simpa only [nextWidth, hcU, Nat.one_ne_zero, if_false] using admissible_next u L hu
  have hr : Admissible (L + 1) r := by
    simpa only [nextWidth, hcV, if_true] using admissible_next v (L + 1) hv
  have huLow : carry u 2 = 0 := by simp only [carry, hu0, hu1]
  have hvLow : carry v 2 = 0 := by simp only [carry, hv0, hv1]
  have hrLow : carry r 2 = 0 := by simp only [carry, hr0, hr1]
  have huThird : carry u 3 = u 2 / 10 := by rw [carry, huLow, Nat.add_zero]
  have hvThird : carry v 3 = v 2 / 10 := by rw [carry, hvLow, Nat.add_zero]
  have hrThird : carry r 3 = r 2 / 10 := by rw [carry, hrLow, Nat.add_zero]
  have huInner := carry_bounded u L hu.2.2.1 (L - 2) (Nat.sub_le L 2)
  have huOuterEq := (folded_carry_transition u L 1 (by omega) hu.2.2.2.1).2
  have huOuter : carry u (L - 1) = 0 := by
    rw [hu1, show L - 1 - 1 = L - 2 by omega] at huOuterEq
    omega
  have haEq := (folded_carry_transition u L 2 (by omega) hu.2.2.2.1).2
  have haEq' : carry u (L - 2) = (u 2 + carry u (L - 3)) / 10 := by
    simpa only [show L - 1 - 2 = L - 3 by omega] using haEq
  have hyOuter := (folded_carry_transition v (L + 1) 2 (by omega) hv.2.2.2.1).2
  have hyOuter' : 1 = (v 2 + carry v (L - 2)) / 10 := by
    simpa only [show L + 1 - 2 = L - 1 by omega, Nat.add_sub_cancel,
      hvBackOne] using hyOuter
  have hzOuter := (folded_carry_transition r (L + 1) 2 (by omega) hr.2.2.2.1).2
  have hzOuter' : 1 = (r 2 + carry r (L - 2)) / 10 := by
    simpa only [show L + 1 - 2 = L - 1 by omega, Nat.add_sub_cancel,
      hrBackOne] using hzOuter
  have hyEq := next_column_overflow_interior u L 2 (by decide) (by omega)
    hu.2.2.2.1 hcU
  have hyEq' : v 2 + 10 * (u 2 / 10) = u 2 + 7 + carry u (L - 2) := by
    change v 2 + 10 * (carry u 3 + carry u (L - 2 + 1)) =
      u 2 + u 1 + carry u 2 + carry u (L - 2) at hyEq
    simpa only [show L - 2 + 1 = L - 1 by omega, huOuter, huThird,
      hu1, huLow, Nat.add_zero] using hyEq
  have hzEq := next_column_no_overflow v (L + 1) 2 (by omega) hv.2.2.2.1 hcV
  have hzEq' : r 2 + 10 * (v 2 / 10 + 1) = 2 * v 2 + carry v (L - 2) := by
    change r 2 + 10 * (carry v 3 + carry v (L + 1 - 2)) =
      2 * v 2 + carry v 2 + carry v (L + 1 - 1 - 2) at hzEq
    simpa only [show L + 1 - 2 = L - 1 by omega, Nat.add_sub_cancel,
      hvThird, hvBackOne, hvLow, Nat.add_zero] using hzEq
  have hwEq := next_column_no_overflow r (L + 1) 2 (by omega) hr.2.2.2.1 hcR
  have hwEq' : g 2 + 10 * (r 2 / 10 + 1) = 2 * r 2 + carry r (L - 2) := by
    change g 2 + 10 * (carry r 3 + carry r (L + 1 - 2)) =
      2 * r 2 + carry r 2 + carry r (L + 1 - 1 - 2) at hwEq
    simpa only [show L + 1 - 2 = L - 1 by omega, Nat.add_sub_cancel,
      hrThird, hrBackOne, hrLow, Nat.add_zero] using hwEq
  have hRelations : ThirdRelations (u 2) (v 2) (r 2) (g 2)
      (carry u (L - 2)) (carry v (L - 2))
      (carry r (L - 2)) (carry u (L - 3)) :=
    ⟨hu.2.2.1 2 (by omega), huInner,
      carry_bounded v (L + 1) hv.2.2.1 (L - 2) (by omega),
      carry_bounded r (L + 1) hr.2.2.1 (L - 2) (by omega),
      carry_bounded u L hu.2.2.1 (L - 3) (Nat.sub_le L 3),
      haEq', hyEq', hyOuter', hzEq', hzOuter', hwEq'⟩
  exact ⟨hv1, hr1, hg1, huOuter, hRelations,
    scalar_bounds _ _ _ _ _ _ _ _ hRelations⟩

#print axioms physical100_eleven_third_restrictions

end P196.Direct196Nongrowth.Earlier100ThirdColumn
