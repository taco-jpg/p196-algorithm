import P196.Boundaries.Seam76.LocalRestrictions.ExtraRows
import P196.Boundaries.Seam76.LocalRestrictions.Leaf84
import P196.Boundaries.Seam76.LocalRestrictions.Leaf88
import P196.Boundaries.Seam76.PhysicalBridge.ProjectedFacts

/-! Actual physical restrictions for the two recovered finite leaves.
Only the literal N76 edge checks, seam lengths, and stated local branch
conditions are assumptions. No independent integer-model premise remains.
These conclusions concern this fixture; no all-time existence claim follows. -/
namespace N76LocalRestrictions

open Agent120.Neutral MovingWall N76AssemblyMod11 N76IntervalCertificate
open N76PhysicalBridge

set_option Elab.async false

private theorem coefficient_member (z : Int) (h : 0 ≤ z ∧ z ≤ 18) :
    z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by
  simp only [List.mem_cons, List.not_mem_nil]
  omega

private theorem carry_member (z : Int) (h : 0 ≤ z ∧ z ≤ 1) :
    z ∈ [0, 1] := by
  simp only [List.mem_cons, List.not_mem_nil]
  omega

theorem physical_leaf84_excluded (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (a520 : coefficientAt Q 28 41 = 11)
    (a4547 : highAt Q 28 40 = 0) : False := by
  have hd := actual_narrowed_domains Q hQ hE
  exact N76IntervalCertificate.leaf_84 (fullVal Q)
    (d517 := coefficient_member _ (fullVal_coefficient_bounds Q hE (j := 517) (by decide)))
    (d518 := coefficient_member _ (fullVal_coefficient_bounds Q hE (j := 518) (by decide)))
    (d519 := coefficient_member _ (fullVal_coefficient_bounds Q hE (j := 519) (by decide)))
    (d520 := hd.d520)
    (d521 := hd.d521)
    (d536 := coefficient_member _ (fullVal_coefficient_bounds Q hE (j := 536) (by decide)))
    (d537 := coefficient_member _ (fullVal_coefficient_bounds Q hE (j := 537) (by decide)))
    (d538 := coefficient_member _ (fullVal_coefficient_bounds Q hE (j := 538) (by decide)))
    (d539 := hd.d539)
    (d556 := coefficient_member _ (fullVal_coefficient_bounds Q hE (j := 556) (by decide)))
    (d557 := hd.d557)
    (d4493 := carry_member _ (fullVal_carry_bounds Q hE (j := 4493) (by decide)))
    (d4545 := carry_member _ (fullVal_carry_bounds Q hE (j := 4545) (by decide)))
    (d4546 := carry_member _ (fullVal_carry_bounds Q hE (j := 4546) (by decide)))
    (d4547 := carry_member _ (fullVal_carry_bounds Q hE (j := 4547) (by decide)))
    (d4548 := carry_member _ (fullVal_carry_bounds Q hE (j := 4548) (by decide)))
    (d4549 := carry_member _ (fullVal_carry_bounds Q hE (j := 4549) (by decide)))
    (d4601 := carry_member _ (fullVal_carry_bounds Q hE (j := 4601) (by decide)))
    (d4658 := carry_member _ (fullVal_carry_bounds Q hE (j := 4658) (by decide)))
    (a520 := by simpa only [fullVal_520] using a520)
    (a4547 := by simpa only [fullVal_4547] using a4547)
    (r4758 := actual_row_4758 Q hQ hE)
    (r4759 := actual_row_4759 Q hQ hE)
    (r4763 := actual_row_4763 Q hQ hE)
    (r4920 := actual_row_4920 Q hQ hE)
    (r4923 := actual_row_4923 Q hQ hE)
    (r17106 := actual_row_17106 Q hQ hE)
    (r17107 := actual_row_17107 Q hQ hE)
    (r17108 := actual_row_17108 Q hQ hE)

theorem physical_leaf84_carry_required (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (a520 : coefficientAt Q 28 41 = 11) : highAt Q 28 40 = 1 := by
  have hb := highAt_bounds Q 28 40 (hE 28 (by decide))
  have hn : highAt Q 28 40 ≠ 0 := by
    intro hz
    exact physical_leaf84_excluded Q hQ hE a520 hz
  omega

theorem physical_leaf88_excluded (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (a556 : coefficientAt Q 30 41 = 5)
    (a4769 : highAt Q 30 42 = 0) : False := by
  have hd := actual_narrowed_domains Q hQ hE
  exact N76IntervalCertificate.leaf_88 (fullVal Q)
    (d556 := coefficient_member _ (fullVal_coefficient_bounds Q hE (j := 556) (by decide)))
    (d557 := hd.d557)
    (d573 := coefficient_member _ (fullVal_coefficient_bounds Q hE (j := 573) (by decide)))
    (d592 := hd.d592)
    (d593 := hd.d593)
    (d4713 := carry_member _ (fullVal_carry_bounds Q hE (j := 4713) (by decide)))
    (d4714 := carry_member _ (fullVal_carry_bounds Q hE (j := 4714) (by decide)))
    (d4768 := carry_member _ (fullVal_carry_bounds Q hE (j := 4768) (by decide)))
    (d4769 := carry_member _ (fullVal_carry_bounds Q hE (j := 4769) (by decide)))
    (d4822 := carry_member _ (fullVal_carry_bounds Q hE (j := 4822) (by decide)))
    (d4879 := carry_member _ (fullVal_carry_bounds Q hE (j := 4879) (by decide)))
    (a556 := by simpa only [fullVal_556] using a556)
    (a4769 := by simpa only [fullVal_4769] using a4769)
    (r5090 := actual_row_5090 Q hQ hE)
    (r5254 := actual_row_5254 Q hQ hE)
    (r5257 := actual_row_5257 Q hQ hE)

theorem physical_leaf88_carry_required (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (a556 : coefficientAt Q 30 41 = 5) : highAt Q 30 42 = 1 := by
  have hb := highAt_bounds Q 30 42 (hE 30 (by decide))
  have hn : highAt Q 30 42 ≠ 0 := by
    intro hz
    exact physical_leaf88_excluded Q hQ hE a556 hz
  omega

#print axioms physical_leaf84_excluded
#print axioms physical_leaf84_carry_required
#print axioms physical_leaf88_excluded
#print axioms physical_leaf88_carry_required

end N76LocalRestrictions
