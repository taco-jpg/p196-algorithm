import P196.Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction

set_option autoImplicit false
set_option Elab.async false

/- Full imported audit: 9 complete theorem types, 42 explicit arguments.
No parser, Lean or checker has been executed for this authored source. -/

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 100 ≤ tau) (hcan : Canonical (orbit 196 tau) d H) :
    (tau - 100) + 188 ≤ 4 * H + 1 := by
  exact Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.actual_width_potential tau H d ht hcan

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 106 ≤ tau) (hcan : Canonical (orbit 196 tau) d H) :
    49 ≤ H := by
  exact Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.actual_width_at_least_49 tau H d ht hcan

example
    (H : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 113) d H) :
    50 ≤ H := by
  exact Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.actual_width_at_113 H d hcan

example
    (t H : Nat) (h : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 (t - 4)) h H) :
    49 ≤ H ∧ ((t - 4) - 100) + 188 ≤ 4 * H + 1 := by
  exact Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.original_seven_oldest_width t H h ht hcan

example
    (a b K L : Nat) (w e : Nat → Nat)
    (hw : Canonical a w K) (he : Canonical b e L) (hstep : step a = b)
    (hL : 2 ≤ L) (htop : e (L - 1) = 2) (hmirror : e (L - 2) = 4) :
    3 ≤ e 1 ∧ e 1 ≤ 5 := by
  exact Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.incoming_top_two_second_four_bounds a b K L w e hw he hstep hL htop hmirror

example
    (tau L : Nat) (e : Nat → Nat)
    (ht : 0 < tau) (hcan : Canonical (orbit 196 tau) e L)
    (hL : 2 ≤ L) (htop : e (L - 1) = 2) (hmirror : e (L - 2) = 4) :
    3 ≤ e 1 ∧ e 1 ≤ 5 := by
  exact Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.actual_top_two_second_four_bounds tau L e ht hcan hL htop hmirror

example (tau : Nat) (ht : 0 < tau) :
    orbit 196 tau ≠ 249999999999999999999959595555555555555555550001 := by
  exact Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.wide48_fixture_not_actual tau ht

example (t : Nat) (ht : 110 ≤ t) :
    orbit 196 (t - 4) ≠ 249999999999999999999959595555555555555555550001 := by
  exact Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.original_seven_oldest_not_fixture t ht

example :
    ∃ z alt old : Nat → Nat,
      Canonical 165234444444444444444444333333333333333333342460 z 48 ∧
      Canonical 229477777777777777777777777777777777777777775021 alt 48 ∧
      Canonical 249999999999999999999959595555555555555555550001 old 48 ∧
      step 165234444444444444444444333333333333333333342460 = 229477777777777777777777777777777777777777775021 ∧
      SameIncomingDigits z alt 48 48 ∧
      (∀ i, i < 48 → columnSum alt 48 i = columnSum old 48 i) ∧
      step 229477777777777777777777777777777777777777775021 = 350055555555555555555555555555555555555555549943 ∧
      step 249999999999999999999959595555555555555555550001 = 350055555555555555555555555555555555555555549943 ∧
      165234444444444444444444333333333333333333342460 % 99 = 22 ∧ 229477777777777777777777777777777777777777775021 % 99 = 44 := by
  exact Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.wide48_profile_image_allocation

#print axioms Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.actual_width_potential
#print axioms Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.actual_width_at_least_49
#print axioms Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.actual_width_at_113
#print axioms Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.original_seven_oldest_width
#print axioms Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.incoming_top_two_second_four_bounds
#print axioms Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.actual_top_two_second_four_bounds
#print axioms Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.wide48_fixture_not_actual
#print axioms Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.original_seven_oldest_not_fixture
#print axioms Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction.wide48_profile_image_allocation
