import P196.Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction
import P196.Direct196Nongrowth.TwoEntryWholeGuardCentrePadding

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

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryWholeGuardCentrePadding

set_option autoImplicit false
set_option Elab.async false

/- Full7/25 imported audit. Both predicate definitions bind their entire bodies.
Source-only: no parser or Lean invocation. -/

example (ra rb rc a b c H P : Nat) (h p g : Nat → Nat) :
    WholeGuardAtResidues ra rb rc a b c H P h p g ↔
    (47 ≤ H ∧
  Canonical a h H ∧ Canonical b p P ∧ Canonical c g P ∧
  step a = b ∧ step b = c ∧
  SameIncomingDigits h p H P ∧ SameIncomingDigits p g P P ∧
  ((H = P ∧ carry (columnSum h H) H = 0 ∧
      columnSum h H 0 = 3 ∧ carry (columnSum h H) (H - 1) = 0 ∧
      p 0 = 3 ∧ p (P - 1) = 3) ∨
    (P = H + 1 ∧ carry (columnSum h H) H = 1 ∧
      columnSum h H 0 = 15 ∧ p 0 = 5 ∧ p (P - 1) = 1)) ∧
  carry (columnSum p P) P = 0 ∧ columnSum p P 0 = 6 ∧
  carry (columnSum p P) (P - 1) = 1 ∧
  carry (columnSum g P) P = 1 ∧ columnSum g P 0 = 13 ∧
  carry (nextColumns (columnSum g P) P) (P + 1) = 0 ∧
  carry (nextColumns (nextColumns (columnSum g P) P) (P + 1))
    (P + 1) = 0 ∧
  Direct196History100.SourceGuard (columnSum g P) P ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum h H) 3) ∧
  (∀ j, j < 5 → ¬ Palindrome (orbit a j)) ∧ Palindrome (orbit a 5) ∧
  (∀ j, j < 3 → ¬ Palindrome (orbit c j)) ∧ Palindrome (orbit c 3) ∧
  a % 99 = ra ∧ b % 99 = rb ∧ c % 99 = rc) := Iff.rfl

example (tau H : Nat) :
    SixRowWidthBounds tau H ↔
    (106 ≤ tau ∧
  ∀ j, j < 6 →
    (tau + j - 100) + 188 ≤ 4 * (if j < 3 then H else H + 1) + 1 ∧
    2 * (if j < 3 then H else H + 1) ≤ 94 + (tau + j - 100) + 1) := Iff.rfl

example (tau H : Nat) :
    SixRowWidthBounds tau H ↔
      (106 ≤ tau ∧ 2 * H + 5 ≤ tau ∧ tau + 89 ≤ 4 * H) := by
  exact Direct196Nongrowth.TwoEntryWholeGuardCentrePadding.six_row_width_bounds_iff tau H

example
    (a b c H P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryWholeGuardForwardFixture.WholeGuardCriterion a b c H P h p g ↔
      WholeGuardAtResidues 44 88 77 a b c H P h p g := by
  exact Direct196Nongrowth.TwoEntryWholeGuardCentrePadding.original_criterion_iff a b c H P h p g

example :
    ∃ h p g r s f : Nat → Nat,
      WholeGuardAtResidues 22 44 88
        24999999999999999999995977595555555555555555550001
        35005555555555555555555555555555555555555555549943
        70000111111111111111111111111111111111111111099996 50 50 h p g ∧
      Canonical 139999122222222222222222222222222222222222222200003 r 51 ∧
      Canonical 440001344444444444444444444444444444444444444199934 s 51 ∧
      Canonical 879992788888888888888888888888888888888888887299978 f 51 ∧
      step 70000111111111111111111111111111111111111111099996 = 139999122222222222222222222222222222222222222200003 ∧
      step 139999122222222222222222222222222222222222222200003 = 440001344444444444444444444444444444444444444199934 ∧
      step 440001344444444444444444444444444444444444444199934 = 879992788888888888888888888888888888888888887299978 ∧
      wordPrefix (columnSum h 50) 3 = [3,4,9] ∧
      carry (columnSum h 50) 47 = 1 ∧
      carry (columnSum p 50) 47 = 1 ∧
      carry (columnSum g 50) 47 = 0 ∧
      carry (nextColumns (columnSum g 50) 50) 48 = 1 ∧
      nextColumns (columnSum g 50) 50 25 = 4 ∧
      carry (nextColumns (columnSum g 50) 50) 25 = 0 ∧
      139999122222222222222222222222222222222222222200003 % 99 = 77 ∧
      440001344444444444444444444444444444444444444199934 % 99 = 55 ∧
      879992788888888888888888888888888888888888887299978 % 99 = 11 ∧
      SixRowWidthBounds 106 50 := by
  exact Direct196Nongrowth.TwoEntryWholeGuardCentrePadding.padded_whole_guard_certificate

example (tau : Nat) (ht : 0 < tau) :
    orbit 196 tau ≠ 24999999999999999999995977595555555555555555550001 := by
  exact Direct196Nongrowth.TwoEntryWholeGuardCentrePadding.padded_fixture_not_actual tau ht

example :
    ∃ z alt old : Nat → Nat,
      Canonical 16523444444444444444444443333333333333333333342460 z 50 ∧ Canonical 22947777777777777777777777777777777777777777775021 alt 50 ∧
      Canonical 24999999999999999999995977595555555555555555550001 old 50 ∧
      step 16523444444444444444444443333333333333333333342460 = 22947777777777777777777777777777777777777777775021 ∧
      SameIncomingDigits z alt 50 50 ∧
      (∀ i, i < 50 → columnSum alt 50 i = columnSum old 50 i) ∧
      step 22947777777777777777777777777777777777777777775021 = 35005555555555555555555555555555555555555555549943 ∧ step 24999999999999999999995977595555555555555555550001 = 35005555555555555555555555555555555555555555549943 := by
  exact Direct196Nongrowth.TwoEntryWholeGuardCentrePadding.padded_profile_image_allocation

#print axioms Direct196Nongrowth.TwoEntryWholeGuardCentrePadding.WholeGuardAtResidues
#print axioms Direct196Nongrowth.TwoEntryWholeGuardCentrePadding.SixRowWidthBounds
#print axioms Direct196Nongrowth.TwoEntryWholeGuardCentrePadding.six_row_width_bounds_iff
#print axioms Direct196Nongrowth.TwoEntryWholeGuardCentrePadding.original_criterion_iff
#print axioms Direct196Nongrowth.TwoEntryWholeGuardCentrePadding.padded_whole_guard_certificate
#print axioms Direct196Nongrowth.TwoEntryWholeGuardCentrePadding.padded_fixture_not_actual
#print axioms Direct196Nongrowth.TwoEntryWholeGuardCentrePadding.padded_profile_image_allocation
