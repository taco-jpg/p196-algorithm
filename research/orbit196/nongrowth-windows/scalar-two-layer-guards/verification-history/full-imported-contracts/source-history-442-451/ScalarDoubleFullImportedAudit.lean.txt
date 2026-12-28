import P196.Direct196Nongrowth.Scalar
import P196.Direct196Nongrowth.Double

/-! SOURCE_ONLY_UNCOMPILED. All nine original public contracts are applied
with their full dependent binders and ordered arguments. Native execution
and the queries below remain pending. -/

set_option autoImplicit false

open Direct196Nongrowth

example (a l h : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1) :
    image a l h ≤ 9 ↔ LowGuard a l h := by
  exact Direct196Nongrowth.image_small_iff a l h ha hl hh

example (a l h : Nat) :
    image a l h ≤ 18 := by
  exact Direct196Nongrowth.image_bounded a l h

example (a l h : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1)
    (hs : image a l h ≤ 9) :
    LowSource a := by
  exact Direct196Nongrowth.low_source_of_image_small a l h ha hl hh hs

example (a l h : Nat)
    (ha : a = 4 ∨ a = 14) (hl : l ≤ 1) (hh : h ≤ 1) :
    image a l h ≤ 9 ↔ l + h ≤ 1 := by
  exact Direct196Nongrowth.four_fourteen_guard a l h ha hl hh

example (a l h : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1) :
    LowSource (image a l h) ↔ TwoSourceGuard a l h := by
  exact Direct196Nongrowth.low_source_image_iff a l h ha hl hh

example (a l h : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1)
    (hs : LowSource (image a l h)) :
    a ≠ 3 ∧ a ≠ 8 ∧ a ≠ 13 ∧ a ≠ 18 := by
  exact Direct196Nongrowth.two_nongrowth_excluded a l h ha hl hh hs

example (a l h u v : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1)
    (hu : u ≤ 1) (hv : v ≤ 1) :
    image (image a l h) u v ≤ 9 ↔
      DoubleLowGuard a (l + h) (u + v) := by
  exact Direct196Nongrowth.double_image_small_iff a l h u v ha hl hh hu hv

example (a s t : Nat)
    (hg : DoubleLowGuard a s t) :
    a % 5 ≠ 3 := by
  exact Direct196Nongrowth.double_guard_excludes_three a s t hg

example (s t : Nat) :
    DoubleLowGuard 9 s t ↔ s = 2 ∨ (s = 1 ∧ 1 ≤ t) := by
  exact Direct196Nongrowth.double_guard_nine s t

#print axioms Direct196Nongrowth.image_small_iff
#print axioms Direct196Nongrowth.image_bounded
#print axioms Direct196Nongrowth.low_source_of_image_small
#print axioms Direct196Nongrowth.four_fourteen_guard
#print axioms Direct196Nongrowth.low_source_image_iff
#print axioms Direct196Nongrowth.two_nongrowth_excluded
#print axioms Direct196Nongrowth.double_image_small_iff
#print axioms Direct196Nongrowth.double_guard_excludes_three
#print axioms Direct196Nongrowth.double_guard_nine
