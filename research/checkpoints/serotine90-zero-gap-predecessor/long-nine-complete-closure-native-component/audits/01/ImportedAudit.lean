import P196.Direct196Nongrowth.Scalar

set_option autoImplicit false
open Direct196Nongrowth


example (a l h : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1)  : image a l h ≤ 9 ↔ LowGuard a l h := by
  exact Direct196Nongrowth.image_small_iff a l h ha hl hh

#print axioms Direct196Nongrowth.image_small_iff

example (a l h : Nat)  : image a l h ≤ 18 := by
  exact Direct196Nongrowth.image_bounded a l h

#print axioms Direct196Nongrowth.image_bounded

example (a l h : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1)
    (hs : image a l h ≤ 9)  : LowSource a := by
  exact Direct196Nongrowth.low_source_of_image_small a l h ha hl hh hs

#print axioms Direct196Nongrowth.low_source_of_image_small

example (a l h : Nat)
    (ha : a = 4 ∨ a = 14) (hl : l ≤ 1) (hh : h ≤ 1)  : image a l h ≤ 9 ↔ l + h ≤ 1 := by
  exact Direct196Nongrowth.four_fourteen_guard a l h ha hl hh

#print axioms Direct196Nongrowth.four_fourteen_guard

example (a l h : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1)  : LowSource (image a l h) ↔ TwoSourceGuard a l h := by
  exact Direct196Nongrowth.low_source_image_iff a l h ha hl hh

#print axioms Direct196Nongrowth.low_source_image_iff

example (a l h : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1)
    (hs : LowSource (image a l h))  : a ≠ 3 ∧ a ≠ 8 ∧ a ≠ 13 ∧ a ≠ 18 := by
  exact Direct196Nongrowth.two_nongrowth_excluded a l h ha hl hh hs

#print axioms Direct196Nongrowth.two_nongrowth_excluded
