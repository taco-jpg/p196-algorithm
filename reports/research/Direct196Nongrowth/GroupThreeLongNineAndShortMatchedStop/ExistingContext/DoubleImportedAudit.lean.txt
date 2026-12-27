import P196.Direct196Nongrowth.Double

set_option autoImplicit false
open Direct196Nongrowth


example (a l h u v : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1)
    (hu : u ≤ 1) (hv : v ≤ 1)  : image (image a l h) u v ≤ 9 ↔
      DoubleLowGuard a (l + h) (u + v) := by
  exact Direct196Nongrowth.double_image_small_iff a l h u v ha hl hh hu hv

#print axioms Direct196Nongrowth.double_image_small_iff

example (a s t : Nat)
    (hg : DoubleLowGuard a s t)  : a % 5 ≠ 3 := by
  exact Direct196Nongrowth.double_guard_excludes_three a s t hg

#print axioms Direct196Nongrowth.double_guard_excludes_three

example (s t : Nat)  : DoubleLowGuard 9 s t ↔ s = 2 ∨ (s = 1 ∧ 1 ≤ t) := by
  exact Direct196Nongrowth.double_guard_nine s t

#print axioms Direct196Nongrowth.double_guard_nine
