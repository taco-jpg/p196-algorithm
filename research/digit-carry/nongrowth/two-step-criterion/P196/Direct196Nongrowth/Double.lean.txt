import P196.Direct196Nongrowth.Scalar

/-! Exact two-layer nongrowth criterion. The residue-five classification
retains the sums of the actual mirrored inlets at both successive times.
Unlike an alphabet projection it is sufficient as well as necessary. -/
namespace Direct196Nongrowth

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def DoubleLowGuard (a s t : Nat) : Prop :=
  a % 5 = 0 ∨
  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨
  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨
  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))

/-- Exact arithmetic for all 19 source coefficients and both pairs of
binary inlets; no independently chosen predecessor word occurs. -/
theorem double_image_small_iff (a l h u v : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1)
    (hu : u ≤ 1) (hv : v ≤ 1) :
    image (image a l h) u v ≤ 9 ↔
      DoubleLowGuard a (l + h) (u + v) := by
  unfold image DoubleLowGuard
  omega

/-- The fourth residue class is impossible at every physical position. -/
theorem double_guard_excludes_three (a s t : Nat)
    (hg : DoubleLowGuard a s t) : a % 5 ≠ 3 := by
  unfold DoubleLowGuard at hg
  omega

/-- The coefficient-nine wrap has the same exact two-layer guard as
the other representatives of residue four. -/
theorem double_guard_nine (s t : Nat) :
    DoubleLowGuard 9 s t ↔ s = 2 ∨ (s = 1 ∧ 1 ≤ t) := by
  simp [DoubleLowGuard]

#print axioms double_image_small_iff
#print axioms double_guard_excludes_three
#print axioms double_guard_nine

end Direct196Nongrowth
