import P196.Direct196Nongrowth.Scalar

/-!
Exact three-layer nongrowth arithmetic. The weighted residue retains the
two earlier mirrored carry sums; the final guard retains the third sum.
The complete-profile consumer supplies these from one literal history.
-/
namespace Direct196Nongrowth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The column image has this residue for arbitrary natural inlets. -/
theorem image_mod (a l h : Nat) :
    image a l h % 10 = (2 * a + l + h) % 10 := by
  unfold image
  rw [← Nat.add_mod]
  congr 1
  omega

#print axioms image_mod

/-- Both intermediate coefficients are eliminated without choosing new
inlets or discarding the temporal order of the two carry sums. -/
theorem double_image_mod (a l h u v : Nat) :
    image (image a l h) u v % 10 =
      (4 * a + 2 * (l + h) + (u + v)) % 10 := by
  rw [image_mod]
  calc
    (2 * image a l h + u + v) % 10 =
        (2 * (image a l h % 10) + u + v) % 10 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    _ = (2 * ((2 * a + l + h) % 10) + u + v) % 10 := by
      rw [image_mod]
    _ = (2 * (2 * a + l + h) + u + v) % 10 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    _ = (4 * a + 2 * (l + h) + (u + v)) % 10 := by
      congr 1
      omega

#print axioms double_image_mod

def TripleLowGuard (a s t u : Nat) : Prop :=
  let r := (4 * a + 2 * s + t) % 10
  (r = 9 ∧ 1 ≤ u) ∨ (r ≠ 9 ∧ 2 * r + u ≤ 9)

private theorem bounded_residue_nine_iff (b : Nat) (hb : b ≤ 18) :
    b % 10 = 9 ↔ b = 9 := by omega

/-- Necessary and sufficient arithmetic for three consecutive column
images to finish at most nine. The physical coefficient bound is retained
in the API, although the weighted-residue formula holds more generally. -/
theorem triple_image_small_iff (a l h u v x y : Nat)
    (_ha : a ≤ 18) (_hl : l ≤ 1) (_hh : h ≤ 1)
    (_hu : u ≤ 1) (_hv : v ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1) :
    image (image (image a l h) u v) x y ≤ 9 ↔
      TripleLowGuard a (l + h) (u + v) (x + y) := by
  have hb := image_bounded (image a l h) u v
  have hr := double_image_mod a l h u v
  have h9 : image (image a l h) u v % 10 = 9 ↔
      image (image a l h) u v = 9 := bounded_residue_nine_iff _ hb
  have hn : image (image a l h) u v % 10 ≠ 9 ↔
      image (image a l h) u v ≠ 9 := not_congr h9
  have hf := image_small_iff (image (image a l h) u v) x y hb hx hy
  simp only [TripleLowGuard, ← hr]
  simpa only [LowGuard, h9, hn, Nat.add_assoc] using hf

#print axioms image_mod
#print axioms double_image_mod
#print axioms triple_image_small_iff

end Direct196Nongrowth
