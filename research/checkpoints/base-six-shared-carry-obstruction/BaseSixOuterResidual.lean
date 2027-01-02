import Std.Tactic

namespace P196.BaseSixOuterResidual
set_option autoImplicit false
set_option warningAsError true

/-- A bounded integer trajectory of a scalar affine map of slope four is fixed. -/
theorem bounded_affine (u : Nat → Int) (v M : Int)
    (bound : ∀ t, -M ≤ u t ∧ u t ≤ M)
    (recurrence : ∀ t, u (t + 1) = 4 * u t + v) :
    ∀ t, 3 * u t + v = 0 := by
  intro t
  have ht := bound t
  have hM : 0 ≤ M := by omega
  by_cases hn : 3 * u t + v = 0
  · exact hn
  · exfalso
    let k : Nat := (2 * M + 1).toNat
    have hk : (k : Int) = 2 * M + 1 := Int.toNat_of_nonneg (by omega)
    by_cases hp : 0 < 3 * u t + v
    · have inc : ∀ j : Nat, u (t + j) ≥ u t + (j : Int) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          change u (t + j + 1) ≥ u t + ((j + 1 : Nat) : Int)
          have hj := recurrence (t + j)
          omega
      have hi := inc k
      have hb := bound (t + k)
      omega
    · have dec : ∀ j : Nat, u (t + j) ≤ u t - (j : Int) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          change u (t + j + 1) ≤ u t - ((j + 1 : Nat) : Int)
          have hj := recurrence (t + j)
          omega
      have hd := dec k
      have hb := bound (t + k)
      omega

/-- No bounded integer residual sequence can obey the selected four-clock
triangular recurrence.  The independent symbolic source and carry computation
are in the companion checker; this theorem certifies the arithmetic obstruction. -/
theorem no_bounded_lift (s0 s1 s2 s3 : Nat → Int) (M : Int)
    (b0 : ∀ t, -M ≤ s0 t ∧ s0 t ≤ M)
    (b1 : ∀ t, -M ≤ s1 t ∧ s1 t ≤ M)
    (b2 : ∀ t, -M ≤ s2 t ∧ s2 t ≤ M)
    (b3 : ∀ t, -M ≤ s3 t ∧ s3 t ≤ M)
    (r0 : ∀ t, s0 (t+1) = 4 * s0 t)
    (r1 : ∀ t, s1 (t+1) = 4 * s1 t + 8 * s0 t - 9)
    (r2 : ∀ t, s2 (t+1) = 4 * s2 t + 8 * s1 t + 4 * s0 t - 21)
    (r3 : ∀ t, s3 (t+1) = 4 * s3 t + 8 * s2 t + 4 * s1 t - 24) :
    False := by
  have z0 : ∀ t, s0 t = 0 := by
    intro t
    have h := bounded_affine s0 0 M b0 (by simpa using r0) t
    omega
  have z1 : ∀ t, s1 t = 3 := by
    intro t
    have h := bounded_affine s1 (-9) M b1 (by
      intro j
      have e := r1 j
      rw [z0 j] at e
      omega) t
    omega
  have z2 : ∀ t, s2 t = -1 := by
    intro t
    have h := bounded_affine s2 3 M b2 (by
      intro j
      have e := r2 j
      rw [z0 j, z1 j] at e
      omega) t
    omega
  have h := bounded_affine s3 (-20) M b3 (by
    intro j
    have e := r3 j
    rw [z1 j, z2 j] at e
    omega) 0
  omega

#print axioms bounded_affine
#print axioms no_bounded_lift
end P196.BaseSixOuterResidual
