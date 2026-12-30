import P196.Periodic.AffineReturns.AffineRuns.Permutation

/-! Unbounded independent run lengths in actual uniform ordinary returns. -/

namespace PaperAffineRuns

def affineOrbit (r : Nat) (A : Nat → Nat → Int) (b x : Nat → Int) :
    Nat → Nat → Int
  | 0 => x
  | t + 1 => affine r A b (affineOrbit r A b x t)

def AllUnbounded (r : Nat) (X : Nat → Nat → Int) : Prop :=
  ∀ i, i < r → ∀ M : Int, ∃ t, M < X t i

theorem zero_row_constant (r : Nat) (A : Nat → Nat → Int) (b : Nat → Int)
    (i : Nat) (hz : ∀ j, j < r → A i j = 0) (x : Nat → Int) :
    affine r A b x i = b i := by
  have hs : dot r (A i) x = 0 := by
    apply sum_zero
    intro j hj
    simp [hz j hj]
  simp [affine, hs]

theorem unbounded_orbit_rows (r : Nat) (A : Nat → Nat → Int)
    (b x : Nat → Int) (hu : AllUnbounded r (affineOrbit r A b x)) :
    EveryRowPresent r A := by
  intro i hi
  apply Classical.byContradiction
  intro hnone
  have hz : ∀ j, j < r → A i j = 0 := by
    intro j hj
    by_cases h : A i j = 0
    · exact h
    · exact False.elim (hnone ⟨j,hj,h⟩)
  obtain ⟨t,ht⟩ := hu i hi (max (x i) (b i))
  have hx := Int.le_max_left (x i) (b i)
  have hb := Int.le_max_right (x i) (b i)
  cases t with
  | zero => change max (x i) (b i) < x i at ht; omega
  | succ t =>
    change max (x i) (b i) < affine r A b (affineOrbit r A b x t) i at ht
    rw [zero_row_constant r A b i hz] at ht
    omega

/-- REPORT_215 (34): unboundedness in each coordinate, without a common
subsequence or a stronger limit-to-infinity assumption, forces a genuine
weight-preserving permutation matrix. -/
theorem UniformReturn.unbounded_iterations_permutation
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (x : Nat → Int)
    (hu : AllUnbounded r (affineOrbit r A b x)) : PermutationMatrix r w A :=
  present_rows_permutation r w A h.weights h.nonnegative h.conservation
    (unbounded_orbit_rows r A b x hu)

/-- The other hypothesis in REPORT_205 C: every output coordinate is
unbounded along the independent diagonal ray. -/
theorem UniformReturn.diagonal_unbounded_permutation
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed)
    (hu : ∀ i, i < r → ∀ M : Int, ∃ t : Nat,
      M < affine r A b (fun _ => (t : Int)) i) : PermutationMatrix r w A := by
  apply present_rows_permutation r w A h.weights h.nonnegative h.conservation
  intro i hi
  apply Classical.byContradiction
  intro hnone
  have hz : ∀ j, j < r → A i j = 0 := by
    intro j hj
    by_cases he : A i j = 0
    · exact he
    · exact False.elim (hnone ⟨j,hj,he⟩)
  obtain ⟨t,ht⟩ := hu i hi (b i)
  rw [zero_row_constant r A b i hz] at ht
  omega

/-- When every return remains in the certified independent orthant, the
defined affine iteration is exactly the ordinary numeric orbit sampled
after multiples of the return period. -/
theorem UniformReturn.numeric_iterations
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (x : Nat → Int)
    (hg : ∀ t, Orthant r N (affineOrbit r A b x t)) (t : Nat) :
    seed (affineOrbit r A b x t) = Lychrel196.orbit (seed x) (m * t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change seed (affine r A b (affineOrbit r A b x t)) = _
    rw [← h.returns _ (hg t), ih, Nat.mul_succ, LychrelCertificates.orbit_add]

/-- Main ordinary-orbit version: the exact returned numeric states and
the weight-preserving permutation conclusion are supplied together. -/
theorem UniformReturn.ordinary_unbounded_returns
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (x : Nat → Int)
    (hg : ∀ t, Orthant r N (affineOrbit r A b x t))
    (hu : AllUnbounded r (affineOrbit r A b x)) :
    PermutationMatrix r w A ∧
      ∀ t, seed (affineOrbit r A b x t) = Lychrel196.orbit (seed x) (m * t) :=
  ⟨h.unbounded_iterations_permutation x hu, h.numeric_iterations x hg⟩

end PaperAffineRuns
