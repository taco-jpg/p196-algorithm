import P196.Periodic.AffineReturns.AffineRuns.Numeric

/-! REPORT_215 (32), with the independent-tail and ordinary-width bridge. -/

namespace PaperAffineRuns

open MovingCorridorFlux (prefixSum)

def Nonnegative (r : Nat) (A : Nat → Nat → Int) : Prop :=
  ∀ i, i < r → ∀ j, j < r → 0 ≤ A i j

def Conserves (r : Nat) (w : Nat → Int) (A : Nat → Nat → Int) : Prop :=
  ∀ j, j < r → dot r w (fun i => A i j) = w j

/-- Every matrix entry is nonnegative because every input coordinate may
increase independently while the corresponding output stays nonnegative. -/
theorem UniformReturn.nonnegative {r m : Nat} {A : Nat → Nat → Int}
    {b w N : Nat → Int} {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) : Nonnegative r A := by
  intro i hi j hj
  apply slope_nonneg (A i j) (affine r A b N i)
  intro k
  have hb := h.output (bump N j k) (bump_orthant r N j k) i hi
  change 0 ≤ affine r A b (bump N j k) i at hb
  rw [affine_bump r A b N i j k hj] at hb
  omega

/-- Independently varying each input coordinate in the actual bounded
width difference forces the weighted column conservation law. -/
theorem UniformReturn.conservation {r m : Nat} {A : Nat → Nat → Int}
    {b w N : Nat → Int} {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) : Conserves r w A := by
  intro j hj
  let c : Nat → Int := fun j => dot r w (fun i => A i j)
  have hz : c j - w j = 0 := by
    apply bounded_slope_zero (c j - w j)
      (dot r c N + dot r w b - dot r w N) (m : Int)
    intro k
    have hb := h.width_difference (bump N j k) (bump_orthant r N j k)
    rw [dot_affine] at hb
    change 0 ≤ dot r c (bump N j k) + dot r w b - dot r w (bump N j k) ∧
      dot r c (bump N j k) + dot r w b - dot r w (bump N j k) ≤ (m : Int) at hb
    rw [dot_bump r c N j k hj, dot_bump r w N j k hj] at hb
    rw [Int.sub_mul]
    omega
  change c j = w j
  omega

theorem conserved_dot_affine (r : Nat) (A : Nat → Nat → Int)
    (w b x : Nat → Int) (hc : Conserves r w A) :
    dot r w (affine r A b x) = dot r w x + dot r w b := by
  rw [dot_affine]
  congr 1
  unfold dot
  apply sum_congr
  intro j hj
  have hh := hc j hj
  change prefixSum (fun i => w i * A i j) r = w j at hh
  dsimp only
  rw [hh]

/-- The translation's weighted drift is between zero and the actual
number of ordinary steps, even when individual offsets are negative. -/
theorem UniformReturn.drift_bound {r m : Nat} {A : Nat → Nat → Int}
    {b w N : Nat → Int} {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) :
    0 ≤ dot r w b ∧ dot r w b ≤ (m : Int) := by
  have hb := h.width_difference N (fun _ _ => Int.le_refl _)
  rw [conserved_dot_affine r A w b N h.conservation] at hb
  omega

/-- Complete matrix-and-drift conclusion of REPORT_215 equation (32). -/
theorem UniformReturn.matrix_constraints {r m : Nat} {A : Nat → Nat → Int}
    {b w N : Nat → Int} {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) :
    Nonnegative r A ∧ Conserves r w A ∧
      0 ≤ dot r w b ∧ dot r w b ≤ (m : Int) :=
  ⟨h.nonnegative, h.conservation, h.drift_bound⟩

/-- REPORT_205 C1: for mirrored run weights two, every column is an
actual standard basis vector, without any growth premise. -/
theorem UniformReturn.mirrored_column_basis {r m : Nat} {A : Nat → Nat → Int}
    {b N : Nat → Int} {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b (fun _ => 2) N B seed) (j : Nat) (hj : j < r) :
    ∃ i, i < r ∧ ∀ k, k < r → A k j = if k = i then 1 else 0 := by
  have hc := h.conservation j hj
  change prefixSum (fun i => 2 * A i j) r = 2 at hc
  rw [sum_mul_left] at hc
  have hs : prefixSum (fun i => A i j) r = 1 := by omega
  obtain ⟨i,hi,he,hr⟩ := sum_eq_one (fun i => A i j) r
    (fun i hi => h.nonnegative i hi j hj) hs
  refine ⟨i,hi,?_⟩
  intro k hk
  by_cases hki : k = i
  · subst k; simp [he]
  · simp [hki, hr k hk hki]

end PaperAffineRuns
