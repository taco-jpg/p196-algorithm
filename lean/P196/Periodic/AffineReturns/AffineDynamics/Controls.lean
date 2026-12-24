import P196.Periodic.AffineReturns.AffineDynamics.Guards

/-! The three algebraic control examples in REPORT_215 section 6.
No ordinary reverse-add template realization is claimed for these maps. -/
namespace PaperAffineDynamics

def pairOrbit (f : Int × Int → Int × Int) (x : Int × Int) : Nat → Int × Int
  | 0 => x
  | t + 1 => f (pairOrbit f x t)

def losingTranslation (x : Int × Int) : Int × Int := (x.1 - 1, x.2 + 2)
def mixedSwap (x : Int × Int) : Int × Int := (x.2 + 2, x.1 - 1)
def signedRayMap (x : Int × Int) : Int × Int :=
  (2 * x.1 - x.2 + 1, -x.1 + 2 * x.2 + 1)

theorem losing_translation_formula (t : Nat) :
    pairOrbit losingTranslation (10,10) t = (10 - (t : Int), 10 + 2 * (t : Int)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pairOrbit, ih, losingTranslation]
    apply Prod.ext <;> simp <;> omega

/-- Positive total length drift can coexist with eventual guard failure. -/
theorem positive_total_drift_insufficient :
    (∀ t, let x := pairOrbit losingTranslation (10,10) t
      x.1 + x.2 = 20 + (t : Int)) ∧
    (∀ t, t ≤ 10 → 0 ≤ (pairOrbit losingTranslation (10,10) t).1) ∧
    (pairOrbit losingTranslation (10,10) 11).1 = -1 := by
  refine ⟨?_,?_,?_⟩
  · intro t
    rw [losing_translation_formula]
    dsimp only
    omega
  · intro t ht
    rw [losing_translation_formula]
    dsimp only
    omega
  · rw [losing_translation_formula]
    decide

theorem mixed_swap_two_steps (x : Int × Int) :
    mixedSwap (mixedSwap x) = (x.1 + 1,x.2 + 1) := by
  simp only [mixedSwap]
  apply Prod.ext <;> simp <;> omega

theorem mixed_swap_even (n : Nat) :
    pairOrbit mixedSwap (10,10) (2 * n) = (10 + (n : Int),10 + (n : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [he, pairOrbit, pairOrbit, mixed_swap_two_steps, ih]
    apply Prod.ext <;> simp <;> omega

theorem mixed_swap_odd (n : Nat) :
    pairOrbit mixedSwap (10,10) (2 * n + 1) = (12 + (n : Int),9 + (n : Int)) := by
  rw [pairOrbit, mixed_swap_even]
  simp only [mixedSwap]
  apply Prod.ext <;> simp <;> omega

theorem mixed_swap_lower_bound (t : Nat) :
    9 + (t / 2 : Nat) ≤ (pairOrbit mixedSwap (10,10) t).1 ∧
      9 + (t / 2 : Nat) ≤ (pairOrbit mixedSwap (10,10) t).2 := by
  have hm := Nat.mod_add_div t 2
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have he : t = 2 * (t / 2) := by omega
    rw [he, mixed_swap_even]
    simp
  · have he : t = 2 * (t / 2) + 1 := by omega
    have hh := mixed_swap_odd (t / 2)
    rw [← he] at hh
    rw [hh]
    dsimp only
    omega

/-- The negative individual offset -1 does not prevent both coordinates
from staying positive and tending to infinity. -/
theorem mixed_offsets_positive_and_divergent :
    (∀ t, 0 < (pairOrbit mixedSwap (10,10) t).1 ∧
      0 < (pairOrbit mixedSwap (10,10) t).2) ∧
    (∀ M : Int, ∃ N : Nat, ∀ t, N ≤ t →
      M < (pairOrbit mixedSwap (10,10) t).1 ∧
      M < (pairOrbit mixedSwap (10,10) t).2) := by
  constructor
  · intro t
    have h := mixed_swap_lower_bound t
    omega
  · intro M
    refine ⟨2 * M.toNat,?_⟩
    intro t ht
    have h := mixed_swap_lower_bound t
    have hm := Nat.mod_add_div t 2
    have hr := Nat.mod_lt t (show 0 < 2 by decide)
    have hM : M ≤ (M.toNat : Int) := by omega
    omega

theorem signed_ray_formula (n : Int) (t : Nat) :
    pairOrbit signedRayMap (n,n) t = (n + (t : Int),n + (t : Int)) := by
  induction t with
  | zero => simp [pairOrbit]
  | succ t ih =>
    simp only [pairOrbit, ih, signedRayMap]
    apply Prod.ext <;> simp <;> omega

/-- Every independent orthant contains an input with negative first
output, despite the exact growing trajectory along the diagonal ray. -/
theorem signed_ray_fails_every_orthant (N : Int) :
    ∃ x : Int × Int, N ≤ x.1 ∧ N ≤ x.2 ∧ (signedRayMap x).1 = -1 := by
  let a := max N 0
  refine ⟨(a,2 * a + 2),?_,?_,?_⟩
  · exact Int.le_max_left N 0
  · have hN : N ≤ a := Int.le_max_left N 0
    have ha : 0 ≤ a := Int.le_max_right N 0
    dsimp only
    omega
  · dsimp [signedRayMap]
    omega

theorem signed_ray_linear_eigenvalue_three :
    (2 * (1 : Int) - (-1), -(1 : Int) + 2 * (-1)) = (3,-3) := by decide

#print axioms losing_translation_formula
#print axioms positive_total_drift_insufficient
#print axioms mixed_swap_two_steps
#print axioms mixed_swap_even
#print axioms mixed_swap_odd
#print axioms mixed_swap_lower_bound
#print axioms mixed_offsets_positive_and_divergent
#print axioms signed_ray_formula
#print axioms signed_ray_fails_every_orthant
#print axioms signed_ray_linear_eigenvalue_three

end PaperAffineDynamics
