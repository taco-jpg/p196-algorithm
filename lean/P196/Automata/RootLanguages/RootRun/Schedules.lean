import P196.Automata.RootLanguages.RootRun.Root
import P196.Automata.OverflowWords.FirstCoordinate.F1Core

/-! Exact time-closed canonical-root columns and the fixed 1100011000 word. -/
namespace P196.PaperRootRun

instance (b : Nat) (g : Bool) (x y : Nat) : Decidable (RootStep b g x y) :=
  decidable_of_iff (∃ h, h ≤ 1 ∧
    (x + h) / b = (if g then 1 else 0) ∧
    y = x % b + (if g then 1 else (x + h) % b)) (root_step_iff b g x y).symm

/-- The decimal specialization is exactly the pre-existing F1 edge
specification on its positive coefficient range. -/
theorem decimal_root_iff (g : Bool) (x y : Nat)
    (hx : 1 ≤ x ∧ x ≤ 18) (hy : 1 ≤ y ∧ y ≤ 18) :
    RootStep 10 g x y ↔ F1.Step g x y := by
  rw [root_step_iff]
  simp only [F1.Step, hx.1, hx.2, hy.1, hy.2, true_and]
  constructor
  · rintro ⟨c,hc,hd,he⟩
    exact ⟨c,by omega,hd,he⟩
  · rintro ⟨c,hc,hd,he⟩
    exact ⟨c,by omega,hd,he⟩

/-- An outgoing canonical-root edge supplies this bounded, time-closed
first column of the existing carry transducer. Zero is allowed, so cyclic
factor exclusions do not assume positivity at the original time root. -/
structure CanonicalRootColumn (b p : Nat) (g : Nat → Bool) (x : Nat → Nat) : Prop where
  positivePeriod : 0 < p
  coefficients : ∀ t, t < p → x t ≤ 2 * b - 2
  closed : x p = x 0
  steps : ∀ t, t < p → RootStep b (g t) (x t) (x (t + 1))

/-- No amount of further spatial search can create a root edge whose
first-column prefix already violates the arbitrary-base obstruction. -/
theorem no_canonical_root_column (b p r : Nat) (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hp : r + 3 ≤ p) (hlarge : 2 ^ (r + 1) < b)
    (g : Nat → Bool) (x : Nat → Nat)
    (hg0 : g 0 = true) (hg1 : g 1 = true)
    (hgz : ∀ j, j < r → g (j + 2) = false) (hgl : g (r + 2) = true) :
    ¬ CanonicalRootColumn b p g x := by
  intro h
  apply root_prefix_impossible b r hb hr hlarge x (h.coefficients 0 (by omega))
  · simpa [hg0] using h.steps 0 (by omega)
  · simpa [hg1] using h.steps 1 (by omega)
  · intro j hj
    simpa [hgz j hj, Nat.add_assoc] using h.steps (j + 2) (by omega)
  · simpa [hgl, Nat.add_assoc] using h.steps (r + 2) (by omega)

def schedule1100011000 (t : Nat) : Bool := decide (t % 5 < 2)

theorem fixed_schedule_base_at_least_seventeen (b : Nat) (hb : 17 ≤ b)
    (x : Nat → Nat) : ¬ CanonicalRootColumn b 10 schedule1100011000 x := by
  apply no_canonical_root_column b 10 3 (by omega) (by decide) (by decide)
    (by change 16 < b; omega) schedule1100011000 x (by decide) (by decide)
  · intro j hj
    have he : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases he with he | he | he <;> subst j <;> decide
  · decide

def sharpColumn16 (t : Nat) : Nat := [15,16,1,3,7].getD (t % 5) 0

/-- The paper's threshold example is a complete time-closed root
column in the exact transducer. It is not a full lattice certificate. -/
theorem sharp_base_sixteen :
    CanonicalRootColumn 16 10 schedule1100011000 sharpColumn16 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · decide
  · decide

#print axioms root_step_iff
#print axioms two_overflows
#print axioms nongrowth_description
#print axioms two_overflows_then_zero
#print axioms nongrowth_run_bound
#print axioms root_prefix_bound
#print axioms root_prefix_impossible
#print axioms decimal_root_iff
#print axioms no_canonical_root_column
#print axioms fixed_schedule_base_at_least_seventeen
#print axioms sharp_base_sixteen

end P196.PaperRootRun
