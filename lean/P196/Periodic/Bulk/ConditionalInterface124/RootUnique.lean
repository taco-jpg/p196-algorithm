import P196.Periodic.Bulk.ConditionalInterface124.Cuts

/-!
The existing U5 clock forces the raw coefficient stream at its first exterior
column.  A root column has a single-valued backward recurrence, even though its
incoming high carry need not be unique.  The 124-fold backward composition sends
all 19 possible coefficient values to 14; the reconstructed stream is exactly
the previously certified `U5Interface.firstColumn`.

This is a necessary condition on a root column.  It supplies no deeper exterior
column, no connection to a U5 cut, and no all-time ordinary-integer orbit.
-/

namespace U5RootUnique

open DecimalColumnEncoding DecimalColumnReachability

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The current coefficient recovered from the next one at the root boundary. -/
def predecessor (growth : Bool) (next : Nat) : Nat :=
  if growth then (if next = 10 then 9 else next + 9) else next / 2

/-- Exact inversion of the ordinary quotient/remainder root-column equations. -/
theorem root_recurrence_inverse : ∀ (x y : Fin 19) (d g : Bool),
    (x.val + carry d) / 10 = carry g →
    y.val = x.val % 10 + (if g then 1 else (x.val + carry d) % 10) →
    x.val = predecessor g y.val := by
  decide +kernel

theorem root_step_inverse (target : Interface 124) (column : Fin 124 → Fin 19)
    (step : ColumnStep U5Cuts.growth (root U5Cuts.growth) target column)
    (t : Fin 124) :
    (column t).val = predecessor (U5Cuts.growth t) (column (nextPhase t)).val := by
  have h := step t
  have hh : ((column t).val + carry (target.high t)) / 10 = carry (U5Cuts.growth t) :=
    h.2.1
  have hy : (column (nextPhase t)).val = (column t).val % 10 +
      (if U5Cuts.growth t then 1 else ((column t).val + carry (target.high t)) % 10) := by
    simpa only [root, carry, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using h.2.2.2
  exact root_recurrence_inverse _ _ _ _ hh hy

def phase (n : Nat) : Fin 124 := ⟨n % 124, Nat.mod_lt _ (by decide)⟩

theorem phase_val (t : Fin 124) : phase t.val = t := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt t.isLt

/-- Follow the actual 124-phase clock backward from its phase-zero coefficient. -/
def rewind (seed : Nat) : Nat → Nat
  | 0 => seed
  | n + 1 => predecessor (U5Cuts.growth (phase (123 - n))) (rewind seed n)

/-- The finite composition has one output on every possible raw coefficient. -/
theorem rewind_period : ∀ seed : Fin 19, rewind seed.val 124 = 14 := by
  decide +kernel

/-- No second copy of the published first-column table is used. -/
theorem rewind_matches_firstColumn : ∀ t : Fin 124,
    rewind 14 (124 - t.val) = U5Interface.firstColumn.getD t.val 0 := by
  decide +kernel

theorem root_rewind (target : Interface 124) (column : Fin 124 → Fin 19)
    (step : ColumnStep U5Cuts.growth (root U5Cuts.growth) target column)
    (n : Nat) (hn : n ≤ 124) :
    (column (phase (124 - n))).val = rewind (column 0).val n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have previous := ih (by omega)
    have hi : 124 - (n + 1) = 123 - n := by omega
    have ht : nextPhase (phase (123 - n)) = phase (124 - n) := by
      apply Fin.ext
      simp only [nextPhase, phase]
      omega
    have h := root_step_inverse target column step (phase (123 - n))
    rw [ht, previous] at h
    simpa only [hi, rewind] using h

theorem root_phase_zero (target : Interface 124) (column : Fin 124 → Fin 19)
    (step : ColumnStep U5Cuts.growth (root U5Cuts.growth) target column) :
    (column 0).val = 14 := by
  have h := root_rewind target column step 124 (by decide)
  change (column 0).val = rewind (column 0).val 124 at h
  exact h.trans (rewind_period (column 0))

/-- Every actual root column for this clock is the existing positive F1 stream. -/
theorem root_column_unique (target : Interface 124) (column : Fin 124 → Fin 19)
    (step : ColumnStep U5Cuts.growth (root U5Cuts.growth) target column) :
    ∀ t, (column t).val = U5Interface.firstColumn.getD t.val 0 := by
  intro t
  have ht := t.isLt
  have h := root_rewind target column step (124 - t.val) (by omega)
  have hi : 124 - (124 - t.val) = t.val := by omega
  rw [hi, phase_val, root_phase_zero target column step] at h
  exact h.trans (rewind_matches_firstColumn t)

/-- Targets may have different high carries; their raw first-column stream agrees. -/
theorem root_columns_equal (target₁ target₂ : Interface 124)
    (column₁ column₂ : Fin 124 → Fin 19)
    (step₁ : ColumnStep U5Cuts.growth (root U5Cuts.growth) target₁ column₁)
    (step₂ : ColumnStep U5Cuts.growth (root U5Cuts.growth) target₂ column₂) :
    column₁ = column₂ := by
  funext t
  apply Fin.ext
  exact (root_column_unique target₁ column₁ step₁ t).trans
    (root_column_unique target₂ column₂ step₂ t).symm

#print axioms root_recurrence_inverse
#print axioms rewind_period
#print axioms root_column_unique
#print axioms root_columns_equal

end U5RootUnique
