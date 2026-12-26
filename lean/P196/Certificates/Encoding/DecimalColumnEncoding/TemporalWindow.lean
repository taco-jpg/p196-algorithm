import P196.Certificates.Encoding.DecimalColumnEncoding.Reachability

/-!
Sound projection of exact cyclic decimal columns to open temporal windows.
A window has `window` phases and `window + 1` coefficient values.  Its endpoints
are not identified.  No finite graph tables or concrete exclusions are asserted.
-/

namespace DecimalColumnWindows

open DecimalColumnReachability

def OpenColumnStep (growth : Fin window → Bool) (source target : Interface window)
    (column : Fin (window + 1) → Fin 19) : Prop :=
  ∀ t : Fin window, LocalDecimal (column t.castSucc) (column t.succ)
    (source.low t) (target.low t) (source.high t) (target.high t)
    (growth t) (source.lag t) (target.lag t)

/-- Temporal position in the original cycle, with arbitrary nonnegative offset. -/
def phaseAt (start : Fin period) (offset : Nat) : Fin period :=
  ⟨(start.val + offset) % period, Nat.mod_lt _ (by have := start.isLt; omega)⟩

theorem phaseAt_zero (start : Fin period) : phaseAt start 0 = start := by
  apply Fin.ext
  simp only [phaseAt, Nat.add_zero, Nat.mod_eq_of_lt start.isLt]

theorem nextPhase_phaseAt (start : Fin period) (offset : Nat) :
    nextPhase (phaseAt start offset) = phaseAt start (offset + 1) := by
  apply Fin.ext
  simp only [nextPhase, phaseAt, Nat.mod_add_mod, Nat.add_assoc]

def projectClock (window : Nat) (start : Fin period) (growth : Fin period → Bool) :
    Fin window → Bool :=
  fun t => growth (phaseAt start t.val)

def projectInterface (window : Nat) (start : Fin period) (state : Interface period) :
    Interface window :=
  { low := fun t => state.low (phaseAt start t.val)
    high := fun t => state.high (phaseAt start t.val)
    lag := fun t => state.lag (phaseAt start t.val) }

def projectColumn (window : Nat) (start : Fin period) (column : Fin period → Fin 19) :
    Fin (window + 1) → Fin 19 :=
  fun t => column (phaseAt start t.val)

theorem project_root (window : Nat) (start : Fin period) (growth : Fin period → Bool) :
    projectInterface window start (root growth) = root (projectClock window start growth) := rfl

/-- Each full cyclic step gives an open step at every starting phase. -/
theorem project_column_step (window : Nat) (start : Fin period)
    (growth : Fin period → Bool) (source target : Interface period)
    (column : Fin period → Fin 19)
    (step : ColumnStep growth source target column) :
    OpenColumnStep (projectClock window start growth)
      (projectInterface window start source) (projectInterface window start target)
      (projectColumn window start column) := by
  intro t
  have h := step (phaseAt start t.val)
  simpa only [nextPhase_phaseAt] using h

/-- The width index counts spatial columns, independently of temporal window size. -/
inductive OpenReachable (growth : Fin window → Bool) : Nat → Interface window → Prop
  | zero : OpenReachable growth 0 (root growth)
  | append {width source target} (column : Fin (window + 1) → Fin 19)
      (previous : OpenReachable growth width source)
      (step : OpenColumnStep growth source target column)
      (positive_first : width = 0 → ∀ t, 0 < (column t).val) :
      OpenReachable growth (width + 1) target

/-- Arbitrary finite exterior width projects; no width cutoff is used. -/
theorem project_reachable (window : Nat) (start : Fin period)
    (growth : Fin period → Bool) {width state}
    (reachable : Reachable growth width state) :
    OpenReachable (projectClock window start growth) width
      (projectInterface window start state) := by
  induction reachable with
  | zero => exact .zero
  | @append width source target column previous step positive_first ih =>
    apply OpenReachable.append (projectColumn window start column) ih
      (project_column_step window start growth source target column step)
    intro h t
    exact positive_first h (phaseAt start t.val)

theorem open_invariant_of_reachable (growth : Fin window → Bool)
    (invariant : Bool → Interface window → Prop)
    (initial : invariant false (root growth))
    (preserved : ∀ started source target column,
      invariant started source → OpenColumnStep growth source target column →
      (started = false → ∀ t, 0 < (column t).val) → invariant true target)
    {width state} (reachable : OpenReachable growth width state) :
    invariant (decide (0 < width)) state := by
  induction reachable with
  | zero => exact initial
  | @append width source target column previous step positive_first ih =>
    have hp : decide (0 < width) = false → ∀ t, 0 < (column t).val := by
      intro h
      have hz : width = 0 := by
        have hn : ¬ 0 < width := of_decide_eq_false h
        omega
      exact positive_first hz
    simpa only [Nat.zero_lt_succ, decide_true] using
      preserved _ _ _ _ ih step hp

/-- Every sound forward window filter is necessary for a cyclic reachable interface. -/
theorem cyclic_reachable_passes_window_invariant (window : Nat) (start : Fin period)
    (growth : Fin period → Bool) (invariant : Bool → Interface window → Prop)
    (initial : invariant false (root (projectClock window start growth)))
    (preserved : ∀ started source target column,
      invariant started source →
      OpenColumnStep (projectClock window start growth) source target column →
      (started = false → ∀ t, 0 < (column t).val) → invariant true target)
    {width state} (reachable : Reachable growth width state) :
    invariant (decide (0 < width)) (projectInterface window start state) :=
  open_invariant_of_reachable _ invariant initial preserved
    (project_reachable window start growth reachable)

/-- A predicate closed backwards under open steps is necessary along every exact
cyclic completion whose endpoint satisfies it.  The endpoint predicate may cover
any union of targets; no concrete search table is assumed. -/
theorem cyclic_completion_passes_window_coreachability
    (window : Nat) (start : Fin period) (growth : Fin period → Bool)
    (accepted : Interface window → Prop)
    (backwards : ∀ source target column,
      OpenColumnStep (projectClock window start growth) source target column →
      accepted target → accepted source)
    (width : Nat) (path : Nat → Interface period)
    (columns : Nat → Fin period → Fin 19)
    (steps : ∀ i, i < width →
      ColumnStep growth (path i) (path (i + 1)) (columns i))
    (terminal : accepted (projectInterface window start (path width))) :
    accepted (projectInterface window start (path 0)) := by
  induction width generalizing path columns with
  | zero => exact terminal
  | succ width ih =>
    have hs : ∀ i, i < width →
        ColumnStep growth (path (i + 1)) (path (i + 1 + 1)) (columns (i + 1)) := by
      intro i hi
      exact steps (i + 1) (by omega)
    have hnext := ih (fun i => path (i + 1)) (fun i => columns (i + 1)) hs terminal
    exact backwards _ _ _
      (project_column_step window start growth _ _ _ (steps 0 (by omega))) hnext

/-- Exact remaining-column necessity.  For example, `accepted r state` may mean
that a sound open-window distance to a union of targets is at most `r`. -/
theorem cyclic_completion_passes_window_distance
    (window : Nat) (start : Fin period) (growth : Fin period → Bool)
    (accepted : Nat → Interface window → Prop)
    (backwards : ∀ remaining source target column,
      OpenColumnStep (projectClock window start growth) source target column →
      accepted remaining target → accepted (remaining + 1) source)
    (width : Nat) (path : Nat → Interface period)
    (columns : Nat → Fin period → Fin 19)
    (steps : ∀ i, i < width →
      ColumnStep growth (path i) (path (i + 1)) (columns i))
    (terminal : accepted 0 (projectInterface window start (path width))) :
    accepted width (projectInterface window start (path 0)) := by
  induction width generalizing path columns with
  | zero => exact terminal
  | succ width ih =>
    have hs : ∀ i, i < width →
        ColumnStep growth (path (i + 1)) (path (i + 1 + 1)) (columns (i + 1)) := by
      intro i hi
      exact steps (i + 1) (by omega)
    have hnext := ih (fun i => path (i + 1)) (fun i => columns (i + 1)) hs terminal
    exact backwards width _ _ _
      (project_column_step window start growth _ _ _ (steps 0 (by omega))) hnext

#print axioms project_column_step
#print axioms project_reachable
#print axioms cyclic_reachable_passes_window_invariant
#print axioms cyclic_completion_passes_window_coreachability
#print axioms cyclic_completion_passes_window_distance

end DecimalColumnWindows
