import P196.Certificates.Encoding.DecimalColumnEncoding.Reachability

/-! A regression control for the original period-72 column relation. -/
namespace KnownRootControl
open DecimalColumnReachability

def growth (t : Fin 72) : Bool := t.val % 4 == 0

def column (t : Fin 72) : Fin 19 :=
  match t.val % 4 with
  | 0 => ⟨10, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | _ => ⟨5, by decide⟩

def destination : Interface 72 :=
  ⟨growth, fun t => t.val % 4 == 2, fun _ => ⟨0, by decide⟩⟩

theorem step : ColumnStep growth (root growth) destination column := by
  unfold ColumnStep LocalDecimal
  decide +kernel

theorem first_positive : ∀ t, 0 < (column t).val := by
  decide +kernel

theorem reachable : Reachable growth 1 destination :=
  .append column .zero step (fun _ => first_positive)

theorem accepted_by_inductive_invariant
    (invariant : Bool → Interface 72 → Prop)
    (initial : invariant false (root growth))
    (preserved : ∀ started source target column,
      invariant started source → ColumnStep growth source target column →
      (started = false → ∀ t, 0 < (column t).val) → invariant true target) :
    invariant true destination :=
  invariant_of_reachable growth invariant initial preserved reachable

#print axioms step
#print axioms reachable
#print axioms accepted_by_inductive_invariant
end KnownRootControl
