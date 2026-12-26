# Exact deterministic physical-cap execution

## Current canonical scope

[PeriodicCapDynamics](../../../lean/registry.d/boundaries/periodic-caps/periodic-cap-return/PeriodicCapDynamics.json) owns six endpoints in [Dynamics.lean](../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/Dynamics.lean), namespace `PeriodicCapReturn.Dynamics`: `middle_of_accept`, `candidate_of_accept`, `step_eq_some_iff`, `walk_of_edges`, `walk_of_left_caps` and `walk_of_right_caps`.

The executable step succeeds exactly when the complete original `Accept` predicate holds for the joined cap/bulk words. The walk retains the absolute clock through every edge. Returning-cap consequences retain the specified period and actual final seam; no equality between cap rows at 114, 228 or 456 is introduced. No numerical exhaustion or cap instance is supplied.

[The original canonical receipt](../../../docs/audit/history/structural_cap_696a4dd_report.json) passed at `696a4dd23f2105cf35316b542ea4966293a0efa6`, changed against `1ee8e0c`: 43 selected modules, 11 groups, 75 endpoint entries and 43 fresh official replays. This package contributes six entries to that broader gate. [The structural checkpoint](../../../research/boundaries/periodic-caps/structural-repair2-20261224/README.md) retains earlier failed attempts; [whole-current-tree composition](../../../docs/VERIFICATION.md#current-active-verification) is a separate evidence binding. The original standalone verification note follows unchanged.

## Original packet note (retained historical wording)


The executable step retains both actual normalizations, physical guards, border equality, and the next bulk word.
Its success is equivalent to the unchanged complete literal Accept predicate.
Any actual period-p cap executes from its root word back to that word after p physical edges.
The absolute clock advances through every edge, including 683-to-0 for the claimed684 search.
No shorter cap-word period is imposed.
The new computational enumerations have no Lean exclusion theorem or witness yet.
Lean4.19 compilation and official kernel replay passed with only propext and Quot.sound.
