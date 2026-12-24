# Held padded-only verification gate

The unchanged source SHA256 `7aff81f7c92148b22a8b2dcfa69959b216821aeafdd8cafd45e74ccb7af74fd0`
contains exactly the original three padded middle theorems. The complete namespace
has 83 modules: 78 original accepted dependencies, FullWord, Projection, Actual,
CanonicalIntervalValue, and the one new target. No clock theorem, ExactValue,
legacy recovery or cache restoration is part of this proof scope.

The two required historical R13 components come from artifact17798782439, including
FullWord's original compile/replay/audit evidence under original_candidate_evidence/.
Actual comes from artifact17799348892, run51664353062. Generic comes from
artifact17798323693, run51661571083. Every component is checked against its actual
source, object, strict compile log, official same-object replay log and exact imported
axiom audit. The Actual receipt's predecessor hashes must agree with the separately
verified FullWord and Projection origins. Original failed aggregate statuses remain
preserved. All four accepted objects are reused without compilation or replay.

The native target receives exactly three sequential stages: strict Lean4.19
compilation with warningAsError, official same-object replay and a complete imported
three-name axiom audit. Only propext, Classical.choice and Quot.sound are allowed.
Each native stage has 8GiB address-space, 64MiB stack and 600-second CPU/wall limits.
All original imports are checked before and after those stages. Failure preserves
actual logs and any produced compiler object; no failure is relabeled as acceptance.

The workflow uses the existing finite branch and concurrency group. runner.temp is
used only at step context; shell work paths use RUNNER_TEMP. The known workflow
validation failure51667256112 is admissible only if the live API still proves zero
jobs and zero artifacts at its exact98cf revision. The accepted generic predecessor
and one explicitly reviewed completed clock execution exhaust the other permitted
prior runs. An unknown or prior padded execution fails closed.

preparation_hold is true. reviewed_clock_run binds successful run51667924997 at
commit5c91efaa, with the original receipt preserved under history/. The root
publisher owns release and ref activation. This prepared workflow is inactive. Source/API validation is distinct from native theorem
acceptance; the new padded source is not declared verified by this packet alone.
