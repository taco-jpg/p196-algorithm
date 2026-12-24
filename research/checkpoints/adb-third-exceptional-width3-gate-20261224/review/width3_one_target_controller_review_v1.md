# Width-three one-target controller: source review

**PASS for the frozen source controller 和 plan. Execution 和 a separate native claim remain pending.**

| Artifact | SHA256 |
|---|---|
| `run_width3_gate.py` | `51fb25bd968fec73261a063f0cb9af024839a11bb4b1c3b6bb17e6067cd13960` |
| `WIDTH3_PLAN.json` | `6b3948040847b849b85d807f94991543ba6b00bae2044c90fbc825e73b68b93c` |
| `THIRD_IMPORT_CLOSURE.json` | `a42909d10e818a0434078b3145ad81ea4a4c59c6a7dc587f343f118df241b9d0` |

The exact full controller diff matches the supplied frozen diff. All nine helpers—`sha`, `read`, `save`, `pin`, `alarm`, `arm`, `guard`, `cleanup`, `phase`—和 main deadline initialization are byte-identical to reviewed baseline `db81445f…`.

The26 selected original modules exactly match the transitive selection from existing Third import metadata. Every source/object hash matches the pinned original Third receipt, whose status retains peer/canonical pending qualification. No SCC candidate or target enters the dependency selection. No old native gate or full object audit was repeated. Tool 和 runtime-core pins match the baseline.

The target is source `904fedcd…` with the exact eight reviewed public endpoints. A fresh regular source copy is created inside isolated `LEAN_PATH`; its target object must not preexist. The single strict build writes a regular local object, checked for regular-file identity 和 SHA256 before replay/audit. This avoids the earlier external-symlink discovery defect.

The controller schedules exactly one build, official replay 和 imported axiom audit. Build/audit retain `-j1 -DElab.async=false -DwarningAsError=true`. Accepted dependencies are imported from their existing pinned objects, without rebuilding them. Any failed stage stops the remaining stages; exact inventory 和 permitted-axiom checks precede acceptance.

The global60-second timer begins at main entry before preparation. The56-second native cutoff,4-second cleanup reserve, oneCPU,2GiB limit,64MiB actual-output-filesystem guard, fork/SIGALRM ownership registration, pre-exec cutoff 和 observed-child-reap timestamps remain unchanged. Fresh output paths 和 a separate single-use pointer preserve old attempts. Partial outputs supply no acceptance.

No concrete source blocker was found. No controller, Lean, checker, native probe, mathematical enumeration, or original proof replay was executed. The prospective slot is `UNASSIGNED`; this review supplies no lease, measured runtime, proof verdict, or canonical acceptance. The original three-target recovery remains unchanged.
