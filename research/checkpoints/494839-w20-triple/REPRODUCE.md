# Reproduce this research checkpoint

This directory is excluded from the verified source tree. Its source-review
status is PASS and its compiler/replay status is PENDING at publication.

The original Spec source is included without modification at
`P196/W20ScalarT240/Spec.lean`. The computational files are self-contained:
`triple_projection.py` reads the exact saved pair-support input and the
unchanged port functions under `provenance/`. No new full-cap query is involved.

The saved eight JSON traces are the actual computed work. Running
`python3 export_lean.py` reproduces TripleWitness.lean from those traces.
Running the projection script repeats the already-completed bounded graph
computation; do not rerun it merely to retrieve the existing witnesses.

For independent compilation, use the pinned Lean 4.19.0 toolchain (commit
6caaee842e94), set LEAN_PATH to this directory, and compile Spec, TripleWitness,
then TripleInterface in that dependency order, with -j1 and an explicit
output .olean for each. The original Spec dependency is also already
available in the team's canonical W20 source family.

Replay the resulting modules with the official lean4checker and inspect the
printed axiom reports. A successful source review alone is not compilation
or kernel replay. The two finite modules must retain compiler-pending status
until those checks complete.

The intended theorem scope is described in README.md and STATUS.json.
No accepted cap, global centre construction, ordinary Lychrel seed, or P196
conclusion follows from these projected witnesses.
