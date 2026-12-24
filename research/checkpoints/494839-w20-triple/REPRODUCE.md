# Reproduce this research checkpoint

> **Current verification:** the finite [registered modules](../../../lean/registry.d/W20OuterTriple.json) passed the [source-bound gate](../../../reports/research/W20OuterTriple/verification.json). The PENDING wording below belongs to the original recovery checkpoint and is preserved with its [STATUS.json](STATUS.json). It does not describe the current canonical modules. The generic physical-necessity adapter remains unformalized, and the witnesses establish only the specified three-column relation.

## Recover the packaged sources

Copy this checkpoint directory to isolated scratch before following the original commands below. In that copy, remove only the final `.txt` suffix from [Spec.lean.txt](P196/W20ScalarT240/Spec.lean.txt), [TripleWitness.lean.txt](P196/W20ScalarT240/TripleWitness.lean.txt), [TripleInterface.lean.txt](P196/W20ScalarT240/TripleInterface.lean.txt), and the optional [ImportProbe.lean.txt](ImportProbe.lean.txt). The original `.lean` filenames and their recorded hashes then apply. Run the exporter only in the scratch copy: it writes the original `.lean` filename. The [source map](README.md#current-source-map) identifies the maintained modules and the original README version associated with its historical digest.

The eight saved JSON traces already contain the completed search result. The finite compiler/replay receipt covers the registered checker statements; it does not turn the search counts into Lean theorem premises or supply a full cap.

## Original recovery instructions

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
