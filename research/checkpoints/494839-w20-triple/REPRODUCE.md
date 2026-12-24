# Reproduce this research checkpoint

## Current canonical verification

The exact [W20OuterTriple package](../../../reports/W20OuterTriple.md) is now
registered 和 verified: two active modules 和 six endpoints, with the
[source-bound receipt](../../../reports/research/W20OuterTriple/verification.json)
recording compilation, official replay 和 endpoint audits. The canonical
[TripleWitness.lean](../../../lean/P196/W20ScalarT240/TripleWitness.lean) 和
[TripleInterface.lean](../../../lean/P196/W20ScalarT240/TripleInterface.lean) are
byte-identical to their saved `.lean.txt` copies. All eight explicit projected
traces 和 the four interface controls are covered; the generic physical-cap
necessity adapter, external search/exporter equivalence 和 exhaustive search
statistics remain separate. No accepted `capsB` trajectory is supplied.

Current physical follow-through: [W20PrefixPhysical](../../../reports/W20PrefixPhysical.md) now supplies the actual-edge partial-prefix projection. [W20SavedPrefixCap](../../../reports/W20SavedPrefixCap.md) uses the same actual coefficients 和 suffix carries to exclude the specified phases47..53 prefixes, hence exactly eight saved traceFor representatives, at every width>=5. The weaker finite certificates remain valid; this does not exclude their head masks, other triple paths, smaller widths or all caps. The generic necessity adapter for the particular tripleEdgeB/traceB checker remains a distinct statement; the new projection targets partialEdgeB.

The pending compilation statements below describe the frozen local checkpoint,
whose failed attempt 和 original status are preserved in `STATUS.json` 和 logs.

## Isolated historical reproduction

Use the active canonical sources for the repository build. To inspect or
regenerate the preserved checkpoint, copy this whole directory to isolated
scratch first, then restore the `.lean` suffix on the three `.lean.txt` files
under `P196/W20ScalarT240/` in that copy. `export_lean.py` writes
`P196/W20ScalarT240/TripleWitness.lean` beside those restored scratch copies.
The historical compilation instructions below apply to that restored copy;
regeneration is unnecessary to use the already saved witnesses.

### Original checkpoint status 和 procedure


This directory is excluded from the verified source tree. Its source-review
status is PASS and its compiler/replay status is PENDING at publication.

The original Spec source is included without modification at
`P196/W20ScalarT240/Spec.lean.txt` in this archive. Restore `Spec.lean` only in
the isolated scratch copy described above. The computational files are self-contained:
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
