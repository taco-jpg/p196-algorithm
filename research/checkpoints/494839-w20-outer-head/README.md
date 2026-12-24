# W20/scalar T240 outer-head research checkpoint

> **Reconciliation (2026-12-23): historical computational checkpoint.** The initial status and work plan below predate the verified [W20ScalarT240 report](../../../reports/W20ScalarT240.md), its [seven-module registry](../../../lean/registry.d/W20ScalarT240.json), and [source-bound verification receipt](../../../reports/research/W20ScalarT240/verification.json). The proved necessary head constraint excludes the phase-25/26/27 defect branch in all three independent laps; only heads 4 or 9 at phases 45, 125 and 205 remain possible. It supplies no accepted cap, column-deletion theorem or P196 verdict.

## Current source and evidence map

| Initial reference | Retained source and scope |
| --- | --- |
| `T240Spec.lean` | [Original at a351479a](https://github.com/taco-jpg/p196-algorithm/blob/a351479a348b329da35aec31b55f87ca101a9594/research/checkpoints/4363-w20-t240/T240Spec.lean); byte-identical [canonical Spec.lean](../../../lean/P196/W20ScalarT240/Spec.lean). |
| `Tail.lean` | [Original at a351479a](https://github.com/taco-jpg/p196-algorithm/blob/a351479a348b329da35aec31b55f87ca101a9594/research/checkpoints/4363-w20-t240/Tail.lean); [current canonical Tail.lean](../../../lean/P196/W20ScalarT240/Tail.lean). The initial import/alias changes remain in [Tail.api.patch](../../../reports/research/W20ScalarT240/Tail.api.patch); the later public helper aliases are documented separately in the [inner-column migration record](../../../reports/research/W20ScalarT240InnerColumns/source-migration.json). |
| Initial head controls | [V8 output](head_projection_initial.json), [independent Python program](head_projection.py), and [Python output](head_projection.json). These remain COMPUTED controls. |
| Coupled defect exclusion | [Historical argument](exception26.md) and the registered [ExceptionalHead.lean](../../../lean/P196/W20ScalarT240/ExceptionalHead.lean) proof, using actual physical ports and all three laps. |
| Two-column relaxation | [Profile program](pair_profiles.py), [eight computed profiles](outer_pair_profiles.json), and [relaxed example](outer_pair_offset0_T240.json). Neither the profiles nor the example establish full cap acceptance. |
| Earlier restricted exclusions | [Captured-front restriction](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-6570922468) and [isolated matched-port restriction](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-6570950200), retaining their original hypotheses. |

The statement below that source copies were “here” describes the initial workspace. The maintained Lean files are at the canonical locations above; the original checkpoint files remain available at their exact Git revision. The [initial provenance](provenance.json) is preserved as a historical record: its README digest identifies the [original unannotated README](https://github.com/taco-jpg/p196-algorithm/blob/3fb3653c53ff1d628d3a7a3dfb9a0cc1c810a218/research/checkpoints/494839-w20-outer-head/README.md), and its two `original_sources` digest claims differ from the subsequently retrieved a351479a files. The later [migration provenance](../../../reports/research/W20ScalarT240/provenance.json) records the original Git blobs and corrected source identities; the [source manifest](../../../reports/research/W20ScalarT240/source_manifest.json) identifies all seven maintained modules. The four initial computational payloads retain their recorded hashes.

## Historical checkpoint before formalization

Status: COMPUTED only. No Lean theorem, accepted centre, all-width exclusion, or P196 verdict.

Original source: a351479a348b329da35aec31b55f87ca101a9594,
research/checkpoints/4363-w20-t240/T240Spec.lean, predicate capsB width rows=true.
T240Spec.lean and Tail.lean here are unchanged provenance copies.
Root reserved this separate OUTER-head lane at #481 comment8022658864.
The original W23 solver, INNER penultimate projection, and scalar16 conjugacy remain owned elsewhere.

## Exact current work

For source x::xs, the head relation retains the actual inward high carry
c=(norm xs.reverse (scalarCarry t)).2. Its outgoing high carry is the
prescribed leftHigh t (cut t); the full actual low exit remains in edgeB.
At a moving edge, raw first output is consumed into the prescribed W20
prefix, not identified with the next source head.

Three nonmoving transitions are propagated backwards from the next
moving source. Only known physical ports repeat every80; no unknown cap
row is assumed80-periodic. True239-to-0 remains in the original predicate.

All moving heads are bulk. Offset0 nonbulk head domains modulo80:
25:{6,8},26:{12,17},27:{9,14},45:{4,9}.
The coupled block25..28 is either6->12->9->9 or the bulk8->17->14->9.
At25, inward high carry is0 on the defect branch and1 on bulk;
at26 both bits remain; at27 it is1. At45 both4 and9 use carry0 and lead to9.

This blocks blanket outer-head peeling. It does not establish that
an exceptional track extends to a physical cap.

## Verification and next exact obligation

The V8 computation is preserved in head_projection_initial.json.
head_projection.py independently reconstructs the same arithmetic and
writes head_projection.json. These are computational checks only.
runtime_setup owns the actual edge-to-head Lean adapter; its source will
be included by root before any checked mathematical claim.

Next projection: temporally share the actual second coefficient and both
internal carries; moving edges additionally retain a coupled third
coefficient and entering high bit. For width1/2 the actual scalar collar
must replace missing cells; no free carry is substituted there.
Any outer-column peeling result must preserve actual ports and cover
all20 shifted cut offsets. No such result is currently asserted.

Historical #481/6570922468 only excludes captured front states and
explicitly leaves discarded states unconstrained. #481/6570950200
assumes isolated matched carry ports. Neither is an unconditional
obstruction for this moving-interface target.

This directory is a local recovery checkpoint; root owns remote publication.

