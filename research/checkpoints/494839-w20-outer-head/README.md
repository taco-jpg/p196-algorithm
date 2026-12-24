# W20/scalar T240 outer-head research checkpoint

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

