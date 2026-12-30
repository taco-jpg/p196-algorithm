> **Maintained English reading copy.** The [preserved original](README.md) remains unchanged. Links and runnable locations below use the canonical subject layout. Verification and source-byte claims belong only to their recorded historical source/module identities; verification of the renamed modules remains pending.

# W20/scalar T240 outer-head research checkpoint

## Historical formalization in the current layout

The later [W20ScalarT240 report](../../../../reports/boundaries/scalar-240/coupled-outer-head-rigidity.md) and
[registry](../../../../lean/registry.d/boundaries/scalar240/outer-columns/Scalar240ScalarT240.json) record seven historical Lean
modules and 29 registered endpoints, including three later public Tail helper aliases
for the inner-column consumer. `caps_head_domain` formalizes the original
head domains; `three_edges_exclude_head12` and `caps_head_bulk_except45` remove the
phase 25/26/27 branch independently in each lap. Every accepted cap has the bulk
head except at 45/125/205, where the necessary domain remains{4,9}.

The Python/V8 agreement and saved two-column census remain COMPUTED; no theorem
identifies those external programs or their JSON with the Lean checker. The open
`Construction` still requires width>=23 and all 240 actual edges, including 239-to-0.
`caps_width_two` proves only a necessary lower bound 2. No accepted cap or peeling
result is supplied, and no unknown row or scalar inlet is assumed 80-periodic.

The later [W20OuterTriple package](../../../../reports/boundaries/scalar-240/coherent-three-column-limits.md) also
certifies eight explicit 240-row traces in a weaker three-column relation, plus
its interface controls. The earlier two-column census and saved-data provenance
remain computational; the projected traces supply no accepted physical cap.

## Current source and evidence map

| Initial reference | Retained source and scope |
| --- | --- |
| `T240Spec.lean` | [Original at a351479a](https://github.com/taco-jpg/p196-algorithm/blob/a351479a348b329da35aec31b55f87ca101a9594/research/checkpoints/4363-w20-t240/T240Spec.lean); [renamed canonical Spec.lean](../../../../lean/P196/Boundaries/Scalar240/Core/Spec.lean). |
| `Tail.lean` | [Original at a351479a](https://github.com/taco-jpg/p196-algorithm/blob/a351479a348b329da35aec31b55f87ca101a9594/research/checkpoints/4363-w20-t240/Tail.lean); [current canonical Tail.lean](../../../../lean/P196/Boundaries/Scalar240/Suffixes/Tail.lean). The initial import/alias changes remain in [Tail.api.patch](../../../../reports/boundaries/scalar-240/coupled-outer-head-rigidity/evidence/Tail.api.patch); the later public helper aliases are documented separately in the [inner-column migration record](../../../../reports/boundaries/scalar-240/inner-column-domains/evidence/source-migration.json). |
| Initial head controls | [V8 output](head_projection_initial.json), [independent Python program](head_projection.py), and [Python output](head_projection.json). These remain COMPUTED controls. |
| Coupled defect exclusion | [Historical argument](exception26.en.md) and the registered [ExceptionalHead.lean](../../../../lean/P196/Boundaries/Scalar240/OuterColumns/ExceptionalHead.lean) proof, using actual physical ports and all three laps. |
| Two-column relaxation | [Profile program](pair_profiles.py), [eight computed profiles](outer_pair_profiles.json), and [relaxed example](outer_pair_offset0_T240.json). Neither the profiles nor the example establish full cap acceptance. |
| Earlier restricted exclusions | [Captured-front restriction](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-6570922468) and [isolated matched-port restriction](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-6570950200), retaining their original hypotheses. |

The statement below that source copies were “here” describes the initial workspace. The maintained Lean files are at the canonical locations above; the original checkpoint files remain available at their exact Git revision. The [initial provenance](provenance.json) is preserved as a historical record: its README digest identifies the [original unannotated README](https://github.com/taco-jpg/p196-algorithm/blob/3fb3653c53ff1d628d3a7a3dfb9a0cc1c810a218/research/checkpoints/494839-w20-outer-head/README.md), and its two `original_sources` digest claims differ from the subsequently retrieved a351479a files. The later [migration provenance](../../../../reports/boundaries/scalar-240/coupled-outer-head-rigidity/evidence/provenance.json) records the original Git blobs and corrected source identities; the [source manifest](../../../../reports/boundaries/scalar-240/coupled-outer-head-rigidity/evidence/source_manifest.json) identifies all seven maintained modules. The four initial computational payloads retain their recorded hashes.

## Historical checkpoint before formalization

The original status and pending-work descriptions below are retained as development history; the registered scopes above supersede their named pending claims.

Status: COMPUTED only. No Lean theorem, accepted centre, all-width exclusion, or P196 verdict.

Original source: a351479a348b329da35aec31b55f87ca101a9594,
research/checkpoints/4363-w20-t240/T240Spec.lean, predicate capsB width rows=true.
The original checkpoint described T240Spec.lean and Tail.lean as unchanged
provenance copies here; those copies are not present in this directory. The
canonical sources are [Spec.lean](../../../../lean/P196/Boundaries/Scalar240/Core/Spec.lean) and
[Tail.lean](../../../../lean/P196/Boundaries/Scalar240/Suffixes/Tail.lean). The published
[provenance record](../../../../reports/boundaries/scalar-240/coupled-outer-head-rigidity/evidence/provenance.json)
records historical Spec byte identity; [Tail.api.patch](../../../../reports/boundaries/scalar-240/coupled-outer-head-rigidity/evidence/Tail.api.patch)
records the first import relocation and four public aliases for the reused Tail proofs.
The later [inner-column migration](../../../../reports/boundaries/scalar-240/inner-column-domains/evidence/source-migration.json)
adds three further aliases; historical canonical provenance separately records its then-current Tail hash. Those records are not a verification of the renamed Tail module.

The [source-hash audit](provenance.json) checked the exact Git blobs at the pinned
original commit. Both earlier original-source SHA256 values were incorrect for
that commit; `historical_reported_original_sources` preserves those values, and
`original_sources` now records the verified hashes. The later canonical provenance
matches the fetched bytes. Retained payload hashes describe this historical
checkpoint before the current status/navigation corrections.
Root reserved this separate OUTER-head lane at #481 comment8022658864.
The original W23 solver, INNER penultimate projection, and scalar16 conjugacy remain owned elsewhere.

## Historical work at this checkpoint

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
At that historical stage, runtime_setup owned the actual edge-to-head Lean adapter and Root still had to include its source before a checked mathematical claim. The later historical formalization is described above; verification of the renamed modules remains pending.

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
<!-- End of English reading copy. -->
