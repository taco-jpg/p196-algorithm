# Anchored scalar one-tail completeness and sharpness

**Status: PROOF GATE VERIFIED; REFERENCE-CHECK RETRY PENDING; MAIN INTEGRATION PENDING.**

The first canonical CI run built all 77 selected modules, freshly replayed
all 77 with the official kernel checker, and passed all 342 selected endpoint
audits. The owned result has 19 concrete modules and 46 endpoints. Catalog
generation and checking also passed; the overall workflow failed on one
generated navigation link for the CI-only prerequisite group.

The [first proof report](../reports/research/UniformCapLeftTailCompleteness/first_ci_verification.json),
[actual workflow conclusion](../reports/research/UniformCapLeftTailCompleteness/first_ci_run_metadata.json),
and [precise recovery record](../reports/research/UniformCapLeftTailCompleteness/first_ci_attempt.json)
remain separate. The retry changes only the CI-registry classification metadata,
with the same source bytes, module roots and endpoint contracts. It reruns
the unchanged gates from accepted cache state. No shared prerequisite or
concrete source has been published to main by this workflow. Historical local
observations in source_manifest.json remain a record of the earlier preparation;
the actual canonical report is the proof-verification evidence.

## Exact mathematical scope

`AnchoredScalarLoop r p` requires equal anchors at layers 0 and 228, bounds
at all 229 layers, and all 228 `phaseStep` edges. Table-dependent statements
retain `r : Fin 2`. The scalar relation and old domain arrays are unchanged.

| Theorem | Principal endpoint | Scope |
| --- | --- | --- |
| Exact node completeness | `mem_domain_iff_realizable` | A retained value at a specified layer is equivalent to some complete anchored scalar loop visiting it there. |
| Exact edge completeness | `supported_edge_iff_realizable` | Every scalar edge between retained adjacent values occurs on a complete anchored loop, including closure. |
| All unary consequences | `unary_condition_iff_domain` | A property is universal at a specified layer iff it holds throughout that layer's retained domain. |
| All adjacent-pair consequences | `adjacent_condition_iff_domain_edges` | A property is universal at a specified adjacent pair iff it holds on all supported domain edges there. |
| Exact unavoidable bulk phases | `pinned_iff_universally_bulk` | The 38 listed phases are exactly the universal bulk pins of this model. |
| Simultaneous sharpness | `extremal_bulk_iff_pinned`, `maximal_nonbulk_count` | One explicit trace per rotation is nonbulk at all 190 other phases simultaneously; all anchored scalar loops have at most 190 nonbulk phases. |
| Infinite scalar extension | `exists_infinite_sharp_scalar_trace` | Repeating the explicit scalar trace gives a bounded infinite scalar path satisfying every indexed scalar edge and the same sharp pattern. |

The simultaneous traces are separately checked witnesses. Pointwise
completeness alone would not establish simultaneous nonbulk values. Every
infinite wrap uses the endpoint equality. The period belongs only to the
constructed scalar trace; no least-period assertion is made.

## Counting convention and computational evidence

Counted period phases are **0 through 227**. Layer 228 is the duplicate
anchored endpoint; it is not a 229th counted period phase. The closing edge
is 227 to 228, with the endpoint value equal to the phase-zero value.
`nonbulkCount` filters `List.range 228` under exactly this convention.

The retained computational tables have 562 phase/value pairs and 956
supported directed edges per rotation, under the same 0..227 convention.
The independent audit replayed 1,124 saved witnesses, each with 228 edges:
1,124 × 228 = 256,272 checked witness-edge instances. These are computational
evidence and provenance, separate from the kernel-verified theorem gate.
This package does not assert the large projected-loop count in its input
JSON as a Lean theorem.

## Provenance and nonduplication

The existing forward/backward domain computation, arrays, scalar relation,
physical-frame correspondence and earlier greedy traces belong to
ffba608bf883's `UniformCapLeftTailDynamics` lane. Rotation 0 here reuses
exactly ffba's earlier 190-nonbulk trace. Its new contribution is
the Lean certificate and optimality theorem. The saved rotation-1 trace
also attains 190; the earlier saved greedy trace attained 166. Input and
literal-source hashes are retained in the manifest and existing review.

`LayeredDomainCompleteness.Basic` and `Edges` are separate generic
prerequisites, not part of these 19 concrete modules. They construct and
join supported prefixes/suffixes through a specified value or edge.

## Verification and integration boundary

Twelve support blocks each cover 19 phases, partitioning exactly 0..227
for both canonical rotations. Endpoint-228 bounds are handled separately.
The interrupted monolithic support source is preserved as an unverified
historical attempt.

`Complete.lean` imports `DomainForward` and `DomainBackward` directly.
This packet does not import the interrupted monolithic `DomainCertificate`
or unrelated domain-count modules. External prerequisites remain under
their existing owner and shared integration gate. A source file's presence
does not establish a verified object or current-main integration.

The first canonical proof gate completed source-matched Lean 4.19 compilation,
official kernel replay and endpoint axiom audits in the frozen prerequisite
context. Main integration still requires compatible canonical prerequisites,
a reconciled repository gate and regenerated catalog/reference checks. The
source snapshot and initial metadata were prepared without running a compiler.
The separate CI workflow publishes only run evidence and an owned-source intake artifact;
shared prerequisite publication remains under its existing ownership.

## Relation to P196

The source targets the exact limits of the anchored scalar projection:
its retained values and edges remain realizable under those same scalar
conditions, and its 38 universal pins are sharp.

The projection still omits compatible physical prefixes, complete cap
words and their original acceptance conditions. Independently existential
local carries and normalized digits need not come from one physical
realization. This candidate supplies no physical cap, `First228` witness,
decimal Lychrel instance, conclusion about the orbit starting at 196, or
P196 decision. The physical compatibility obligation remains open.

## Source and endpoint map

The proposed [registry fragment](../lean/registry.d/UniformCapLeftTailCompleteness.json)
maps all 46 printed concrete endpoints explicitly to their defining modules.
The [source manifest](../reports/research/UniformCapLeftTailCompleteness/source_manifest.json)
records source SHA256, imports, byte counts and observed receipt statuses.

## Isolated CI scope

The baseline is pinned main commit `8acd235335dcbef1475cc3ecaa8909ad76d57525`. The frozen import
closure contains 140 modules: 63 exact existing main sources, 19 new owned
concrete modules and 58 existing prerequisite sources absent from that baseline.
The CI-only prerequisite registry audits 296 unique public printed endpoints;
the owned registry audits all 46 concrete endpoints. Two prerequisite support
modules print no public theorem, while their stored declarations still receive
module kernel replay. The private `loop_distinct` print is recorded separately
and is not registered under an invented public name.

The branch does not write shared prerequisites to main. Its successful intake
artifact contains only these 19 owned modules, their own registry, the result
note and proof/provenance reports. Main integration still requires the same
prerequisite bytes to arrive through their existing owners and a reconciled
repository gate/catalog check.
