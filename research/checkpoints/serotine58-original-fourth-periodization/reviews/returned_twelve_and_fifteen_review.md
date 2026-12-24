# Independent static review: returned twelve-cycle 和 conditional horizon15

Status: STATIC SEMANTIC / INTERFACE REVIEW PASS for the returned literal; CONDITIONAL ARGUMENT PASS for horizon15. No native Lean/compiler/checker, solver, graph/support query, or source theorem implementation was performed. This is not Lean acceptance.

## Exact inspected identities

- /tmp/p196-r58-la2tsyro/work/P196/UniformSixRelaxationProbe/ReturnedTwelveCoherentFourth.lean: SHA256 `9232f0b5eb0ba796b788562e8db62751d44b2c9a10badbe5f0bda0cf6592348b`; 6319 bytes.
- /workspace/scratch/6c01021eb5e1/work/SourceReplacementPeriodization.lean: SHA256 `4150ccf845c0a18f524002bf1884fde1fb60d98c13b5b4660e5f6de6a20fae48`; 6092 bytes.
- /tmp/p196-r58-la2tsyro/work/deps/P196/UniformSixRelaxationProbe/CoherentFourthStream.lean: SHA256 `5e3cd923079a59a0fa8455671d5abb9c4d4b68bf22765d761782fb90775bd9a7`; 12111 bytes.
- /tmp/p196-r58-la2tsyro/work/deps/P196/UniformCapLeftTailDynamics/FourthTail.lean: SHA256 `8b5bbbd487ddc98cbe17dd768f842a30e1f7ffd0f43248a26c8bc21e58d96d80`; 10288 bytes.

## ReturnedTwelveCoherentFourth

The observed w,z,x,b arrays match the returned phase-zero literal in issue481/comment8043534767. The explicit global v,k arrays agree with overlapping saved column-w six-row witnesses at starts0,2,4,6,8,10, including the closing overlaps. This is exact source-data correspondence, not a repeated support search.

RowCertificate preserves the original CoherentFourthUpTo interface: one bounded shared v/k stream, the observed quotient b, one explicit fifth/inlet witness retaining the SAME source quotient, unchanged FourTailStep at the original absolute parity, 和 both original odd guards. The fifth inlet is zero; no temporal equation for that fifth stream is asserted.

The twelve Fin12 cases are decidable statements of the original relation. Actual kernel acceptance remains separate. The extension to every t uses both successor shifts 和 (t%12)%2=t%2. The explicit closing edge is correctly row11→0:
`FourTailStep false false 10 0 11 5 5 15 0 2 11 11 11`.
The closing odd guard uses rows11→0→1, with v-values11,2,8; its active high inequality is3<=8.

coherent_every_horizon uses the SAME named v,k functions for every T. It retains terminal bounds, every edge below T, 和 every complete odd guard. same_port_period_twelve includes both coefficient 和 inlet. The bulk wrapper uses exactly6|12 和 changes only u by function equality.

No specification or visible Lean-interface defect was found. This is a globally coherent abstract fourth lift. It does not supply fifth-column physical dynamics, a cap, or a decimal return. The separate TwelveHiddenProductCycle module's ancestral filters remain separately attributable; this import does not assert their acceptance.

## Conditional horizon15 composition

Researcher4 owns source-replacement arithmetic; researcher62 owns SourceReplacementPeriodization; researcher58 owns the original consumer. No duplicate proof was produced.

For odd s, let p_i be the complete port at s+i. Seven complete two-edge blocks occupy indices0..14. Under period12 observations, blocks0 和6 have the same phase. The exact necessary rule is:

```text
Block(q,p0,p1,p2) and Block(q,p12,p13,p14)
imply Block(q,p12,p1,p2).
```

Block must preserve all three port bounds, BOTH original edges, 和 the FULL original odd guard. Mere common fibre, quotient equality, one-edge existence, or a rule that changes p1 or p2 would not justify this splice.

Given that rule, the closed segment is p12,p1,p2,...,p11,p12. Replacement supplies the first edge 和 first guard. Original edges1..11 和 odd guards at relative starts2,4,6,8,10 remain unchanged. In particular the last guard is p10,p11,p12; relative start11 has even absolute parity 和 no active odd guard. Every neighboring edge retains the SAME complete port.

The inspected generic source defines precisely this strong SourceReplacementAt, patches only the state at s, 和 invokes the existing periodic_extension with period12. No further cycle or pigeonhole premise is needed. The conditional construction is logically sound.

## Required final API checks

- Block6 needs p13,p14, both edges12→13→14, 和 guard12→13→14. A12-edge window alone is insufficient.
- At s=1 the original horizon is T>=15. The physical extractor still requires Fields.Laws E M (T+1); at minimal T15 this is Laws at16, including terminal-source bounds.
- All five observations, including b 和 next-time visible targets, must be phase-aligned.
- Reuse the reviewed forward offset=12-s%12 to turn the relative odd-start infinite stream into original origin-zero OriginalInfinite.
- Preserve any extra hypotheses or fixed-literal restriction in the actual source-replacement lemma. A theorem for one trace cannot justify every Observations12 trace.
- The physical wrapper must retain finite width/origin/uniform-column premises 和 match physical observations only on that finite prefix. No all-time physical periodicity follows.

## Completed root4 source-replacement interface inspection

The exact root4 source was subsequently read at immutable commit7846e4cf, path research/checkpoints/serotine4-stationary-fourth-projection/source_congruence/StationaryFourthOddSource.lean.txt. Git blob: ad617b6fb2d8251971d71544487a16c46c9bcb44. Its SOURCE_STAGE.json reports SHA25691f30bfb30f3c374bd2a4a96784d07fa70e9bc5e5d80e6e472e3f0d36f33d3f7,6316bytes, SOURCE_COMPLETE_UNCOMPILED.

The public endpoint `StationaryFourthOddSource.blocks_source_replace d t r q hodd hr hq` returns `(q.1,r.2.1,r.2.2)∈blocks d t`. Its statement retains q's ENTIRE source port 和 r's ENTIRE middle/terminal ports. The inspected proof extracts all three port bounds, both projected edges, 和 the original OddGuard, then returns all six components of mem_blocks. There is no fixed-literal restriction or extra physical hypothesis. This is exactly the strong source-replacement interface needed by the generic conditional construction, subject to root4's outstanding native proof gates.

Its two key consumers reuse existing even/odd inversion results. The following even edge fixes the middle coefficient. Two distinct odd source coefficients with that output can occur only at middle9, where both original guard antecedent equalities are impossible by parity. The proof preserves the incoming source port 和 unchanged middle inlet; it does not independently choose incompatible ports.

The original-specialization adapter must still perform these explicit representation transports:

- Convert each original FourTailStep existential into the exact projected Edge with `four_tail_projection_iff`, then convert the replacement edge back through the same equivalence.
- Generic TwoEdgeBlock's second edge is at phase `(q+1)%12`, whereas root4's block uses absolute `q+1`; the target bound similarly compares `(q+2)%12` with `q+2`. Use observation periodicity 和 `edge_at_phase`, particularly q=11. These expressions are not definitionally equal at the wrap.
- Root4 OddGuard is an implication from odd absolute time; generic G is the unconditional pair of guard implications. Use the explicit odd q premise to recover G after replacement. For q=s%12, preserve `(s%12)%2=s%2`.

No residual mathematical scope gap was found in this source-interface composition. Root4's proof remains source-only in the inspected manifest; no compiler or original-source-replacement gate was rerun, 和 this review does not upgrade its verification status.
