# Absolute-start visible-cycle core: source argument

## Status

UNCOMPILED, source-only alternative to the preserved start-zero draft. The old source SHA256 `28872b6eb6dcd6f6ef705e8ae7f655858de65abea3b2193ab127cd1769c960fa` 和 its audit remain unchanged. The current first two-module/six-endpoint gate, its controller, pins, refs, 和 source files are untouched.

The sole public endpoint is
`UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsolute.three_visible_return_in_saved_core`.
Two private lemmas lift accepted phase preservation 和 check recovery of the original zero-start contract. The imported audit checks the complete strengthened public type 和 prints that endpoint's axioms.

## Exact strengthening

The new natural parameter `start` is arbitrary. Every supplied edge at local index t<N has original absolute parity `decide ((start+t)%2=0)` 和 clock `sixValue rotation (start+t)`. There is no even-start, six-aligned-start, or start-origin assumption.

The Row stream remains locally indexed: a t is the supplied row corresponding to absolute time start+t. Its fourth coefficient 和 inlet are retained. The only return hypotheses remain the three equalities for w/z/x at local N 和0. The period assumptions remain 0<N 和6∣N.

For every original local t<N, the conclusion is:

```lean
∃ j : Fin coreCount,
  coreId j = encode (normalizedPhase rotation (start+t))
    (normalizeVertex rotation (project (a t)))
```

There is no quotient-b return, hidden-port return, target-validity premise, or conclusion for original row N.

## Why the absolute indexing matters

Replacing the clock rotation by rotation+start while evaluating update parity at local t would lose the original parity when start is odd. The new proof does not make that substitution. It calls pending `normalized_three_tail` 和 `normalized_step` at their time argument `start+s` for every original local edge s.

No transformed or reindexed `Fields.Laws` is asserted. A later physical consumer may supply a t from its actual row at absolute start+t, but this symbolic theorem does not construct that physical extraction or infer physical return conditions.

## Proof boundary

As in the preserved draft, c s is a s for every s<N, while c N is patched to a0. Only the closing target changes. Original ThreeTailStep reads only target w/z/x, so the stated visible returns supply the patched closing edge without identifying the hidden fields.

Each source row supplies its normalized validity at phase(start+s+clockOffset rotation). Nonclosing targets receive validity from their own next source edge. The closing target receives source0 validity at phase(start+clockOffset rotation). Accepted phase preservation with offset start+clockOffset rotation 和 period N shows that this equals the phase at start+N.

The proof explicitly transports start+(s+1) to (start+s)+1 when applying normalized_step. It does not change either parity or clock in the original edge premise.

Accepted `PeriodicSegment.repeat_edges` is applied with phase-indexed relation:

```lean
fun q s r => Step (normalizedPhase rotation (start+q)) s r
```

Its phase6 reduction is discharged by the existing `phase_preserved` theorem, lifted through normalizedPhase. Repeated full rows supply the exact original Step at every copied position. No independent recurrence or periodic-edge proof is added.

The accepted finite-core theorem uses arbitrary phase function:

```lean
fun s => normalizedPhase rotation (start+s)
```

Accepted `reference_phase_successor` gives phase advancement. Positive N divisible by6 implies N≥6, so the copied index t+N satisfies the core's left margin2. Horizon t+N+6 meets its right margin6 exactly. Phase 和 full-row repetition transport the result to the same original source at t. Pending normalized_project, using bounds from that source's original ThreeTailStep, retains its full projected quotient.

## Original contract recovery 和 replacement assessment

The private Lean theorem `start_zero_recovers_original` repeats the exact public type of the preserved start-zero result. It obtains that type solely by specializing the new public theorem at start=0 和 simplifying Nat.zero_add. No assumption or conclusion is weakened, 和 the old draft is not imported.

Therefore this draft can replace the planned single public endpoint in mathematical scope: it covers arbitrary start while recovering every old start-zero application. It still has one public endpoint, one target module, one full imported-type example, 和 one public axiom print in each source/audit. Its extra parameter requires an explicit future source/type pin update; no such controller, packet, or ref update occurred here.

## Dependencies 和 closure

The three direct imports are unchanged:

- StationaryClockComplement, pending c88d13a01c82bd97306c62f0dbca88f3756b69850b417440cb3a37f3982cf2eb.
- Accepted StationaryTripleCore,04e5a9f844f36211e56345587c3d85fcb4310034c501366c362feeede52785e3.
- Accepted PeriodicSegment,f1e3bc7bebc94162b1247e300e7e6a44033ba303a5fd6985316abc59c3ca6369.

Consequently the independently computed closure remains346 dependency modules once the existing PeriodicSegment receipt 和 actual Complement acceptance are bound: current344 selected accepted pairs, PeriodicSegment, 和 Complement. The new visible-cycle target makes347 source modules in its future build context. Current StationaryClockCore is not a dependency.

## Verification boundary

All actual compilation, emitted-object replay, 和 imported-object type/axiom checks remain unrun for this draft. Static authorship review found no mathematical seam or indexing gap. This source argument records a proposed Lean proof, not observed native acceptance. No native process, original dependency replay, runtime retrieval, external publication, ref change, or gate expansion is part of this task.
