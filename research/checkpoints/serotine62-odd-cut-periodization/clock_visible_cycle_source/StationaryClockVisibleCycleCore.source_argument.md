# StationaryClockVisibleCycleCore source argument

## Status 和 scope

UNCOMPILED source-only draft. One public endpoint:
`UniformSixRelaxationProbe.StationaryClockVisibleCycleCore.three_visible_return_in_saved_core`.

This separate module is excluded from the current fixed two-module/six-endpoint gate. No Lean process, kernel replay, imported-object audit, workflow, ref update, or new accepted theorem occurred in this drafting task. The current StationaryClockComplement source is still a pending dependency.

## Exact statement

For arbitrary rotation 和 supplied `a : Nat → StationaryTripleCycle.Row`, assume:

1. `0<N` 和 `6∣N`.
2. For every `t<N`, the original rotated ThreeTailStep holds, using the exact source fields `(a t).v/w/z/x/inlet` 和 targets `(a (t+1)).w/z/x`.
3. Only the visible coefficients return: `(a N).w=(a 0).w`, 和 the corresponding z/x equalities.

The conclusion, for every original `t<N`, is:

```lean
∃ j : Fin coreCount,
  coreId j = encode (normalizedPhase rotation t)
    (normalizeVertex rotation (project (a t)))
```

The statement contains no return premise for source v, inlet, their projected quotient b, or a full Row. It gives no conclusion at original row N. The original supplied stream remains the quantified witness; the proof does not choose replacement source ports before N.

## Construction 和 proof dependencies

### 1. Patch only the closing row

Define `c s := if s=N then a 0 else a s`. Because N is positive, every original source row `s<N` is unchanged, including row0. The patched stream has an exact full-state equality `c N=c 0`.

For s+1<N, the original ThreeTailStep directly applies. At s+1=N, rewriting only w/z/x by the three return equalities supplies ThreeTailStep from the unchanged original source row to c N. This is valid because the original relation contains no target v or target inlet. No fourth-source temporal equation or physical realization is claimed.

### 2. Normalize the same source pairs

Define `f s := normalizeRow rotation (c s)`. For every original source s<N, pending `normalized_three_tail` followed by accepted `reference_valid_and_updates_of_three_tail_step` gives source Valid at `normalizedPhase rotation s`.

The target of each nonclosing edge has Valid from its own original next source edge. For the closing edge, source0 gives Valid for the patched target. Since 6 divides N, normalizedPhase at N equals normalizedPhase at0. Thus pending `normalized_step` gives the complete original stationary Step for every patched edge s<N.

No target validity is inferred merely from the three update equations. Its exact source has been identified in each case.

### 3. Reuse accepted periodic-edge preservation

The only private helper lifts accepted
`PeriodicSegment.phase_preserved` to the normalized Fin6 phase. It does not reprove modular repetition.

Apply accepted `PeriodicSegment.repeat_edges` to f, interval start0, lengthN, phase period6, relation
`fun q s r => Step (normalizedPhase rotation q) s r`.
The patched endpoint provides the full-state equality required by that existing theorem. The resulting repeated row stream has Step at every time with the original normalized phase.

Accepted `repeat_periodic` later identifies the copied row at t+N with the original normalized source row at t.

### 4. Apply the existing finite core theorem inside a copy

Positive N divisible by6 implies N≥6. For a fixed original t<N, apply accepted
`StationaryTripleCore.finite_path_in_saved_core` at index t+N, with finite horizon t+N+6. Its left margin2 is satisfied; its right margin6 is exact. The phase sequence is arbitrary `normalizedPhase rotation`; accepted `reference_phase_successor` supplies its advancement. There is no p0=0 premise.

Phase preservation identifies normalizedPhase(t+N) with normalizedPhase(t). Repetition identifies the row at t+N with normalizeRow(a t). Original ThreeTailStep bounds the same source v 和 inlet, so pending `normalized_project` rewrites the projection to normalizeVertex(project(a t)). This retains the original quotient b at every claimed row t<N.

## Imports 和 source identities

The implementation imports exactly:

- `P196.UniformSixRelaxationProbe.StationaryClockComplement` — current pending source, 9002 bytes, SHA256 `c88d13a01c82bd97306c62f0dbca88f3756b69850b417440cb3a37f3982cf2eb`; its accepted Words dependency intake is unchanged.
- `P196.UniformSixRelaxationProbe.StationaryTripleCore` — accepted source Git blob `a370df1036e3deee2eba3775a3251a8e89ab641f`, SHA256 `04e5a9f844f36211e56345587c3d85fcb4310034c501366c362feeede52785e3`.
- `P196.UniformSixRelaxationProbe.PeriodicSegment` — accepted source Git blob `84977fd8fe311664a97910b4e79fe31e5c3e9c12`, located at commit `aaf127d887a4dab9ed2750b8cc5f60b5e758c657`, path `research/checkpoints/serotine58-returned-twelve/first-run-51655714232/sources/PeriodicSegment.lean.txt`.

The current pending StationaryClockCore module is not an import. No additional physical extraction, original fourth/fifth temporal condition, cap-return assumption, or new graph enumeration is used.

## Audit 和 remaining verification

The companion imported audit repeats the complete public type as an explicit example 和 requests its axiom set. The implementation also prints the sole public endpoint's axioms. Both files are source-only.

The statement 和 seam argument have been reviewed statically during authorship. The actual Lean elaboration, strict compilation, emitted-object replay, 和 imported-type/axiom evidence are outstanding. No axiom-set result is predicted or asserted as observed.
