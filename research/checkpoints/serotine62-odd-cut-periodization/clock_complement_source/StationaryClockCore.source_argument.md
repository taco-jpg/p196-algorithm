# StationaryClockCore: finite consumer source/API argument

Status: SOURCE_ONLY. This module depends on the parent's source-only StationaryClockComplement snapshot, Git blob `22e5c5dd714fffa3308844e4781665d2d0b80ef9`. Neither new consumer has been compiled or replayed. No native verification, workflow, branch, or ref operation was performed for this module.

## Exact accepted dependency contract

The accepted `P196.UniformSixRelaxationProbe.StationaryTripleCore` source was retrieved from the existing manifest locator:
Git blob `a370df1036e3deee2eba3775a3251a8e89ab641f`, source SHA256 `04e5a9f844f36211e56345587c3d85fcb4310034c501366c362feeede52785e3`, 1,913 bytes.
Its existing theorem is used directly:

```lean
theorem finite_path_in_saved_core
    (T : Nat) (p : Nat → Phase)
    (hp : ∀ s, s < T → p (s+1) = next (p s))
    (a : Nat → Row)
    (hstep : ∀ s, s < T → Step (p s) (a s) (a (s+1)))
    (t : Nat) (left : 2 ≤ t) (right : t+6 ≤ T) :
    ∃ j : Fin coreCount, coreId j = encode (p t) (project (a t))
```

The phase function is arbitrary, with advancement required only before T. There is no premise `p 0 = phase 0`. The proof does not re-establish any rank bound, saved-core fact, enumeration, or edge certificate.

The accepted `StationaryTripleTailBridge` source is Git blob
`8f70eab7911b99785a4a141c957157a681ab597c`, SHA256
`66e4f59b30e40852371efd29f968c4770820e333c85497d49fa56a913138cf85`.
It supplies `reference_phase_successor` 和
`reference_valid_and_updates_of_three_tail_step`.

The new base snapshot supplies `normalized_three_tail`, `normalized_step`,
`normalized_project`, 和 the exact definitions `clockOffset`,
`normalizedPhase`, `normalizeRow`, `normalizeVertex`.
This consumer does not alter that base.

## Endpoint 1: explicit terminal validity

`finite_three_tail_in_saved_core` takes an arbitrary rotation, a supplied
`a : Nat → Row`, the original `ThreeTailStep` at every source time strictly below T,
和 `Valid (normalizedPhase rotation T) (normalizeRow rotation (a T))`.
It concludes saved-core membership of exactly

```lean
encode (normalizedPhase rotation t)
  (normalizeVertex rotation (project (a t)))
```

for `2≤t` 和 `t+6≤T`.

1. Set the phase function to `normalizedPhase rotation` 和 the graph row stream to
   `fun s => normalizeRow rotation (a s)`.
   The accepted `reference_phase_successor` proves phase advancement after reassociating
   the constant clock offset. No phase reset is used.
2. At each source time below T, the original edge is transformed by
   `normalized_three_tail`. The accepted bridge supplies validity of that same
   normalized source row.
3. For a graph edge at s<T, the target time s+1 is either below T or equals T.
   In the first case, its own supplied outgoing original edge supplies validity.
   In the second case, use precisely the explicit terminal-validity premise.
   The base `normalized_step` now supplies the original graph Step.
4. Apply the accepted finite core theorem once, with its existing two/six margins.
5. Since `t+6≤T`, the original edge at t supplies the bounds
   `(a t).v≤18` 和 `(a t).inlet≤1`.
   The base `normalized_project` rewrites the graph projection to the exact requested
   `normalizeVertex rotation (project (a t))`.
   No replacement predecessor, inlet, or projected carry is chosen.

The explicit terminal premise concerns the same supplied row a T. It is not inferred
from the preceding target updates, which do not constrain the target predecessor
or its inlet.

## Endpoint 2: the actual terminal outgoing edge

`finite_three_tail_in_saved_core_with_terminal_edge` instead assumes the
original `ThreeTailStep` at every time s≤T. Its edge at T supplies source validity
of exactly `normalizeRow rotation (a T)` through the same base transformation
和 accepted bridge. Endpoint 1 then applies without any further choice.

The extra premise reads the supplied target observations at T+1. The conclusion
retains the same two/six margins; no claim of optimality is made.

## Preserved boundaries

Both statements retain the original absolute parity `decide (s%2=0)`,
original crop flag `false`, 和 source clock `sixValue rotation s`.
The observed output includes the same quotient projection of the supplied source
predecessor 和 inlet. No periodic return, repeated hidden stream, physical cap,
First228 realization, coordinate-margin theorem, or converse is asserted.

## Imported audit

`StationaryClockCoreImportedAudit.lean` imports the new module, restates both
complete expected theorem types as explicit `example` declarations,
和 prints axioms for both fully qualified public endpoints.
It is prepared source only; no audit result is claimed.

Public endpoints:

- `UniformSixRelaxationProbe.StationaryClockCore.finite_three_tail_in_saved_core`
- `UniformSixRelaxationProbe.StationaryClockCore.finite_three_tail_in_saved_core_with_terminal_edge`
