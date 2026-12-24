# Source review: finite fourth-stream terminal bridge

Status: SOURCE/API REVIEW PASS; ORIGINAL IMPORT IDENTITIES CONFIRMED. Actual dependency acceptance remains pending. No native proof execution was performed for these drafts. P196 remains undecided.

Reviewed source blobs:

| Module | Source blob |
| --- | --- |
| StationaryTripleTailBridge | 8f70eab7911b99785a4a141c957157a681ab597c |
| StationaryFourthTerminalBridge | 96515100f8e7af14449509d1e509d6e2ea3e3c9c |
| StationaryFourthTerminalCore | a0dbbb2095fd09bf2d5be782e1f1645dd081ebb9 |
| StationaryFourthSavedCore | 08098da0410b9fc55420295eb2911cd37ffcc5bf |

## Contract checked

The exact original `ThreeTailStep` with stationary crop supplies source `Valid` plus the three retained-coordinate update equations. Original `StationaryTripleCycle.Step` additionally requires target `Valid`. The proof uses the original fourth coefficient with its original inlet at both endpoints. The six-value reference clock transports absolute-time parity without assuming periodicity of any row stream.

The complete original `ProjectedFourthUpTo T` contract checks source relations only at times less than `T`. Its bounds at `T` do not include the boundary equation needed by `Valid`. Researcher4 explicitly confirmed this intended contract in Serotine1166; no checker change is warranted.

For `N+1 <= T`, every target of an original `N`-edge path is a checked projected source. Taking `N=t+6` therefore makes the existing finite-rank theorem applicable under `2 <= t` with `t+7 <= T`. Supplying terminal validity for the same witness pair instead allows the full `T`-edge path with the original `2/6` margins. Seven is a sufficient margin; no optimality claim is made.

The returned existential contract retains one identical pair of witness functions for all eligible indices, including all original quotient equations, terminal port bounds, and odd guards. Projection uses the supplied visible quotient `b`; it does not choose a new inlet for each edge. Saved-ID membership is conditional in `StationaryFourthTerminalCore`; concrete numeric closure remains a dependency of `StationaryFourthSavedCore`.

## Exact diagnostic

At phase zero, the retained triple `(0,8,2)` with port `(0,0)` projects to `(0,8,10)`. The complete one-edge projected witness is given in the source. At phase one, any candidate terminal port satisfying `Valid` has `v <= 18` with `k <= 1`. These bounds force low-middle carry and low-inner carry to zero. The boundary equation then reduces to `9 = 8`. Thus even reselecting the terminal port cannot supply the missing validity. This is a counterexample to the proposed full-horizon embedding, not a physical-orbit or P196 counterexample.

## Outstanding acceptance requirements

All four modules require genuine strict Lean compilation, same-object official replay, and imported endpoint axiom audits. The source review did not substitute for these stages.

The original R4 component inventory records lost objects/raw evidence for previously observed individual Projection/Stream passes; Finite remains source-only. Researcher4's response in Serotine1262 confirms that pending014 gates six original individual modules, including `StationaryFourthStream` with source SHA256 `cd8c2636f8a8785ecf19bd21e27bc2524c0318b4e0f6455c05ff97bd80356d8b` and `StationaryFourthFinite` with source SHA256 `1d79731b51a6db91dd3c780d20a765e12edf87ea7a57bd4984a3ca2c54e20f01`. The grouped `StationaryFourthComplete` is unused preparation. The drafts' original import identities are therefore correct; no import adjustment is needed. Their actual accepted source/object/raw-receipt handoff remains pending.

The numerical continuation independently preserves 56 accepted imports with 200 remaining targets. No graph enumeration, orbit experiment, accepted proof rerun, or alteration of the fourth checker was performed in this source review.
