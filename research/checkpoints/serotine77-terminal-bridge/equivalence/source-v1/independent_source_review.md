# StationaryTripleTailEquivalence: independent source review

Status: **SOURCE_REVIEW_PASS; COMPILATION_PENDING**. The source 和 imported audit preserve both original endpoint statements. This review asserts no compiled acceptance or observed axiom sets.

## Reviewed files

| File | Bytes | SHA256 |
|---|---:|---|
| `StationaryTripleTailEquivalence.lean.txt` | 3810 | `bc440631b00f00e2687100cb3fa3e6d6aab7c11f415b85be026fa8a4e50171d0` |
| `AuditStationaryTripleTailEquivalence.lean` | 1022 | `8e1d32670d366c85ebc73148af3fd6938fd2f2912a53ed24140f39d7bc5ffd6f` |

The audit imports exactly `P196.UniformSixRelaxationProbe.StationaryTripleTailEquivalence`. Its two complete explicit-type examples 和 two fully qualified axiom queries cover `step_iff_three_tail_step` 和 `reference_step_iff_three_tail_step` in `UniformSixRelaxationProbe.StationaryTripleTailEquivalence`.

## Original definition bindings

Original `ThreeTailStep` 和 `TwoTailStep` bytes were read from the accepted run archive `terminal_bridge/ci_artifacts/serotine77_tailbridge_run51659850136.zip`.

| Original source | SHA256 |
|---|---|
| `P196.UniformCapLeftTailDynamics.TripleCountermodel` | `d06cc50aae9558a72ba2410edd14f9420a8a847621cea3c3e14ba04411856630` |
| `P196.UniformLeftTailTemporal.Countermodel` | `424b0cb421e93073f37d6faef0784e68cc8154abc6d85fdf934a2e56fcbab332` |
| `P196.UniformSixRelaxationProbe.StationaryTripleCycle` | `cef26be5d5ddd9430bff5b48c74fa9695f33dceb5589ea63e0f2cadc769a8240` |

The reverse implication reuses accepted `StationaryTripleTailBridge.valid_and_updates_of_three_tail_step`, source `66e4f59b30e40852371efd29f968c4770820e333c85497d49fa56a913138cf85`, published at checkpoint `cbb39311a58e78b85661da1eb712000760547fdf`.

## Exact converse correspondence

Set `u = uniform p.val`, `H = decide (p.val % 2 = 0)`, 和 `k = (s.v + s.inlet) / 10`. Source `Valid p s` supplies the original bounds on `s.w`, `s.z`, `s.x`, `s.v`, 和 `s.inlet`. Target `Valid (next p) r` supplies the required bounds on `r.w`, `r.z`, 和 `r.x`. From `s.v <= 18` 和 `s.inlet <= 1`, the original bound `k <= 1` follows. The finite reference clock supplies `u <= 18`.

The constructor order agrees exactly with the original nested `ThreeTailStep`/`TwoTailStep` conjunctions. The original two-tail boundary follows from the source boundary, reversed after the exact clock recurrence. The stationary `x` implication introduces the tautological equality `false = false`. Expanding the original low/high carry definitions 和 splitting on the same parity proposition yields the exact `x`, `z`, 和 `w` update equations from `nextX`, `nextZ`, 和 `nextW`.

The same source `s`, target `r`, supplied fourth value 和 inlet remain throughout. Target validity remains the full predicate on that exact target row. No coordinate is replaced or existentially resupplied; no physical-realization or row-stream-periodicity assumption is introduced.

## Phase/API review

The private `phase_clock_bounds` calculation uses the original six values `[2, 4, 8, 16, 14, 10]`, including the wrap from 10 to 2. The accepted normalization helper is private; the local calculation also supplies the upper bound required by `TwoTailStep`. It receives no separate mathematical credit.

The absolute-time endpoint retains `decide (t % 2 = 0)`, `uniform t`, 和 `Valid (phase (t + 1)) r`. Its local parity 和 clock proofs match the accepted bridge's private implementations. The public accepted successor lemma rewrites `phase (t + 1)` to `next (phase t)`, matching the generic equivalence.

Reducible definitions expose the conjunctions used by `rcases` 和 `refine`. Target projections `.1`, `.2.1`, 和 `.2.2.1` supply the required `w`, `z`, 和 `x` bounds. The finite `decide +kernel` idiom matches accepted source. No concrete elaboration mismatch was identified by inspection. Independent narrow phase/API review by `/root/bridge_review/fourth_audit_review` agreed.

The audit remains **PREPARED_UNCOMPILED**. Strict compilation, official same-object replay, 和 imported type/axiom checks remain pending. Reviewer compiler calls, checker calls, 和 remote writes: **0**.
