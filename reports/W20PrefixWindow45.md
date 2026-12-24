# Universal W20 exceptional-prefix profiles

Status: Lean-verified for this exact changed-source cohort (37 modules / 105 endpoints); original canonical run passed all mathematical and resource checks; publication-only maintenance passed.

Current sourceccbf3ecf/run51600787017 also passed canonical mathematical verification after statement-preserving proof-module splitting. The actual37-source cohort, including these profile endpoints, passed resource checks; its overall workflow failed only later reference maintenance. [Original receipts, actual outputs 和 saved replay ledger](https://github.com/taco-jpg/p196-algorithm/tree/ea894c51dddef0d651339c0dc5fbcb84a637d9d3/research/checkpoints/494839-w20-temporal-cuts/accepted37) are permanently retained. This receipt does not rerun or alter the historical controls below.

## Mathematical statement

For the unchanged original predicate `W20ScalarT240.capsB width rows = true`, every accepted cap has width at least5. At every actual time `t<240` with `45<=t%80<=53`,

```lean
(rows.getD t []).take (profileWidth (t % 80))
  ∈ profileDomain (t % 80)
```

The literal domains have these sizes:

| Original phase | Retained coefficients | Domain size |
| --- | ---: | ---: |
|45|4|106|
|46|4|66|
|47|4|51|
|48|4|77|
|49|3|33|
|50|3|58|
|51|3|20|
|52|3|38|
|53|2|19|

There are27 distinct actual rows:45..53,125..133,205..213. Their coefficient words 和 omitted-suffix carries remain independently actual. Only the known exterior clock data are transported by80; no equality of cap rows80 apart is asserted.

The21 allowed initial triples are a projection of domain45. The full profile reuses the SAME nine-domain backward proof, exposing its intermediate conclusions. All eight previously saved triple-trace representatives are impossible at every accepted width; this is an exclusion of those exact representatives, not their head-mask classes.

## Proof dependencies 和 endpoints

`PrefixTransport.lean` transports the exact partial-edge port data by80/160. `PrefixWindow45.lean` proves the eight backward-domain steps using the original `partialEdgeB`, retains the bounded terminal row, 和 derives the initial21 triples. The five large checks have a statement-preserving partition into95 literal-coefficient subchecks; each checks722 valuations. No finite case or hypothesis is omitted.

`PrefixWindowCaps.lean` extracts actual partial edges from the original accepted cap, with the actual suffix carry at each time, 和 composes the existing head facts. Its `OffsetProfile` packages all nine original domains; `caps_phase_window` provides the actual-time formulation.

`WidthFour.lean` combines the existing inner third domain with an actual exterior head to reject width3. `WidthFive.lean` combines the original phase45 second-coordinate restriction5/7 with the existing phase9 inner third domain to reject width4. `PrefixWindowNoWidth`, `PrefixWindowProfileNoWidth` 和 `SavedPrefixNoWidth` discharge the corresponding width premises using those endpoints.

Principal declarations:
- `W20ScalarT240.PrefixWindow45.backward45` through `backward52`, `terminal53`, `initial_triple`.
- `W20ScalarT240.PrefixWindow45.caps_phase45_prefix_of_caps`, `caps_phase45_triples_of_caps`.
- `W20ScalarT240.PrefixWindow45.OffsetProfile.at_phase`, `caps_offset_profile_of_caps`, `caps_phase_window_of_caps`.
- `W20ScalarT240.caps_width_four`, `caps_width_five`.
- `W20ScalarT240.ExceptionalPrefix.caps_saved_trace_impossible_of_caps`.

## Exact computational application controls

These are snapshot-specific computational measurements, separate from the universal theorem 和 from the correctness of a SAT serializer.

The21-triple constraint removes45 values from each original354 frozen snapshot. Using all106 domain45 four-prefixes adds zero further removals on those same snapshots. Keeping the entire27-table profile removes153 values in48variables,108 more than the triple-only fixed point:96X,33U,24V. Direct table filtering removes93X; unchanged physical propagation removes60more; the next pass is stationary. Both snapshots remain consistent with no new singleton. An independent replay matched all108 table records across the two passes/two snapshots, every intermediate/final28096-entry array 和 every saved delta. All57 guarded files 和 the whole103-node cursor remained unchanged.

A separate completed current-input control binds owner checkpoint06d4cba1 和 model SHA256 `f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58`. The current paired root195286->195133 和 saved cursor184057->183904 each lose the same153 values. These new inputs are distinct from the original354 snapshots. The retained34 completed-prefix blockers are covered by the model hash but are not propagated by this GAC measurement. The original/pair propagator is unchanged, 和 the whole52425-node/47464-contradiction/20-frame cursor is unchanged, including its unselected next value6.

The current control actually executed in functions.exec V8 in11.775s after the workspace went offline. It retains all13 source/blob bindings, portable Node reproducer, exact read-only V8 adapter 和20 result files. The optional Node replay is saved but has not been executed. Its complete remote checkpoint is [2d5dbe450d2b69b80eaf2a1e4dd4a598e11b4e4f](https://github.com/taco-jpg/p196-algorithm/tree/2d5dbe450d2b69b80eaf2a1e4dd4a598e11b4e4f/research/checkpoints/494839-current-profile-control).

No control runs a solver/DFS, selects a new branch, changes the original producer or accesses native learned clauses. Necessity of the literal profile tables is conditional on this source package's successful Lean gate.

## Verification 和 recovery

The earlier unpartitioned finite source fdccc703 hit a recorded memory limit; the source was repaired by partitioning only the proof reduction. The original statement/table bytes 和 all public theorem statements are retained. Prior runner shutdowns, exact diagnostics, independent partition review, actual controls 和 source snapshots remain under:
- [original window45 和 assembly](https://github.com/taco-jpg/p196-algorithm/tree/c6e4d493b49dbc8f02ab025ea6f0cbed79ab8b69/research/checkpoints/494839-w20-window45_and_assembly) 和 [original window45 control](https://github.com/taco-jpg/p196-algorithm/tree/c6e4d493b49dbc8f02ab025ea6f0cbed79ab8b69/research/checkpoints/494839-w20-window45_control);
- [original window45 refinement](https://github.com/taco-jpg/p196-algorithm/tree/c6e4d493b49dbc8f02ab025ea6f0cbed79ab8b69/research/checkpoints/494839-w20-window45_refinement);
- [original prefix-profile checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/c6e4d493b49dbc8f02ab025ea6f0cbed79ab8b69/research/checkpoints/494839-w20-prefix-profile).

The full follow-on source, frozen-control independent audit 和 pending gate were checkpointed at c6e4d493 before verification. New mathematical files in that checkpoint have the .lean.txt suffix; the verified source tree was not broken.

The canonical gate compiles each selected module, replays it using the official lean4checker, audits every registered endpoint, exports the finite tables directly from Lean, 和 regenerates/checks research catalogs 和 references. The assembly's already verified ScalarPairing source is reused unchanged. These profiles neither construct an accepted cap nor exclude all caps, either exceptional head choice, or the original196 orbit.

## Stronger retained forward profile

The separate W20PrefixWindowForward group formalizes the previously saved forward domains. Initial finite source3c80d653 is reused byte-identically from the accepted c479ac69 gate. caps_window_partial_edge exposes the unchanged private actual-prefix theorem.

<!-- accepted37-publication-start -->

## Accepted mathematical evidence and publication recovery

Original source ccbf3ecfc80499ac180441c4b80ec8a8f921669d passed all37 selected builds,35 fresh official kernel replays,2 exact-key reuses, and105 endpoint axiom audits. Every observed axiom was allowed. The cumulative compile-plus-replay limit was met for each new object; the largest recorded total was640.578810531 seconds. The original Actions run51600787017 remains recorded as failed because its later repository-reference maintenance step failed. No proof is rerun by this publication recovery.

[Original canonical receipt](research/W20DownstreamIntegration/verification.json) · [Original resource receipt](research/W20DownstreamIntegration/resource-monitor.json) · [Publication recovery](research/W20DownstreamPublication/publication.json)

The lower-level Terminal53 profile/discharge APIs retain their stated premises; the accepted Terminal53Caps endpoints use the separately accepted original-cap boundary theorem. No cap witness or P196 decision is asserted by this cohort.

<!-- accepted37-publication-end -->
