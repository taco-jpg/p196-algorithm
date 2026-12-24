# Three native units from actual phase49 low carries

Status: Lean-verified for this exact changed-source cohort (37 modules / 105 endpoints); original canonical run passed all mathematical and resource checks; publication-only maintenance passed.

## Mathematical statement

Under the original `capsB 23 rows = true`, the already accepted theorem gives actual lowCarry3=0 at rows49,129,209. The new consumer keeps two semantic agreements explicit: `SavedFiveCarry.LowAssignmentAgrees` binds actual rows to original CSP values, 和 `LowCarryUnits.OriginalBitAssignmentAgrees` binds the three retained one-bit variables to those CSP values.

The retained source maps CSP17739/19659/21579 to positive native variables64595/66155/67713. Consequently the three bits are false 和 the three negative unit clauses are satisfied.

## Source 和 verification

Module: `P196.W20ScalarT240.LowCarryUnits`.

Endpoints: `W20ScalarT240.LowCarryUnits.caps_unit_bits_false` 和 `W20ScalarT240.LowCarryUnits.caps_unit_payloadB`.

Source SHA256:595e14818fa513415a42e84f9a0957572de3358e3715ef1ac322c5bd4bbd4632. Independent source-review blob:e78c7e9bd404f626e6ec36a4f2f3125ac3b83092.

The original cap theorem is accepted source206313a85d4767fc65b4a8ffddc606aaa9f228fc, receipt9d3abb0ab89f5ca88b57d07e4562769aa259aaaf. The exact optional payload, model/mapping/CNF digests, allocator evidence 和 recovery sources are under [the original low-carry checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/aa25782745dc8243b3c23b19de1dfa1e7e3c3030/research/checkpoints/494839-lowcarry-units), remotely saved ataa25782745dc8243b3c23b19de1dfa1e7e3c3030.

## Scope

The42-byte payload contains exactly three negative units with original variable bound306606. It is inactive optional input for a later constructor epoch. The current Generation3/Fourth1240 input is unchanged.

The explicit agreement premises are essential. This module does not prove the full serializer, any native solver outcome, cap existence, or P196.

<!-- accepted37-publication-start -->

## Accepted mathematical evidence and publication recovery

Original source ccbf3ecfc80499ac180441c4b80ec8a8f921669d passed all37 selected builds,35 fresh official kernel replays,2 exact-key reuses, and105 endpoint axiom audits. Every observed axiom was allowed. The cumulative compile-plus-replay limit was met for each new object; the largest recorded total was640.578810531 seconds. The original Actions run51600787017 remains recorded as failed because its later repository-reference maintenance step failed. No proof is rerun by this publication recovery.

[Original canonical receipt](research/W20DownstreamIntegration/verification.json) · [Original resource receipt](research/W20DownstreamIntegration/resource-monitor.json) · [Publication recovery](research/W20DownstreamPublication/publication.json)

The lower-level Terminal53 profile/discharge APIs retain their stated premises; the accepted Terminal53Caps endpoints use the separately accepted original-cap boundary theorem. No cap witness or P196 decision is asserted by this cohort.

<!-- accepted37-publication-end -->
