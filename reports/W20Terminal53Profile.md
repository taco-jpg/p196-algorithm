# Conditional Terminal53 backward profile

Status: Lean-verified for this exact changed-source cohort (37 modules / 105 endpoints); original canonical run passed all mathematical and resource checks; publication-only maintenance passed.

## Explicit boundary 和 exact scope

This group contains **2 modules / 4 public endpoints**, in namespace
`W20ScalarT240.PrefixWindow45.Terminal53`. The canonical files are
`lean/P196/W20ScalarT240/Terminal53Finite.lean` 和
`lean/P196/W20ScalarT240/Terminal53Profile.lean`.

The actual-cap endpoints retain three hypotheses: the original
`capsB width rows = true`; an independent offset
`b = 0 ∨ b = 80 ∨ b = 160`; 和 the explicit terminal condition

`(rows.getD (b+53) []).take 2 ∈ [[12,10],[12,14]]`.

This group does not derive that terminal condition from capsB. An
unconditional application requires a separate actual-cap boundary theorem.

## Finite predecessor certificate

`terminal_previous` states that a retained tuple `(Q,c,Z)` whose target
belongs to `terminalDomain(s+1)` has its same source in
`terminalDomain s`, for45≤s≤52. The proof checks the original retained
tables, preserving the source, carry, 和 target in one tuple.

`terminal_domain_counts` records the nine literal domain lengths, in
phase order45 through53:

`[97,58,22,31,8,8,7,7,2]`.

These are certificate-domain counts. They do not count actual full caps or
establish existence of any source trajectory.

## Actual backward induction

`caps_offset_terminal_profile` proves membership of every actual observed
prefix at phases45..53 in its corresponding terminal domain. The invariant
uses the original row `b+(53-n)`, with0≤n≤8. The base case is exactly the
given terminal two-prefix.

For the predecessor step, the existing `caps_retained_edge_mem` supplies
the same actual source, its actual
`JointChargeSupport.highCarry`, 和 the actual cropped successor.
The imported finite predecessor theorem then applies directly. The local
width identity is checked only at the eight existing clock phases:
`profileWidth(s+1)=profileWidth(s)-advance(s)`.
Moving48 uses four source coefficients 和 three target coefficients;
moving52 uses three source coefficients 和 two target coefficients.

All offsets remain independent. Only known phase tables are reused;
the proof does not identify rows or carries across the three80-step laps.

## Odd third coefficient at phase51

`caps_phase51_third_odd_of_terminal` concludes

`(rows.getD (b+51) []).getD 2 0 % 2 = 1`.

It projects the same actual profile through the seven phase51 tuples:
`[6,4,3]`, `[6,4,5]`, `[6,4,7]`, `[6,8,11]`,
`[6,8,13]`, `[6,8,15]`, 和 `[6,8,17]`.
The standard take/getD identity transfers parity to the actual row.
The terminal hypothesis remains explicit.

## Accounting 和 limits

The finite module has eight predecessor checks over existing retained
tables 和 one literal count check. The actual-profile module adds eight
trivial clock identities 和 one seven-row parity check. It adds no
transition enumeration, solver query, producer change, or mask premise.

The four endpoints comprise two finite interfaces 和 two conditional
actual-row consequences. This group supplies no accepted cap witness,
complete construction exclusion, or decision of P196.

<!-- accepted37-publication-start -->

## Accepted mathematical evidence and publication recovery

Original source ccbf3ecfc80499ac180441c4b80ec8a8f921669d passed all37 selected builds,35 fresh official kernel replays,2 exact-key reuses, and105 endpoint axiom audits. Every observed axiom was allowed. The cumulative compile-plus-replay limit was met for each new object; the largest recorded total was640.578810531 seconds. The original Actions run51600787017 remains recorded as failed because its later repository-reference maintenance step failed. No proof is rerun by this publication recovery.

[Original canonical receipt](research/W20DownstreamIntegration/verification.json) · [Original resource receipt](research/W20DownstreamIntegration/resource-monitor.json) · [Publication recovery](research/W20DownstreamPublication/publication.json)

The lower-level Terminal53 profile/discharge APIs retain their stated premises; the accepted Terminal53Caps endpoints use the separately accepted original-cap boundary theorem. No cap witness or P196 decision is asserted by this cohort.

<!-- accepted37-publication-end -->
