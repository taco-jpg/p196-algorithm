# Remaining010a full-word ordinary control

## Statement and verification status

A new ordinary seed7429840000 realizes the earlier010a head sequence
(7,4)→(14,8)→(5,13)→(11,7), then the same100 head sequence
(11,7)→(2,9)→(5,9)→(11,9), followed by1000 and first palindrome at time10.
All eleven ordinary integers are divisible by11 and nonzero modulo3.
The seed is positive and different from196.

Exact integer, digit, pair, carry and palindrome data have been checked in V8.
The complete Lean source and expanded two-type audit are included, with no
sorry, admit, custom axiom, native_decide or unsafe declaration. No new Lean,
official checker or axiom audit process has been executed. The module and
both public endpoints remain SOURCE_ONLY_UNCOMPILED; no accepted theorem is
claimed until the separately controlled native gate actually passes.

## Exact same-row trajectory

All rows in this table are successive ordinary decimal reverse-add states.
The clock column is the actual final recursive carry for that row. The listed
three coefficients are the first three values of the same row's columnSum.
Every row has residue0 modulo11.

| time | integer | width | outgoing carry | first three coefficients | modulo3 | palindrome |
|---|---|---|---|---|---|---|
| 0 | 7429840000 | 10 | 0 | (7, 4, 2) | 1 | no |
| 1 | 7430329247 | 10 | 1 | (14, 8, 5) | 2 | no |
| 2 | 14859559594 | 11 | 0 | (5, 13, 13) | 1 | no |
| 3 | 64455155435 | 11 | 1 | (11, 7, 8) | 2 | no |
| 4 | 117910310881 | 12 | 0 | (2, 9, 15) | 1 | no |
| 5 | 305923330592 | 12 | 0 | (5, 9, 10) | 2 | no |
| 6 | 600956660095 | 12 | 1 | (11, 9, 0) | 1 | no |
| 7 | 1191023319101 | 13 | 0 | (2, 1, 10) | 2 | no |
| 8 | 2210156521012 | 13 | 0 | (4, 3, 1) | 1 | no |
| 9 | 4311413031134 | 13 | 0 | (8, 6, 2) | 2 | no |
| 10 | 8622716172268 | 13 | — | (16, 12, 4) | 1 | yes |

The initial folded word is[7,4,2,9,12,12,9,2,4,7]. The initial decimal digits,
little-endian, are[0,0,0,0,4,8,9,2,4,7]. Ordinary reversal ignores the leading
zeros of the reversed number; the first genuine step is therefore
7429840000+489247=7430329247.

The public control theorem retains all eleven exact integer values, all eleven
canonical widths, the same digit functions d and widths W throughout,
all ten actual recursive carry values0101001000, all seven outer/second
coefficient pairs, all eleven divisibility/nonzero3 statements, final
Palindrome(orbit7429840000 10), and nonpalindromicity for every earlier time.
It also explicitly retains columnSum(d3)(W3)2=8 and
columnSum(d6)(W6)2=0. These columns are within their genuine widths11 and12.

## Discovery without duplicating earlier enumeration

The original producer at5d6a7d032fb2cede28119040055ecda34dbcc731 already
exhaustively visited010a widths4 through9. Its recorded profile counts were
1,10,19,190,361,3610 respectively. Width9 had8 first-palindrome10 folded
profiles after the required clocks and head checks, but no divisible11 seed
realization. Those existing outcomes are reused; this run did not rescan them.

The original search stopped during000 width10 after finding its third total
witness, before visiting010a width10. The separate case-specific producer
retains the original carry evolution and mod11 digit-pair constructor, changes
only the branch and lower width bound, and stops after its first new witness.
It visited906 width10 folded profiles,604 nonzero3 profiles,2 profiles through
the required six-step head/clock prefix, and1 first-palindrome10 profile. That
profile has a divisible11 realization, yielding7429840000. Widths11 and12
were configured but never reached. There is no finite-search nonexistence
claim.

The producer first evolves symmetric column sums with the exact decimal carry
recurrence. The digit-pair constructor maintains actual alternating residues
modulo11 while enforcing digit0..9 and a positive leading digit. Every
constructed integer transition is independently checked with BigInt decimal
reversal. The source checker separately reads the literal Lean rows and
verifies their ordinary integers, canonical digits, physical emissions,
carry clock, paired heads and first-hit time.

## Lean proof construction

Module:P196.Actual196NongrowthAdjacency.OuterElevenNineHundred010aControl

Public endpoints:

- prior010a_then100_control.
- prior010a_all_time_mod99_shadow.

The finite certificate uses kernel decide on the closed eleven-state orbit,
canonical head/value bounds, Fin13 digit bounds, exact width list, actual
carry list, modular rows, paired heads, two third-column identities and
palindrome/nonpalindrome rows. A single Canonical proof then transports each
closed row through its exact orbit equality; all public fields share the
same digits and width functions. The seed is rewritten explicitly in the
public specialization to avoid expensive literal unification.

No generic necessity theorem is reproved. The source imports only accepted
PrefixObstruction and TemporalResidues, whose transitive project import is
accepted LychrelDigitSums. It imports neither the pending generic117 matrix
nor the separate control4 source. Exact accepted source/object/trace identities
are recorded in DEPENDENCIES.json.

## All-time modulo99 shadow

The second endpoint states exactly:

forall t:Nat, orbit7429840000 t %99 = orbit196(t+6)%99.

The fixed original196 anchor is orbit1966=94039. Both7429840000 and94039
are divisible by11 and have residue88 modulo99. The accepted theorem
Agent423.TemporalResidues.orbit_mod99_pow_of_dvd11 gives each orbit's
residue as(2^t*n)%99. Nat.mul_mod transports the equal initial residues, and
the accepted LychrelCertificates.orbit_add shifts the94039 orbit into the
original196 orbit. There is no new induction, Chinese-remainder lemma or
reproof of TemporalResidues.

This is residue equality for every time, not equality of integer orbits.
The seed's inequality with196 is asserted; membership elsewhere in the
original196 trajectory is neither assumed nor concluded.

## Significance and boundary

Together with the separate8038 controls for000 and010b, this computational
control realizes every alternative of the three-arm117 matrix before the
residual119/prior100/future1000 pattern. Each has the requested modular
conditions and an all-time modulo99 phase shadow. Thus these local ancestry,
clock and residue conditions alone cannot yield a general exclusion of
ordinary seeds with a later palindrome. The explicit119 third coefficient0
also shows that this full-word control is not restricted to coefficient9.

This does not decide the original196 conjecture. It does not satisfy or
replace the global requirement of being on the integer196 orbit, and it
does not establish a first-palindrome bound for196. Parent95 owns the
original196 research and any source review/native integration.

## Saved evidence and scope

The immediate arithmetic checkpoint is
fd416a4a5369c8b3768d61dcd34937911f128824, parent8038.
The original fixedcontrol4 native packet is separately preserved at
e0862ac2c36af79b595fbd7cb0dbde4b107952c9 and remains unchanged.
This new module is excluded from that packet.

source_arithmetic_check.js and its actual result record127
successful source/arithmetic checks. The imported audit expands both full
public types and issues exactly two axiom queries. No active source, registry,
workflow, ref or main change was made. Native acceptance and actual observed
axioms remain pending, with no unverified dependency substituted.
