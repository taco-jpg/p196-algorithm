# Exact earlier-carry and original196 control packet

Status: frozen source; native compilation, kernel replay, and endpoint audits
have not yet executed. This packet contains exactly two new Foundation-only
modules and eight public endpoints. P196 remains unresolved.

## Mathematical scope

The six endpoints in [OuterElevenEarlierControls.lean.txt](OuterElevenEarlierControls.lean.txt)
retain ten literal reverse-and-add rows, canonical widths, every terminal
carry, the first palindrome at time9, complete U and Q pair words, and
nonzero modulo3/zero modulo11 at every row. The six seeds realize Q(1)=0,2,9
for each additional earlier carry value, with full clocks010001000 and110001000.
They do not assert original196 ancestry.

The two endpoints in [OuterElevenActualZeroControls.lean.txt](OuterElevenActualZeroControls.lean.txt)
retain original196 occurrences with U at time9 and422. Each contains eight
literal rows, canonical widths, all seven carries0001000, Q head(11,0),
four bounded pair coefficients in the final nongrowth source, a
nonpalindromic next row, and every modulo3/modulo11 residue. The U prefixes
are respectively(1,7,11,10) and(1,7,10,5). These statements leave the future
whole-word palindrome premise unresolved.

The original mathematical sources are frozen at
[0073d8a8](https://github.com/taco-jpg/p196-algorithm/commit/0073d8a8a4d9d380f876ddc9c075429a00a49d25)
and [d228e61d](https://github.com/taco-jpg/p196-algorithm/commit/d228e61d1b6d2bf59151ee1d5aea9668d267762a).
Their original computational producers, finite predicates, literal data,
and author reviews remain in those immutable checkpoints.
Active source files and excluded copies here preserve the original bytes.
The [earlier-control audit](ImportedAuditEarlier.lean.txt) and
[original196 audit](ImportedAuditActualZero.lean.txt) repeat all eight full
endpoint types exactly; the source and expanded signatures were compared
before gate construction.

## Verification and evidence

The [finite workflow](../../../.github/workflows/research-r92-outer11-earlier-controls.yml)
reuses the accepted controller at318956a1 and comparison base
793c0c948b04a6ad7ff1bdfd664791996b615c65.
The [configuration](gate-config.json) pins all source and audit bytes,
original Git locations, module names, and registry endpoints.

The controller authenticates the original37 capsule and all66 payload
records, then restores exactly the accepted Foundation's seven genuine
Lake companions. Its original intake receipt and genuine130-byte replay
ledger remain unchanged. No accepted dependency or old control is compiled
or replayed.

The pinned Lean toolchain is4.19.0. The fresh official checker is pinned
to e11f65c651edd58d68ba260015d2bfde5102cd7f with tracked-tree cleanliness
checks before/after building and verification. The two new modules compile
separately, with a20-minute per-file limit and8GiB memory limit. Source
builds must emit no warnings. The unchanged canonical verifier must report
exactly two fresh same-object replays, eight endpoint axiom audits, and
zero incomplete replays. The expanded imported type audits use warnings as
errors and must reproduce the same eight axiom lists. Only propext,
Classical.choice, and Quot.sound are allowed.

Source, object, trace, import, checker, and ledger identities are checked
throughout. Actual outputs and raw failures are retained automatically,
including partial builds. Existing tooling tests and canonical metadata
checks remain enabled. Publication stages actual research_catalog.OUTPUTS
and uses only the named finite branch with a source-head guard.
