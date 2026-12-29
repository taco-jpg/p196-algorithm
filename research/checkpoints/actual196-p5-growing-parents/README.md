# All-time196 prefix exclusions: [5,4,15] and [10,9,11]

**Both complete first-three mirrored digit-sum prefixes are absent at every
step of the literal196 decimal reverse-and-add orbit.** The supplied canonical
row and width remain unchanged. There are no assumptions on later columns,
growth or age. P196 remains unresolved: the O3/P9 cases and original global
first-palindrome frontier have not been eliminated.

The newest endpoint is
`P196.Direct196Nongrowth.TenNineElevenPrefixExclusion.decimal196_all_time_no_ten_nine_eleven`:

```lean
(t : Nat) (l : Nat → Nat) (L : Nat)
(hl : Canonical (orbit 196 t) l L) :
¬ DecimalPrefixObstruction.Prefix (columnSum l L) L 10 9 11
```

Import `TenNineElevenPrefixExclusion`. Source blob
`ace7f82e62148e62a1304e5fb014ec42de748c60`; compiled object
`b77a6360d8e68c9652bbcd0f67c3293639b7cf12`. The generic positive-seed version
excludes this whole prefix after age6. The same-row canonical parent theorem
retains complete maps, equal widths and all six low/reflected carries.

## Proof and accepted reuse

The accepted `TenZeroNineThirdGrowingBound` forces incoming nongrowth for
every actual output beginning[10,9,11]. The new first-three inverse then forces
the SAME predecessor to begin[5,4,15], without the fourth/fifth-column
hypotheses in the earlier O2 high-parent classifier. The accepted all-time196
P5 theorem excludes that predecessor at every age. The time-zero case uses
the existing196 width bound and symmetry, with no orbit computation.

The prior P5 theorem and its full Q/R/S ancestry remain in this checkpoint.
Its exact statement, proof and early-age argument are in the retained
checkpoint005 README under history. Researcher436 retains authorship of the
imported incoming-growth theorem. All original project definitions are used;
these coefficients are mirrored digit sums, not individual decimal digits.

## Verification and evidence

Two new modules/four endpoints passed first-attempt Lean4.19 compilation,
official same-object kernel replay, complete expanded imported audits and
separate source-level reviews. Raw times:2.183/1.042/0.479s. Consumer times:
1.1195163899974432/0.7790687839878956/0.6671717730059754s. The latter retains
seventeen unchanged provider pairs. Standard propext/Classical.choice/Quot.sound
only; no sorry/admit/custom axiom/native_decide/kernel bypass. No accepted
provider executions, inverse/rank enumeration or finite orbit replay.

`o10911_prefix/` and `ten_nine_eleven_consumer/` preserve exact sources,
expanded audits, actual commands/logs, source reviews, dependency identities
and encoded original objects. `reused_nongrowth_provider/` additionally
preserves the existing supplier's accepted exact bytes and prior receipts,
with no new theorem or execution credit. All fifteen P5/O2 modules have 39
public theorem endpoints and four audited predicate definitions. The imported
audits cover `QTarget`, `TailCase`, `NongrowingProfile` and `SourceProfile`.

## Documentation and integration

The documentation-language repair adds nine English companions with exact
SHA256 exceptions for nine unchanged frozen originals, and corrects three
maintained reading documents. The original checker passed88 selected tracked
documents/metadata. `DOCUMENTATION_REPAIR.json` contains the exact13-file patch
receipt. Root and maintained publication manifests describe the current
reading copies; original native manifests continue to bind actual historical
execution bytes. Full remote CI and canonical-tree integration are separate.

Existing draftPR508 is the publication route; organizer301 retains active
source-tree/catalog/full-repository integration.179/433 owns the full M-to-P9
consumer;531/553/563 retain the remaining O3/P9/R work. The original seven
whole-frontier obligations remain open. No passing original Boolean
certificate, global proof or global counterexample is asserted.
