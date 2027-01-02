# Strict palindrome-quotient cellular-automaton preimages

This guide separates the original paper arguments and finite programs by their actual mathematical assumptions. The preserved twelve-file source group comes from the frozen interval `d044830bb7f2f13ccb4d6e7464d893defe43b9ec` through `c5618937904040b9c93fa60519789bd2e1f90ee3`; the two explicitly cited quotient papers are additional immutable reference bodies, not invented interval versions.

## Strict palindrome-quotient CA preimages

The source gives a strict local palindrome trailing-zero adapter. Its preimage computation reports two completed rounds and a third round stopped at the fixed cap of 30,000 states; this is UNKNOWN, not EMPTY. The separate arithmetic check of 5,000 samples is finite. A stable accepted finite palindrome and all-time closure remain missing.

Source review classification: `CONDITIONAL_ADAPTER_WITH_CAPPED_SEARCH_UNKNOWN`. This is a source qualification, not a current Lean or kernel result.

## Exact current reading paths

| Original paper or program | Qualified scope |
| --- | --- |
| [strict-pal-coalescent-ca-preimage--774a4b4d2c72.js](reproduction/strict-pal-coalescent-ca-preimage--774a4b4d2c72.js) | The source gives a strict local palindrome trailing-zero adapter. Its preimage computation reports two completed rounds and a third round stopped at the fixed cap of 30,000 states; this is UNKNOWN, not EMPTY. The separate arithmetic check of 5,000 samples is finite. A stable accepted finite palindrome and all-time closure remain missing. |
| [strict-pal-coalescent-ca-preimage--db455d03688f.md](reports/strict-pal-coalescent-ca-preimage--db455d03688f.md) | The source gives a strict local palindrome trailing-zero adapter. Its preimage computation reports two completed rounds and a third round stopped at the fixed cap of 30,000 states; this is UNKNOWN, not EMPTY. The separate arithmetic check of 5,000 samples is finite. A stable accepted finite palindrome and all-time closure remain missing. |

The [complete original provenance](../../../../../docs/audit/subject-preservation/original-d044-c561/nonlocal-carry/PROVENANCE.json) retains original authors, paths, commit metadata and version lifetimes for the twelve interval bodies. The separately cited quotient papers retain their whole Git identities and exact citation offsets; their original filenames, commit occurrences and authorship were not established by this placement. No source interior was rewritten.

## Prepared reproduction commands

Run these paths from the repository root with a Node.js runtime supporting the source's BigInt and string/array methods. Each program is standalone, uses its literal embedded data, and writes to standard output. The source and syntax were checked without executing its mathematical computation.

### strict-pal-coalescent-ca-preimage--774a4b4d2c72.js

Syntax-only command:

```sh
node --check research/dynamics/common-futures/palindrome-quotients/strict-ca-preimages/reproduction/strict-pal-coalescent-ca-preimage--774a4b4d2c72.js
```

Original computation, prepared but not run by this migration:

```sh
node research/dynamics/common-futures/palindrome-quotients/strict-ca-preimages/reproduction/strict-pal-coalescent-ca-preimage--774a4b4d2c72.js
```

The original `CAP=30000` and `MAXITER=24` remain byte-literal. Its recorded third-round cap outcome is **UNKNOWN**, not EMPTY. A capped or stable finite computation alone does not supply an accepted finite palindrome or all-time closure. The separate 5,000-sample arithmetic check remains finite.

The [exact reference and command bindings](../../../../../docs/audit/subject-preservation/original-d044-c561/nonlocal-carry/REFERENCES.json) distinguish an entry path and source-only dependency check from a successful runtime result. The [established detached-snapshot convention](../../../../../docs/reproduction/ARCHIVED_RESEARCH.md) remains available for original-source reproduction. Current open obligations belong to [the authoritative backlog](../../../../../docs/OPEN_PROBLEMS.md).

## Related subjects

- [Nonlocal carry invariants and restricted endpoint alphabets](../../../../digit-carry/nonlocal-carry-invariants/README.md)
- [Two-step trailing-zero rank restoration](../../../finite-return/trailing-zero-rank-restoration/README.md)
- [Period-four interior after sixteen steps](../../../finite-return/period-four-sixteen-step/README.md)
- [Stationary sign tapes under adaptive growth calendars](../../../../digit-carry/growth-calendars/stationary-sign-tapes/README.md)
- [Common-futures archive guide](../../README.md)

This placement adds no active Lean module, registry declaration or native acceptance. It does not turn finite return into recurrence, a particular palette obstruction into a general impossibility claim, or an UNKNOWN search outcome into a theorem.
