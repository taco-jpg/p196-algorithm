# Two-step trailing-zero rank restoration

This guide separates the original paper arguments and finite programs by their actual mathematical assumptions. The preserved twelve-file source group comes from the frozen interval `d044830bb7f2f13ccb4d6e7464d893defe43b9ec` through `c5618937904040b9c93fa60519789bd2e1f90ee3`; the two explicitly cited quotient papers are additional immutable reference bodies, not invented interval versions.

## Two-step trailing-zero rank restoration

The paper classifies restoration of rank at least k for the stated literal source architecture after exactly two steps. Its restored leading digit prevents immediate literal reuse of the same source caps. The program checks p=1,2,3, all two-digit X and selected three/four-digit X; it does not prove all parameters or all-time renewal.

Source review classification: `PAPER_CLASSIFICATION_WITH_FINITE_PARAMETER_CHECKER`. This is a source qualification, not a current Lean or kernel result.

## Exact current reading paths

| Original paper or program | Qualified scope |
| --- | --- |
| [two-clock-trailing-zero-rank-selector--026ec7bb09c6.js](reproduction/two-clock-trailing-zero-rank-selector--026ec7bb09c6.js) | The paper classifies restoration of rank at least k for the stated literal source architecture after exactly two steps. Its restored leading digit prevents immediate literal reuse of the same source caps. The program checks p=1,2,3, all two-digit X and selected three/four-digit X; it does not prove all parameters or all-time renewal. |
| [two-clock-trailing-zero-rank-selector--a3c49f77e6e5.md](reports/two-clock-trailing-zero-rank-selector--a3c49f77e6e5.md) | The paper classifies restoration of rank at least k for the stated literal source architecture after exactly two steps. Its restored leading digit prevents immediate literal reuse of the same source caps. The program checks p=1,2,3, all two-digit X and selected three/four-digit X; it does not prove all parameters or all-time renewal. |

The [complete original provenance](../../../../docs/audit/subject-preservation/original-d044-c561/nonlocal-carry/PROVENANCE.json) retains original authors, paths, commit metadata and version lifetimes for the twelve interval bodies. The separately cited quotient papers retain their whole Git identities and exact citation offsets; their original filenames, commit occurrences and authorship were not established by this placement. No source interior was rewritten.

## Prepared reproduction commands

Run these paths from the repository root with a Node.js runtime supporting the source's BigInt and string/array methods. Each program is standalone, uses its literal embedded data, and writes to standard output. The source and syntax were checked without executing its mathematical computation.

### two-clock-trailing-zero-rank-selector--026ec7bb09c6.js

Syntax-only command:

```sh
node --check research/dynamics/finite-return/trailing-zero-rank-restoration/reproduction/two-clock-trailing-zero-rank-selector--026ec7bb09c6.js
```

Original computation, prepared but not run by this migration:

```sh
node research/dynamics/finite-return/trailing-zero-rank-restoration/reproduction/two-clock-trailing-zero-rank-selector--026ec7bb09c6.js
```

The [exact reference and command bindings](../../../../docs/audit/subject-preservation/original-d044-c561/nonlocal-carry/REFERENCES.json) distinguish an entry path and source-only dependency check from a successful runtime result. The [established detached-snapshot convention](../../../../docs/reproduction/ARCHIVED_RESEARCH.md) remains available for original-source reproduction. Current open obligations belong to [the authoritative backlog](../../../../docs/OPEN_PROBLEMS.md).

## Related subjects

- [Nonlocal carry invariants and restricted endpoint alphabets](../../../digit-carry/nonlocal-carry-invariants/README.md)
- [Period-four interior after sixteen steps](../period-four-sixteen-step/README.md)
- [Stationary sign tapes under adaptive growth calendars](../../../digit-carry/growth-calendars/stationary-sign-tapes/README.md)
- [Strict palindrome-quotient cellular-automaton preimages](../../common-futures/palindrome-quotients/strict-ca-preimages/README.md)

This placement adds no active Lean module, registry declaration or native acceptance. It does not turn finite return into recurrence, a particular palette obstruction into a general impossibility claim, or an UNKNOWN search outcome into a theorem.
