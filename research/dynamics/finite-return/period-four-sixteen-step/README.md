# Period-four interior after sixteen steps

This guide separates the original paper arguments and finite programs by their actual mathematical assumptions. The preserved twelve-file source group comes from the frozen interval `d044830bb7f2f13ccb4d6e7464d893defe43b9ec` through `c5618937904040b9c93fa60519789bd2e1f90ee3`; the two explicitly cited quotient papers are additional immutable reference bodies, not invented interval versions.

## Period-four interior after sixteen steps

The program checks m=20 and 21 and corresponding m+2 sources through sixteen steps. The paper extends the repeated interior by a port-preserving pumping argument. The exterior head changes, so the return is not a regenerative macro or an infinite safe seed.

Source review classification: `FINITE_RETURN_WITH_PAPER_PUMPING_ARGUMENT`. This is a source qualification, not a current Lean or kernel result.

## Exact current reading paths

| Original paper or program | Qualified scope |
| --- | --- |
| [period-four-inverse-seed-reference--31f8384246c0.js](reproduction/period-four-inverse-seed-reference--31f8384246c0.js) | The program checks m=20 and 21 and corresponding m+2 sources through sixteen steps. The paper extends the repeated interior by a port-preserving pumping argument. The exterior head changes, so the return is not a regenerative macro or an infinite safe seed. |
| [period-four-inverse-seed-reference--e30b28d268b9.md](reports/period-four-inverse-seed-reference--e30b28d268b9.md) | The program checks m=20 and 21 and corresponding m+2 sources through sixteen steps. The paper extends the repeated interior by a port-preserving pumping argument. The exterior head changes, so the return is not a regenerative macro or an infinite safe seed. |

The [complete original provenance](../../../../docs/audit/subject-preservation/original-d044-c561/nonlocal-carry/PROVENANCE.json) retains original authors, paths, commit metadata and version lifetimes for the twelve interval bodies. The separately cited quotient papers retain their whole Git identities and exact citation offsets; their original filenames, commit occurrences and authorship were not established by this placement. No source interior was rewritten.

## Prepared reproduction commands

Run these paths from the repository root with a Node.js runtime supporting the source's BigInt and string/array methods. Each program is standalone, uses its literal embedded data, and writes to standard output. The source and syntax were checked without executing its mathematical computation.

### period-four-inverse-seed-reference--31f8384246c0.js

Syntax-only command:

```sh
node --check research/dynamics/finite-return/period-four-sixteen-step/reproduction/period-four-inverse-seed-reference--31f8384246c0.js
```

Original computation, prepared but not run by this migration:

```sh
node research/dynamics/finite-return/period-four-sixteen-step/reproduction/period-four-inverse-seed-reference--31f8384246c0.js
```

The [exact reference and command bindings](../../../../docs/audit/subject-preservation/original-d044-c561/nonlocal-carry/REFERENCES.json) distinguish an entry path and source-only dependency check from a successful runtime result. The [established detached-snapshot convention](../../../../docs/reproduction/ARCHIVED_RESEARCH.md) remains available for original-source reproduction. Current open obligations belong to [the authoritative backlog](../../../../docs/OPEN_PROBLEMS.md).

## Related subjects

- [Nonlocal carry invariants and restricted endpoint alphabets](../../../digit-carry/nonlocal-carry-invariants/README.md)
- [Two-step trailing-zero rank restoration](../trailing-zero-rank-restoration/README.md)
- [Stationary sign tapes under adaptive growth calendars](../../../digit-carry/growth-calendars/stationary-sign-tapes/README.md)
- [Strict palindrome-quotient cellular-automaton preimages](../../common-futures/palindrome-quotients/strict-ca-preimages/README.md)

This placement adds no active Lean module, registry declaration or native acceptance. It does not turn finite return into recurrence, a particular palette obstruction into a general impossibility claim, or an UNKNOWN search outcome into a theorem.
