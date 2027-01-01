# Reproduce the one-low two-back boundary audit

The canonical module is `P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary`. The [verification contract](verification_contract.json) binds its exact source, the current foundation, the six endpoint names and the [literal full-type audit](ImportedAudit.lean).

After the exact current source has been built under the authorized full-verification runtime, the literal type audit is invoked from `lean/` as:

```text
lake env lean "$ROOT/reproduction/digit-carry/carry-profiles/one-low-two-back-boundary/ImportedAudit.lean"
```

`$ROOT` denotes the absolute repository checkout in that recorded run. The runtime/compiler policy and process limits come from the authorized full-verification controls. This document supplies no alternative runtime, cache admission, success receipt or compiler-policy override.

Full-current acceptance requires the canonical full build, same-source kernel replay, registered-endpoint axiom checks, and this six-endpoint literal audit with its actual command, complete output and exit status retained. The audit changes only the imported module path from the original; all six anonymous examples, arguments, conclusion types and axiom queries are byte-exact after that first line.

The [historical admission](../../../../research/digit-carry/carry-profiles/one-low-two-back-boundary/original-verification/admission.json), [source review](../../../../research/digit-carry/carry-profiles/one-low-two-back-boundary/original-verification/source-review.json), [original-evidence review](../../../../research/digit-carry/carry-profiles/one-low-two-back-boundary/original-verification/original-review.json) and [original audit](../../../../research/digit-carry/carry-profiles/one-low-two-back-boundary/original-verification/ImportedAudit.original.lean.txt) retain their original scopes. They do not certify the new canonical module path or the current dependency identity. The [subject report](../../../../reports/digit-carry/carry-profiles/one-low-two-back-boundary/README.md) states the conditional mathematical scope.
