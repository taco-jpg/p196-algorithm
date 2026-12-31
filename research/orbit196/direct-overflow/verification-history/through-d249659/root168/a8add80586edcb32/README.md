# Exact public-export transport inspector

This source proposal handles nine observed PUBLIC_EXPORT manifests from immutable repository commit `65521c1032c7b0bd1d9aafb038c76923264d5cab`. It preserves seven original admitted component records and two zero-admission failure/diagnostic records. It does not execute Lean, replay providers, create a new admission, or claim the full conjecture.

## Proposed files

- `tools/audit_root797_public_exports.py`: standalone stdlib inspector with nine literal bindings.
- `tools/test_audit_root797_public_exports.py`: 33 synthetic regression fixtures and all-nine actual checkout checks.
- `observed_bindings.json`: reviewable copy of the embedded identity table; runtime does not read this duplicate.
- `author_inputs.json`, `author_check.js`, `author_result.json`: complete actual text/metadata check inputs and executed V8 result.
- `AUTHOR_REPORT.json`: scope, qualifications, and pending execution.

## Integration owned by Root

Import `audit_root797_public_exports` in the existing auditor and call its `inspect(name, value, rows, root=ROOT)` through the existing extra-inspector dispatch before generic repository-relative `files` list handling. Preserve the preceding original254 special handlers and all subsequent ordinary manifest checks. This packet does not edit that dispatcher.

The returned outer status `inspected-archive-metadata` means custody verification only. Failed262 still returns `recorded_original_disposition: REJECTED_NO_ADMISSION`; diagnostic258 returns `REJECTED_DIAGNOSTIC_ZERO_ADMISSION`. Both retain empty admitted-module lists and zero decoded objects.

## Actual repair-job tests

Run from the full repository checkout after installing both proposed files:

```sh
python tools/test_audit_root797_public_exports.py --repository .
```

The command runs33 synthetic tests, then validates every exact production binding. Missing originals, missing log/part files, invalid modes, any pin mismatch, noncanonical Base64, changed decoded objects, and altered statuses fail. It does not silently skip missing actual cases. Keep the command's complete stdout/stderr and exit status as new evidence. The Python tests and AST check have not run in this authoring session because the host is offline.

The actual checks require40 already-present object part files,21 admitted leaf log files (including empty replay logs), nine manifests, nine flat receipts,16 custody JSON records, and two rejected-result auxiliaries:97 unique files. No object is executed or written. Original unredacted receipts and setup/provider/runtime paths embedded in historical receipts are not requested as checkout files.

## Validation already performed

The independent-input V8 author check completed249 metadata/text identity checks with zero failures. It verified all nine exact manifests,25 original custody JSON bodies, the actual failed-source log, and the diagnostic marker. It did not decode admitted object parts or reread admitted log bodies; those byte-level checks are explicitly required by the actual Python repository tests above.

## Identity semantics

The raw manifest file has its own bytes/SHA256/Git identity. Its compact, recursively sorted JSON representation has a separate canonical wire SHA256, which is bound by the original admission record. The only virtual receipt alias maps to the observed flat receipt. A raw object path maps only to its ordered pinned Base64 parts. All seven observed part sets are unwrapped canonical Base64; the earlier original254 newline-framed transport remains handled by its unchanged inspector.

This is a bounded addition for observed data. A new path with the same PUBLIC_EXPORT schema fails for review. Other manifest families continue through the unchanged original dispatch and real missing-file/hash checks.
