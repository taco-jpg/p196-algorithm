# Exact K1Twist reuse route

The source is 47,181 bytes, SHA256
`1623fc8d3767301692901815f824f90a2bd3494c215c53a6394e877f94fe00f8`.
The original report at `docs/audit/active_full_92af_verification.json` has SHA256
`8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d`.
Run 51571338698 / proof job 159390537147 passed. The whole workflow failed in
its separate organization job; this distinction stays in the exported receipt.

The canonical replay key is SHA256(toolchain string without newline, then
object bytes, then trace bytes). It must equal
`fceffae4be2ba3844533910d6c7f661e36714f675de2964ec8190a83f542c2ff`,
also recorded for the module in `lean/.lake/kernel-replay-ok.json`.

## Recovery

Original commit92af uses `actions/cache/restore@v4` and `actions/cache/save@v4`
on `lean/.lake`. The exact key is in `cache_restore_steps.yml`. Availability
is unconfirmed: the connector does not expose cache listing. A miss must be
reported as retrieval failure with zero native invocations. The exporter
checks original source, report, object, trace, and ledger before exporting
only this source/object/trace plus a receipt. No accepted key is fabricated.

No object was located under `/workspace`, `/tmp`, `/dev/shm`, or agent home.
280 distinct local ZIP indexes contained no K1Twist member. No archive was
expanded and no compiler/checker ran during that bounded search.

## Changed-source gate

Create the finite branch directly at its reviewed candidate. Inspected
`verify.yml` pushes only on `main`; other inspected workflows have distinct
exact research branch filters. Review the actual final candidate's complete
workflow set before activation because concurrent workflows can appear.

Fetch and validate the exact baseline before calling the unchanged
`python3 tools/verify.py --changed BASE --report-json REPORT`.
Adding a separate finite workflow and new registry fragment does not itself
force full verification. The verifier's full-check inputs are its own code,
`tools/lean_source.py`, the toolchain, Lake config/manifest, and registry policy;
keep these unchanged. Register only the new modules/endpoints in a separate
fragment. Changing old K1Finite's registry entry would re-audit its old roots.

Restore the full cache at its original path, retaining Lake's old trace and
supporting hashes. New roots import K1Twist without selecting it as a replay
target. Check that the final requested build/audit scope is the new closure
only, and require old object/trace byte identity before and after. Do not
silently accept an unexpected rebuild of the old source.

## Runtime

The cache may contain the official checker at
`lean/.lake/lean4checker/.lake/build/bin/lean4checker`; presence is not proved
by the metadata artifact. The canonical verifier restores/builds the official
`leanprover/lean4checker` tag `v4.19.0` when needed. Expected checker source
commit is `e11f65c651edd58d68ba260015d2bfde5102cd7f`. It smoke-checks
`Init.Prelude`. The cache does not include elan/the Lean toolchain; use the
established official runtime restoration or canonical pinned-toolchain install.
