# Accepted boundary interface: immutable CI evidence

The canonical proof gate PASSED at source commit
8de146372a0bdedcb4528087f7d92e80eec42ac0, run51648398273,
job159648531440. The original wrapper returned PASS, exit0, in
10.040537166 seconds under official Lean4.19.0 (commit6caaee842e94).

All four canonical phases passed: rules, build, kernel_replay and axioms.
lean4checker freshly rechecked all six selected modules; accepted_unchanged_count
was0 and incomplete_count was0. The audit checked all12 registered endpoints
with allowed axioms exactly propext, Classical.choice and Quot.sound.

Accepted modules are NineteenLiteral.Domain, NineteenLiteral.Actual and the four
PredecessorTrace modules SaturatedTarget, SaturatedTargetConverse,
SaturatedTargetGuardControl and SaturatedTargetCharacterization, all under
P196.NeutralNineBoundaryClock. The Domain/Actual conclusions remain conditional
on survivors=[]. This acceptance does not establish that finite equality and
does not settle P196.

The original verification.json, verification.log, wrapper_receipt.json,
input_check.json, inputs.json, job.log, watchdog record and metadata are retained
byte-for-byte. local_intake_receipt.json records the exact six source/object
hashes and accepted replay keys. Source snapshots end .lean.txt to keep them
outside the active Lean catalog.

The complete original CI archive serotine12-left20-literal-51648398273-1.zip
contains the six accepted objects, exact source closure and original proof
records. It is stored as a binary Git blob, without re-compression or rewriting.
Artifact17792353979 has846925 bytes and SHA256
5b9848ed84e9de4d5feec9f8e0cc1487cb1eab6dba652018c280d6b969891167.
Its Git blob ID is deterministically d69bef6e5af40f73be223a83a8021ccac9bf2aae;
publication must verify the actual create-blob response against this identity.

The report SHA256 is
2f6db8913106733c10ef34c86560b51d395b1aac1beac01acf4f4d45260fc6f8.
The official verifier SHA256 is unchanged:
825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9.

## Separate historical maintenance failure

The overall workflow conclusion is failure. Catalog/reference checks passed,
then tools/audit_checkpoints.py was absent and Python exited2. The following
audit_preservation command was not reached. The missing file was already
absent in frozen base ba9a47fb894c45e41265878235980cf599aeb4d9; the actual job
excerpt and local Git existence check are retained. This later maintenance
failure does not replace or erase the canonical proof-gate PASS.

The exact authentic cache saved by the accepted run is recorded in the intake
receipt and is the next same-PR packet's sole restore key. No cache trace or
replay ledger has been created or modified manually.
