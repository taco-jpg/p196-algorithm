# Proof-only execution recovery

Final status: PASS at1a3d8d26ea029b4cf2f652d9f03b87520a718bae, run51528173750/job159247845324. All eight builds and all eight official replays passed. See verification.json, verification-actions.log, domains.json and CHECKPOINT.md for exact source-bound evidence.

The hosted gate replaced an unusably slow local executor. It did not alter the mathematical predicate or start a solver. Earlier partial gates are retained in attempts/: source-pin mismatch51526020728, finite existential decidability failure51526560152, imported local-attribute/list-normalization errors51527265806. No failed theorem was accepted. The local Spec newline difference is recorded in SOURCE_PIN_AUDIT.json.

Canonical integration must import existing P196.W20ScalarT240.Spec/Tail rather than publish duplicate foundations. Replace the pinned private-alias macro with public helper aliases and run the unchanged canonical tools/verify.py --changed gate plus generated catalog/reference checks. This isolated PASS is not that canonical gate.
