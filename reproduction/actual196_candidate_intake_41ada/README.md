# Actual candidate intake

The helper is dormant until a native constructor has finished with
CANDIDATE_EXACT_CHECK_PASSED. It rejects UNKNOWN and computed UNSAT before
reading a query or invoking the exporter. No candidate has been supplied.

The constructor's exact pinned record checker validates the terminal and
candidate, including any native-proof digest required by that checker. The
helper then invokes the unchanged exporter with SHA256
42e484edf6dcf2d6345e4aec3c24aeafbd2f9bd2e7d90745ff92c8d5b243802d.

The original canonical soundness gate is Actual196BooleanCertificate:
six fresh module replays and 21 endpoint audits at source commit
41df88515639f3ce8e5b6cc07602ce235885f15f. Its existing
checkBooleanCertificate196_sound is reused without a new conditional theorem.

For an actual successful candidate, run the helper once with these arguments:

    python3 -B prepare_actual_candidate.py \
      --workspace /workspace/scratch/41adaf5a294f \
      --run-dir ABSOLUTE_COMPLETED_RUN_DIRECTORY \
      --record-checker ABSOLUTE_REVIEWED_CONSTRUCTOR_RECORD_CHECKER \
      --record-checker-sha256 EXACT_REVIEWED_RECORD_CHECKER_SHA256 \
      --exporter /workspace/scratch/41adaf5a294f/defect_research/learner_recovery/export_boolean_lean.py \
      --canonical-root ABSOLUTE_CANONICAL_CHECKOUT \
      --output-dir ABSOLUTE_NEW_PACKET_DIRECTORY

The output contains the exact exporter-generated Lean source, one registry
fragment with its two endpoints, the finite certificate, native candidate
records, original exporter and soundness evidence, and a deterministic ZIP
verified by readback. All mathematical status remains Lean-pending until the
unchanged canonical verifier builds the source, officially replays the module,
and audits both endpoints. No compiler, solver, merge, or publication command
is run by the helper.

The original full query remains in its separately preserved constructor
artifact. Local split Foundation imports are never copied into the active
canonical Lean module. The helper compares the local monitor declaration
bytes with the canonical monitor, verifies every canonical soundness dependency
against its recorded hash, and rejects drift.

The accompanying preservation job only copies the already completed saved-CNF
readback receipts and performs Python syntax plus real-UNSAT rejection checks.
It does not repeat query parsing, unit propagation, a SAT solve, or a Lean gate.
