# Existing candidate export boundary

The native run 51579073824 ended UNSAT_COMPUTED_UNFORMALIZED. It produced no candidate, and no Candidate.lean was generated.

The unchanged exporter is defect_research/learner_recovery/export_boolean_lean.py, SHA256 42e484edf6dcf2d6345e4aec3c24aeafbd2f9bd2e7d90745ff92c8d5b243802d. It accepts the driver's nested model with delta/accept tables and preserves None, ordinary center c, and Lean some(2*c).

For an actual CANDIDATE_EXACT_CHECK_PASSED record, the existing invocation is:

    python3 -B defect_research/learner_recovery/export_boolean_lean.py --model EXACT_RUN/candidates/000000.json --output-dir FRESH_EXPORT_DIRECTORY

It emits certificate.json and, only if its existing checks all pass, Candidate.lean. The generated namespace is Agent104.DFASafety.Candidate followed by the first16 hexadecimal characters of the input file SHA256. Its two owned endpoints are checked and decimal196. The latter invokes the existing checkBooleanCertificate196_sound theorem; no new conditional theorem is required.

Canonical soundness was checked in the six-module/21-endpoint report SHA256 a2e8127d5dffaea673c4364df9fcb02a6a641f3a871da479d099c41740cc4bed, source41df88515639f3ce8e5b6cc07602ce235885f15f, published main4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13. Actual196Certificate source is f0c93ce68b677345495c2f287c9c6a7a17734b665d1e88314362377d58b0b645.

A real exported source would enter the existing registry as one module with those two endpoints and use the unchanged tools/verify.py changed-source gate for compilation, official replay and axiom audit. The exporter’s local monitor differs from canonical main only by the already documented split-Foundation import; its declarations are unchanged, and the generated source must import canonical Actual196Certificate. No local split dependency should be copied into main.

No exporter control or Lean gate was rerun for this read-only pipeline inspection. No hypothetical candidate has been created.
