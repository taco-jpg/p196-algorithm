# Original retry04 diagnostic recovery

This is a separately reviewed, data-only extractor for native run 51818016928, attempt 1, input ffad3667a9a16026f8c88d65bfefd5b4a2949e31. The original native invocation failed. No proof acceptance is asserted.

The helper authenticates the fixed run 和 artifact metadata before 和 after download, verifies the whole archive digest, preserves the existing bounded archive checks, verifies the original index, 和 requires nine exact indexed source/control/evidence files. It checks the original report digest, input commit, selected source hashes, baseline, verifier/parser identities, failed native receipt 和 source preflight.

Only the exact original JSON string at `phases.build.diagnostic_tail` is encoded as UTF-8 和 delivered in bounded base64 frames. No trimming, appended diagnostics or reconstruction occurs. The report may still omit earlier output because its unchanged native recorder retains a finite tail. The transport writes the original report, original native receipt, original index, extracted field 和 binding receipts into its own temporary directory for retention.

This helper is separate from the full proof-evidence exporters. Their selection contracts remain unchanged. Partial proof objects are neither transported nor accepted by this diagnostic task. The transport has no Lean, checker, solver, subprocess, cache mutation or repository write operation. Its job has read permissions only.

The data limits remain one CPU, 512 MiB address space, 120 CPU seconds 和 300 wall seconds. The diagnostic field is limited to 8,000 characters / 32 KiB of UTF-8, 和 framed console output to 256 KiB. The proof invocation limits remain unchanged.
