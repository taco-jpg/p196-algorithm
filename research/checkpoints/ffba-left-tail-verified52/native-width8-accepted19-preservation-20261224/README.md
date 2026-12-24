# Native width8 preservation

This checkpoint preserves the exact sources, objects, original build and replay receipts, and imported endpoint audits for the candidate and18 accepted disjoint blocks. Together with the pinned original235 artifact these are254 accepted pairs.

Block17 is separately retained as a compiled object whose original official replay exited -9. It is not an accepted pair. Its two dependent compositions remain uncompiled. The old block15 replay outcome remains UNKNOWN; the later explicit replay and audit are preserved separately.

The native_inputs.json bundle stores171 exact files using gzip plus base64, with original uncompressed sizes and SHA256 identities. Original absolute path strings in receipts are retained. No proof or query was executed to create this checkpoint. No workflow or reference is activated by this preservation commit.

A future separately reviewed gate may replay only the existing block17 object once, then compile and replay only the two unrun compositions, with six imported endpoint audits. It must not recompile or replay the254 already accepted pairs.
