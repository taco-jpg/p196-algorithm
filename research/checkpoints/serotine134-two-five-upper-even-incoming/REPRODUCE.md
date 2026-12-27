# Static reproduction

Run `node reproduce_source_packet.mjs` in this checkpoint directory. It loads the saved complete text inputs, computes all source/API/provenance checks, and requires byte-for-byte JSON-equivalent results with AUTHOR_CHECKS.json. It does not invoke Lean, any accepted proof, native tools, a validator, or any original or binary endpoint.

`new_scalar_diagnostics.js` is preserved evidence of the once-only new-cell execution. Its latch is CLOSED1. The static reproducer authenticates its saved bytes and results and does not invoke it. No repeat census is requested.
