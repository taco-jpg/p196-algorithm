# Actual196 full-closure22 result

P196 remains unresolved. One distinct 22-state construction query returned `UNSAT_COMPUTED_UNFORMALIZED` in [run 51587108787](https://github.com/taco-jpg/p196-algorithm/actions/runs/51587108787), from source `f5c48b41caecf677935b182f8e45da1ef10ac0e9`.

The query retained all 6,805 recovered refinements (31 positive words, 7,072 negative heads, 7,345 physical edges, and 899 cached UNKNOWN probes), the original full-closure and global-safety encodings, twenty anchor labels, and 213 generic prefix exclusions. It used 22 states with no 21-only four-case restriction. There was exactly one native solve; it was not restarted.

Native proof bytes were captured by the reviewed, source-pinned live-stream flush procedure. The 171,898,885-byte artifact is [17768712357](https://github.com/taco-jpg/p196-algorithm/actions/runs/51587108787/artifacts/17768712357), SHA-256 `7e70c4491fac54a0a904a6476df4da22c08edb98f28eb4946ca5102d5b7f752f`. Its proof has not yet been independently validated or replayed in Lean. No 23-state lower bound is claimed.

See `receipts/workflow_reported_result.json` for exact execution pins and `resume_cursor.json` for the current continuation. The prior 21-state query must not be repeated: its saved CNF has already been audited, and unit propagation found no conflict in the bare query or any of its four labelled cases. The current work consumes the saved 22-state proof and closes the semantic links needed for a formal refutation.

This record is a computational result and continuation checkpoint, not a proof of P196.
