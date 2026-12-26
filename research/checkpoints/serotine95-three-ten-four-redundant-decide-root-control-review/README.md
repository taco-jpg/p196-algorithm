# Repaired THREE: independent Root control review

Current executable core: `99fe4fd06d7f738705829e4bf91de960c0fe16f7`. Prepared final: `5c76d99bea10f069b6f430bdfad436ef4a0e2e80`.

The Root control review passes 252 complete-core checks and 51 final/custody checks, with zero failures. It preserves the genuine source reviews and excludes all previously accepted targets. The measured source repair deletes exactly four redundant `decide` lines from the first selected module; the other two selected sources, all public types and all imported audits are unchanged.

The review reads 95 immutable complete input versions and authenticates 34 actual Git commit records. Both source review publication amendments are explicit. The prepared final has actual ordered parents 99fe and 0b68; the originally requested sole 0b68 parent was not obtained. The original Ten repair final d7e63 is provenance only; its exact review subtree and receipt are republished at actual custody commit169448.

This is a control-source review, not Lean parsing, elaboration, a fresh native run, an original artifact acquisition, or a resolution of P196. Original196 Entry, First228 witness and physical realization remain missing.

## Reproduce

From a repository checkout containing the immutable reference commits, run `node reproduce.mjs /path/to/p196-algorithm` in this directory. It performs functional content hashes and reproduces the saved 303-check reports. The JavaScript review functions and reference reconstruction have been executed against complete returned input text. The Node CLI itself has not been executed in this unavailable host environment. No accepted proof is rerun.
