# Exact FwdW3 lookup for [4,18,10]

The unchanged accepted tree returns `some 0` for this word. Consequently the existing width-three forward guard does not exclude the requested neutral predecessor prefix.

The original owner definition is `SevenColumn.Certificate.wordCode`, with base 19 and initial marker 1. Its exact steps are `1 -> 23 -> 455 -> 8655`. `Agent124.CodeCert.lookupC` compares that key with each literal node key. The lookup follows:

- `fset`: 10527 left, 9080 left, 8365 right, 8656 left, then `leaf0002`.
- `leaf0002`: 8503 right, 8575 right, 8623 right, 8639 right, 8648 right, 8652 right, 8654 right, 8655 equal.

The final literal node has rank 0. Only these two existing expressions were parsed for the lookup. Both complete data files and the complete tree/lookup/word-code providers are saved under `reference/`; all five full source hashes match the preserved original323 metadata. Their immutable source base is `fe5be3d93ff459ec081eccd0d15c161e6f703bbc`.

This is a source-level evaluation of the existing accepted table, not new native acceptance. No tree regeneration, forward graph, inverse enumeration, ordinary-orbit calculation, original endpoint, workflow, or ref action was performed. Attaching the original FwdW3 invariant to an actual row still requires its existing time/width/canonical hypotheses.
