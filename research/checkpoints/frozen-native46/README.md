# Native46 source custody (phases 73 and 57/61)

Exact prior source-only checkpoint paths retained under the immutable reviewed Git tag [p196-native46-source-custody-20261230T0452Z](https://github.com/taco-jpg/p196-algorithm/tree/p196-native46-source-custody-20261230T0452Z), commit `89696c13a3ad24233b9034335d160d17ee6ffd91`. The [path receipt](paths.tsv) records every original path, mode, blob, SHA-256 and size. All 270 path identities were compared with the live checkout before retirement. These candidate paths include unregistered raw Lean and a previously attempted activation; they are not active accepted declarations.

The [Native46 run](https://github.com/taco-jpg/p196-algorithm/actions/runs/52681112377) completed with failure. This is a custody receipt, not a proof or replay receipt. The failed activation is preserved at the exact historical commit, not a current trigger; the existing recovery tooling and unrelated research remain intact.

To recover, fetch the exact tag and use Git in an isolated authorized directory. For a single file, aid exact recovery by matching the path and byte hashes in the receipt. For the full path set, use the original frozen Git tree. Do not re-activate or classify the saved candidate sources as accepted merely because custody succeeds.
