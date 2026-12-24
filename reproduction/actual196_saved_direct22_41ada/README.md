# Exact saved22 proof readback

This isolated packet reads the completed [native22 run51587108787](https://github.com/taco-jpg/p196-algorithm/actions/runs/51587108787), source `f5c48b41caecf677935b182f8e45da1ef10ac0e9`. Its recorded outcome is `UNSAT_COMPUTED_UNFORMALIZED`. The original171,898,885-byte artifact is17768712357, SHA256 `7e70c4491fac54a0a904a6476df4da22c08edb98f28eb4946ca5102d5b7f752f`.

The readback verifies exact archive bytes and each member CRC, restores the original checker sources from their existing packages, and delegates the complete terminal/query/encoding/native-proof-binding audit to the unchanged `direct22_records.py`. Its original JSON scanner is observed to emit DIMACS with unchanged clause and literal order. Original variable keys and source-family clause intervals are retained.

Only the saved binary DRAT is checked. The official [DRAT-trim source](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985) is pinned by Git blob and retains its original license. Binary parsing, LRAT output, and core extraction use its existing options. Two tiny fixed valid/invalid traces check the newly used binary-proof interface; no SAT solver is called. Success requires both exit0 and the exact verified status line. Timeout, errors, and partial output remain incomplete evidence.

This packet does not run a native query, generate arithmetic trajectories, or introduce a Lean axiom. Computed proof validation applies to the exact saved Boolean CNF. A generic DFA lower bound additionally requires the semantic encoding direction and a Lean proof; P196 remains unresolved.

The guarded workflow runs once on the separate analysis branch and preserves the unchanged original ZIP, all exact small records, generated DIMACS/index/variable map, and completed or partial DRAT/LRAT/core outputs. The independent source review is included unchanged. No main branch publication or Lean gate is implied by this metadata packet.
