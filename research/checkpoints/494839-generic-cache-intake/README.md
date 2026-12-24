# Selective accepted MovingNineTail intake

Status: SOURCE REVIEW AND 13 PYTHON FIXTURES PASSED.

This checkpoint supplies a support helper for the combined 50-module gate. It does not change a Lean statement, run a compiler or checker, register the historical standalone project, or accept the combined gate.

## Exact operation

Run `python3 "$GATE_ROOT/gate/generic_cache.py"` after the current gate has restored its accepted dependency objects and before its canonical verification. The helper accepts no command-line destinations or pin overrides. It reads the current pinned `INPUTS.json`, authenticates the sibling gate and its own source against the committed Git tree, and calls the existing `settings()` contract. The `generic-config.json` fragment must be merged as the `generic` field of that current configuration. The current gate must fetch the three immutable historical commits named in the fragment.

The historical source is `74a5e2c465e38777949a3bc4257c4ef346445874`; the accepted receipt is `5eeb4b67140f80438cee2ac2d0ea659f74864573`; durable actual ZIP, inner archive and original ledger bytes are retained at `d72e85c121e6f15da095c3b18c9411df2d3555f8`. They originate from successful run `51606367280`, job `159507373080`, artifact `17775524596`. Authentication reads immutable Git objects; it does not depend on the continued availability of an Actions artifact.

The helper checks all 23 ZIP entries, all 50 regular inner-archive members, the raw published receipts, historical configuration and support files, the complete seven-module source closure, and the historical standalone registry. It checks the actual archived object and trace hashes against the actual archived ledger. Current Generic and six dependency sources, current dependency objects and actual ledger keys, canonical verifier/support, toolchain and Lake configuration must match those accepted bindings.

Only the seven MovingNineTail output files are installed. The sole merged ledger value is copied from the original saved Generic entry, `6f182678d338396f830e870a34386ee3b7120be1a26e18c1962fc6b6aa6e0305`. All unrelated current entries are preserved, including the accepted37 cohort. Missing or conflicting inputs fail before a merge. Existing matching targets are idempotent. Directory traversal and symlinked destinations are refused; writes use confined directory descriptors and atomic regular-file replacement. The gate runs intake sequentially before canonical verification; these checks are not a general concurrent-ledger transaction protocol.

The final registration is `W20Terminal53CarryBoundary`. The two Generic endpoints must appear exactly once in that group and in the configured union. The old `W20MovingNineTail` registry is authenticated only as historical metadata and must be absent from the active worktree.

## Resource and acceptance boundary

The fixed receipts are `RUNNER_TEMP/w20-generic-cache-intake.json` and the unchanged raw `RUNNER_TEMP/w20-generic-cache-prior-resource.json`, outside the checkout. The first exposes the actual accepted key, object and trace hashes, and prior compile-plus-replay cost `5.534635463000001` seconds, bound to the raw successful resource receipt and immutable monitor hash. The combined gate must carry this cost into its same-object cumulative accounting. No historical cost is reset and no replay key is inferred from a receipt in place of the actual ledger.

The accepted Generic run contained one fresh official replay and two allowed-axiom audits. Reusing its exact object does not establish acceptance of any other module or the full 50-module gate.

## Bounded fixtures

`gate/test_generic_cache.py` authenticates the real retained bundle, then uses disposable Git checkouts and an explicitly synthetic unrelated ledger marker. It covers selective preservation, exact-byte idempotence, source and dependency changes, missing traces, registry/endpoint defects, conflicting target objects and keys, symlink confinement, safe hardlink replacement, changed-ledger rejection, pinned archive/resource tampering, a malicious inner-archive link, and resource-to-object identity. It never modifies the runner's live Lean cache or runs Lean.

The separate fixture workflow has a five-minute job bound, a two-minute Python bound and 2 GiB virtual-memory limit. It fetches only the pinned provenance commits, runs AST checks and the Python fixtures, and uploads the actual fixture receipt/log. A passed fixture run is Python implementation evidence, not a mathematical verification claim. Full current gate integration remains independently reviewed and canonically verified.

## Actual fixture result

[Run 51614741286](https://github.com/taco-jpg/p196-algorithm/actions/runs/51614741286), job `159535526775`, completed successfully against unchanged helper `c1985089` and tests `86d3ea3f`. All 13 tests passed in approximately 2.94 seconds. The AST/source-hash checks also passed. Complete fetched job output, its exact logged result record, API artifact metadata and a source-bound run record are preserved under `evidence/`. Artifact `17779796620` contains the original uploaded receipt and fixture log; its reported ZIP digest is `f346cc13aac90c08ccc280b6c6b4d6ec80cf22e21efe801bd82e219dad33076d`.

This establishes the bounded Python fixture result. The current combined gate's real intake and canonical verification remain separate operations.
