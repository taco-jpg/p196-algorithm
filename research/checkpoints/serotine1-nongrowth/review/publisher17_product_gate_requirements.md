# Publisher17 product gate — exact control requirements

**Status: read-only preparation complete; candidate native gate remains pending.** No verifier, Lean compiler, replay, workflow dispatch, new branch, external publication, or publisher-checkout edit occurred.

## Bound inputs

Candidate ZIP: `research/checkpoints/serotine1-nongrowth/triple_product/canonical_candidate.zip`, SHA256 `df89a3760d3088b4090e86a2777a63dea4f06b7005882037ec03e02b52085933`. It contains eleven Lean modules, one registry fragment, 和 the input manifest. The registry contains46 distinct endpoints with exact `endpoint_modules` ownership.

Accepted publisher source: `c8cf42b01cf6f21ff19028106d30c2d104460b4f`, run51647708768. Its official receipt records changed mode, build rc0,13 selected modules,10 unchanged accepted replays,3 fresh replays, 和74 audited endpoints. Receipt SHA256: `999fb869cc9fa59d194266bee32dc16a6e092a620cee60e9a2c39f84333937c4`.

`tools/verify.py` matches that accepted run exactly: SHA256 `825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9`. `tools/lean_source.py` matches `95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764`. Toolchain is `leanprover/lean4:v4.19.0`.

## Minimal source/control delta

The existing publisher branch can receive the eleven packet source bodies at their declared `lean/P196/Direct196Nongrowth/*.lean` paths 和 the exact `lean/registry.d/Direct196Nongrowth.json` fragment. No accepted proof body needs rewriting. All six external project dependencies match both the frozen intake 和 the accepted c8 report; their current local objects also match the saved object hashes.

For a direct continuation from c8, the dedicated workflow’s `BASE_COMMIT` must be `c8cf42b01cf6f21ff19028106d30c2d104460b4f`. Its existing checkout depth2 suffices only when this accepted base is the immediate parent present in the checkout; a different continuation must bind its actual available base. The verifier reads both the Git delta 和 untracked paths.

The current dedicated workflow reads `integration/next-frozen-source-candidate.json` 和 hardcodes13 modules/74 endpoints. That check must bind the product packet instead: verify the ZIP hash, every `candidate-inputs.json.files` payload hash 和 size, eleven `source_pins`, the `Direct196Nongrowth` registry key, eleven modules,46 distinct endpoints, 和 the complete endpoint-owner map. The product manifest uses `source_pins`/`files`, not the old adjacency manifest’s `modules`/`snapshot` schema.

Keep the verifier, support parser, toolchain, Lake configuration/manifest, registry policy, 和 main `.github/workflows/verify.yml` unchanged. Dedicated workflow preflight/cache/artifact controls may be adapted by the existing publisher. No competing workflow or branch is needed.

## Exact existing invocation

Use the existing one-worker controls:

```text
LEAN_NUM_THREADS=1
KERNEL_REPLAY_JOBS=1
KERNEL_REPLAY_BATCH_SIZE=1
```

The existing shell pattern is:

```bash
set -o pipefail
ulimit -v 8388608
timeout 1200 python3 tools/verify.py --changed "$BASE_COMMIT" --report-json "$RUNNER_TEMP/r17-direct196-verification.json" 2>&1 | tee "$RUNNER_TEMP/r17-direct196-verification.log"
```

The retained job timeout is45 minutes. With exactly the source/registry delta above, the expected selected scope is11 modules, project `Direct196Nongrowth`, 和46 imported endpoints. Lake also resolves the six unchanged external project dependencies; they are not newly selected mathematical obligations. A receipt showing a broader scope must be explained by the actual delta, not relabelled.

## Cache reuse 和 the manual-acceptance boundary

Restore the actual `lean/.lake` CI cache, including Lake traces, the original `kernel-replay-ok.json`, 和 the pinned checker. Prefer the existing accepted source/run key:

```yaml
restore-keys: |
  lake-${{ hashFiles('lean/lean-toolchain') }}-c8cf42b01cf6f21ff19028106d30c2d104460b4f-51647708768-
  lake-${{ hashFiles('lean/lean-toolchain') }}-
```

This run-specific prefix matches the previous workflow’s configured key without assuming an unrecorded attempt number; actual restore success must appear in the future runner log. The saved source-gate artifact contains81 members but no complete replay ledger. The local publisher checkout also lacks that ledger 和 the adjacency Basic/Profiles traces, despite matching objects. Neither alone is a substitute for the full CI cache.

The unchanged verifier skips replay only when an existing ledger entry equals its recomputed hash of toolchain text, object bytes, 和 available Lake trace bytes. Our eight manual acceptance receipts deliberately contain no invented canonical cache keys. Consequently those receipts alone cannot suppress their first canonical replay. With only the observed c8 cache, eleven first canonical replays 和 the46-endpoint audit are the expected integration work. Existing mathematical proofs are reused verbatim; no independent reproof is needed. No synthetic ledger entries or fabricated traces should be introduced.

## Evidence required from the actual gate

Preserve the actual JSON/log, candidate manifest/ZIP, eleven exact active sources, registry fragment, resulting objects/traces, 和 generated replay ledger. Save the full `.lake` cache with the existing unique run key even after interruption. Acceptance requires the actual unchanged-verifier receipt with passed rules/build/replay/audit, zero incomplete replay count, correct source hashes, exact endpoint names, 和 allowed axioms only. This preparation supplies no new PASS.

The companion JSON preserves all six dependency identities, resource controls, exact candidate paths, original workflow identity, expected scope, 和 explicit fallback conditions.
