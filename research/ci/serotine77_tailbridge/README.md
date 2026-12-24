# Original StationaryTripleTailBridge hosted gate

Status: runtime repair prepared, unlaunched. No local Lean or checker invocation occurred. The original packet passed independent source/control review; hosted run `51659091044` then failed during native thread creation. Revised control review is recorded separately.

Target: `P196.UniformSixRelaxationProbe.StationaryTripleTailBridge`, original source SHA256 `66e4f59b30e40852371efd29f968c4770820e333c85497d49fa56a913138cf85`, 4046 bytes, four original endpoints. Audit SHA256: `46fb7c822bdbbe057d4496aba498a726b3bc31b141ba9d0374863d302f8250c2`.

## Publication mapping

Packet controls belong at `research/ci/serotine77_tailbridge/`. Copy `workflow.yml` to `.github/workflows/research-serotine77-tailbridge.yml`. Root owns publication 和 launch. The sole trigger is a push affecting these paths on `research/serotine77-tailbridge-verify-20261224`. Permissions are `contents: read`. No main update or automatic evidence commit occurs.

## Verification

The unchanged author5 plan restores exactly 88 accepted source/object pairs from nine existing Git blobs. All transport, source, object, import-list, 和 recovered-evidence hashes must match. Accepted dependencies never enter compilation or replay. Fifteen original evidence files remain byte-identical.

The sole new target undergoes strict compilation, official replay of the exact resulting object, then an imported explicit-type/axiom audit. Every stage rechecks source/object bytes. Limits: 4 GiB address space, one CPU, one Lean thread, 1200 seconds CPU/wall, 64 MiB stack. The first failure stops subsequent stages. All four endpoint axiom sets must be subsets of `propext`, `Classical.choice`, 和 `Quot.sound`.

The official Lean 4.19.0 release compiler 和 official checker binary require exact pinned hashes. The checker source requires commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`. The release archive hash is observed 和 recorded, not independently predeclared. The checker build is runtime bootstrap only.

Stage-start receipts precede process launch. Every actual stage log, receipt, failure traceback, 和 payload remains in the always-uploaded artifact. A separate always-running step prints JSON receipts to the run log. Native child environments omit repository 和 Serotine credentials.

## Actual first failure 和 runtime repair

Run `51659091044` restored the exact inputs 和 passed runtime binding. Strict compilation exited `-6` after `4.172991754` seconds with `failed to create thread`; no target object resulted. The original source 和 four endpoint types remain unchanged. Virtual address-space headroom is a runtime hypothesis, not an established diagnosis. The authorized repair raises that cap from 2 GiB to 4 GiB, below the 8 GiB repository maximum; CPU, thread, stack, 和 time limits remain unchanged.

`prior_attempts/51659091044/` preserves the six original controls 和 18 actual text evidence files. `runtime_repair.json` records the exact failure, rationale, 和 original 32 MB artifact SHA256. The original artifact remains untouched. The always-running receipt step now prints the first failed native stage's complete raw log as well as preserving the full artifact.

Compilation, replay, imported audit, 和 formal acceptance remain pending until the hosted gate succeeds. This packet itself supplies no proof credit.

## Executable invocation

The workflow initializes the following environment variables. Calls are sequential; no local execution allocation is implied.

```bash
python3 -E "$CONTROLS/controller.py" prepare --out "$OUT" --blob-root "$OUT/transports" --manifest-sha "$MANIFEST_SHA"
python3 -E "$CONTROLS/controller.py" runtime --out "$OUT" --manifest-sha "$MANIFEST_SHA" --toolchain "$RUNTIME/lean-4.19.0-linux" --checker-root "$RUNTIME/lean4checker" --archive "$RUNTIME/lean-4.19.0-linux.tar.zst"
python3 -E "$CONTROLS/controller.py" verify --out "$OUT" --manifest-sha "$MANIFEST_SHA"
```

Frozen manifest SHA256: `c92fd5ce24475a1ef4d8794e26c3405206eea353b052e2e0f8c9bc1473fb15d4`. Source checkpoint: `1686a9cf7f29227a7ea63de4c67ffe75b16d0768`. Existing-evidence checkpoint: `2027db6e6ae2d4e9e8be564b164f72bd550a89e5`.
