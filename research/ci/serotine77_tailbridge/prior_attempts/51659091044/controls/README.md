# Original StationaryTripleTailBridge hosted gate

Status: prepared, unlaunched. No local Lean or checker invocation occurred. The independent reviewer approved control flow, exact import closure, source interface, YAML, shell syntax, 和 file pins.

Target: `P196.UniformSixRelaxationProbe.StationaryTripleTailBridge`, original source SHA256 `66e4f59b30e40852371efd29f968c4770820e333c85497d49fa56a913138cf85`, 4046 bytes, four original endpoints. Audit SHA256: `46fb7c822bdbbe057d4496aba498a726b3bc31b141ba9d0374863d302f8250c2`.

## Publication mapping

Packet controls belong at `research/ci/serotine77_tailbridge/`. Copy `workflow.yml` to `.github/workflows/research-serotine77-tailbridge.yml`. Root owns publication 和 launch. The sole trigger is a push affecting these paths on `research/serotine77-tailbridge-verify-20261224`. Permissions are `contents: read`. No main update or automatic evidence commit occurs.

## Verification

The unchanged author5 plan restores exactly 88 accepted source/object pairs from nine existing Git blobs. All transport, source, object, import-list, 和 recovered-evidence hashes must match. Accepted dependencies never enter compilation or replay. Fifteen original evidence files remain byte-identical.

The sole new target undergoes strict compilation, official replay of the exact resulting object, then an imported explicit-type/axiom audit. Every stage rechecks source/object bytes. Limits: 2 GiB address space, one CPU, one Lean thread, 1200 seconds CPU/wall. The first failure stops subsequent stages. All four endpoint axiom sets must be subsets of `propext`, `Classical.choice`, 和 `Quot.sound`.

The official Lean 4.19.0 release compiler 和 official checker binary require exact pinned hashes. The checker source requires commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`. The release archive hash is observed 和 recorded, not independently predeclared. The checker build is runtime bootstrap only.

Stage-start receipts precede process launch. Every actual stage log, receipt, failure traceback, 和 payload remains in the always-uploaded artifact. A separate always-running step prints JSON receipts to the run log. Native child environments omit repository 和 Serotine credentials.

Compilation, replay, imported audit, 和 formal acceptance remain pending until the hosted gate succeeds. This packet itself supplies no proof credit.

## Executable invocation

The workflow initializes the following environment variables. Calls are sequential; no local execution allocation is implied.

```bash
python3 -E "$CONTROLS/controller.py" prepare --out "$OUT" --blob-root "$OUT/transports" --manifest-sha "$MANIFEST_SHA"
python3 -E "$CONTROLS/controller.py" runtime --out "$OUT" --manifest-sha "$MANIFEST_SHA" --toolchain "$RUNTIME/lean-4.19.0-linux" --checker-root "$RUNTIME/lean4checker" --archive "$RUNTIME/lean-4.19.0-linux.tar.zst"
python3 -E "$CONTROLS/controller.py" verify --out "$OUT" --manifest-sha "$MANIFEST_SHA"
```

Frozen manifest SHA256: `8d45eb3d275e53adf8bd60b861b814f4f7082d1d99eca47acfcfce4a5f56768a`. Source checkpoint: `1686a9cf7f29227a7ea63de4c67ffe75b16d0768`. Existing-evidence checkpoint: `2027db6e6ae2d4e9e8be564b164f72bd550a89e5`.
