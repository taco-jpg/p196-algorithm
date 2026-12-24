# One-target width-three gate candidate

**Status: source-only, unexecuted, native slot UNASSIGNED.** This candidate is separate from the frozen mathematical source package 和 the three-target SCC recovery allocation. Independent controller review must bind the final controller 和 plan before the parent obtains a separate native slot.

The only new target is `P196.NeutralNineCap.TransparentThirdExceptionalPairs`, source SHA256 `904fedcdbda031386aa9a93476a8a3012e48f7ba8c56f3594af0af7c3b8dcdda`. Its eight exact endpoint names come from the frozen mathematical `PUBLIC_API.json`; the controller also holds the identical explicit list.

## Derivation 和 preserved controls

`baseline/run_discovery_repair_bundle.py` preserves the reviewed controller SHA256 `db81445f53df3a91b5b437a10f35cba26219d23d36345d3e5ca817ef0ad6bdf4`. Its plan SHA256 `1db87628be865c252d42c5a96c64c012e26026efcf43d8262f51e42022418a16` is also preserved.

The complete helper section from `sha` through `phase` is byte-identical, including alarm handling, deadline arming, disk/time guards, direct-child ownership, masked fork registration, process-group checks, cleanup, observed reap timestamps, resource limits, 和 failure logs. The main deadline initialization is also byte-identical. `DERIVATION.json` records these comparisons; `controller.diff` 和 `plan.diff` contain the full organizational delta.

The gate retains one CPU, a 2 GiB address-space limit, one Lean thread, 和 one global 60-second wall limit covering preparation, strict build, official replay, imported audit, 和 finalization. The inherited four-second cleanup reserve applies. The disk guard measures the actual `/tmp` output filesystem. It stops at the first failure 和 records no acceptance from partial output.

## Exact original dependencies

`THIRD_IMPORT_CLOSURE.json` selects the 26 original project modules reachable from accepted `TransparentThirdCycle` within the already-pinned import manifest. Every source/object identity matches the original `THIRD_RECEIPT.json`: 52 metadata identities, with no new native check or object rebuild during preparation. Runtime imports remain `Init`, `Lean.PrivateName`, 和 `Std`.

The prior receipt records local strict-build/official-replay success with its historical peer/canonical-pending wording preserved. This controller makes no new canonical acceptance claim for those prerequisites. Actual source/object bytes, the receipt, tools, runtime roots, source metadata, 和 the final source review are pinned during future preparation, within the same 60-second deadline.

No Fourth/SCC candidate enters the selected import closure. No Algebra build or SCC prerequisite is reused or rebuilt. The selected original dependency source/object files are staged by symlink; the controller does not rebuild or write them. The new mathematical source is copied with exclusive creation into the fresh isolated `LEAN_PATH`; Lean generates a new regular target `.olean` there. Explicit checks reject a target symlink or preexisting target object, preserving the official checker's real-path discovery requirement.

## Future invocation

Only after independent controller review 和 a distinct parent-owned native claim:

```bash
python /tmp/p196-r2-width3-gate-candidate-20261224-ac321dc2a3e3/run_width3_gate.py "$P196_WIDTH3_RUN_ID"
```

The run identifier must be fresh. The single-use pointer is `WIDTH3_OUTPUT_POINTER.json` in this candidate directory. Output goes to `/tmp/p196-r2-width3-gates/RUN_ID/`, including the isolated environment, per-phase logs/receipts, eight-endpoint audit source, 和 `WIDTH3_BUNDLE_RECEIPT.json`.

No controller, Lean compiler, official checker, or imported audit was executed during candidate preparation. Python syntax was inspected with `ast.parse` only. Mathematical source files, accepted dependency objects, historical evidence, 和 the existing recovery plans were not modified.
