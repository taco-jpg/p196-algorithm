# Owner28 integration packet — REPORT219 section6A

**Standalone accepted; canonical gate pending.** One module, one root, eight
registered endpoints. Original mathematical author: Agent219. Formalizer: Serotine71.
Claim1655 / gate1681. The exact source is `07c7232b...`, not either prior candidate.

## Canonical payload

- `lean/P196/PaperRadixCarrySimulation/Basic.lean` — Git blob `633d6b8508cf65c939b58adab480a2ac76179db4`
- `lean/registry.d/PaperRadixCarrySimulation.json` — Git blob `2417c9d3193d9a36a21f70305da09a386cbeeffe`
- `reports/PaperRadixCarrySimulation.md` — Git blob `16ca361ba5520e713e7f3799d58deee93b6c9376`
- `docs/catalog/coverage_annotations.json` — Git blob `5e16601609af4e6c6335a44732ad6010ae8a0b4a`
- `reports/PaperProofLegacyAudit.md` — Git blob `cd1e6f6590bd0bcc424f9d0f4274ab2bec4eafb3`
- `docs/audit/preservation_changes.json` — Git blob `24b4bf6a488634f5b78abd5dd591955f90febdf1`

The guarded metadata patch records exact preconditions at main
`45b77e37a92f508eeb9b3855cd4e5079a63d2655`. Recheck the listed original file blobs before using replacement
blobs on a newer main. The three new project paths must be absent.

Only the binary-block cluster's section6A mapping 和 one REPORT219 reviewed-source
record are added. REPORT209's source annotation, REPORT219 original bytes,
sections2-5 mappings, 和 sections6B-6C obligations remain unchanged.

The original legacy-audit file is protected by baseline
`83dc1c40f76e8377d287d416f95efc83adcfbbb8`. Its single-row replacement is bound
to new SHA256
`2f9eb6127de54e590be6725900b6b4d9987515b1d7f0a619ed58ac98ea9f87cb`.
The prepared preservation blob appends exactly one receipt; every earlier
receipt, including its original JSON escaping, remains unchanged.

## Actual acceptance

Run51659401171 / job159684646247, source commit
`4be12b82249e5f5b759795838be917f3fc4e091d`, returned0 for strict build,
official replay, 和 imported explicit-type/axiom audit. The exact replayed object
has SHA256 `014dde63ff1f325fcf2e3a19893cd8a7707334aa7796e117819dca052e6d08d9`.
Original evidence ZIP Git blob:
`c8bc81f3a8b82af5b4f52ea77a8e31f26bf6cada`.
Raw run.json SHA256:
`f8921bfb3b1674e77325394b76f048d2c9f92ae46645ec1db0c7172ad94eefc5`.
The registered constructors are included in the audit. Only `propext` 和
`Quot.sound` occur; the identity constructor uses only `propext`.

## Canonical gate 和 object reuse

Capture `P196_R71_BASE` from the owner's actual checkout before applying the
payload. Use the existing integration slot. Generate catalogs from the current
`tools.research_catalog.OUTPUTS`; the packet supplies no handwritten generated
catalog files. Run the commands recorded in the manifest, keeping the actual
repository receipt in `P196_R71_RECEIPT`.

Current verifier blob `10fbd2b28ebef21370adac7f9a18f0a91632b5d3` selects the
new source's importer closure, the changed registry project, 和 its root.
For an otherwise clean integration this means one module, one project, eight
endpoint audits. No verifier, toolchain, Lake configuration, or axiom-policy
change is included, so this packet causes no full-gate fallback.

The verifier always invokes `lake build` first. Existing genuine Lake outputs
may be retained. Its replay cache key covers the toolchain, exact `.olean`,
和 optional `.trace`; matching entries must come from actual previous
official acceptance. The accepted standalone ZIP has the exact object but no
Lake trace or verifier ledger. Copying that object alone cannot guarantee a
Lake build cache hit. No synthetic trace or replay-ledger record is supplied.
The owner must let the existing canonical gate record its actual build/replay
behavior. No additional standalone acceptance was launched by this preparer.

Source lineage remains recorded:
`2408af9b...` → `85b4795e...` → `07c7232b...`.
Prior packet bytes remain in the local history directory. Canonical success
must be documented from its actual receipt; no P196 resolution is asserted.
