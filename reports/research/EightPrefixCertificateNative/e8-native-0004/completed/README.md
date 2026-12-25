# Native4 terminal checkpoint

**Result:** all 7 targets passed strict Lean build, official replay of the unchanged object, plus imported-endpoint audit. The exact subsequent intake contains **169 accepted source/object pairs**: 162 reused inputs plus 7 completed targets.

The targets comprise 6 proof modules with 15 audited endpoints plus 1 literal-data module with zero mathematical endpoints. The original Depth2 source `0774f49dca6f1cfadfc37f778c6ee0ccc9b7221d6bc716508068d63351eebf74` passed unchanged. Literal factoring was ineligible; it was not invoked.

## Exact mathematical scope

The accepted production leaves establish these unconditional ranges:

- `ValidRange EightBulkDepthTwoProduction.sourceCheck 0 64`.
- `ValidRange EightBulkDepthTwoProduction.retainedCheck 0 64`.

The source predicate checks complete candidateSuccessors obligations using the same certified rank at both endpoints. The retained predicate checks the retained lookup inverse. These are actual production checks, without a saved-CSR completeness assumption.

At this checkpoint, the complete source range [0, 219488), complete retained inverse range [0, 4156), remaining depth3-through-depth7 finite obligations, plus concrete HeadRigid 7 remain pending. The accepted generic assembly retains its finite-certificate premises. **P196 remains undecided.**

## Original execution provenance

- Native run: `e8-native-0004`.
- Original source commit: `ca4394844394286abb5daa162452886132d84eeb`.
- Original source tree: `450b05d9826da75ecf5bc3f225b8204f85588254`.
- Original source-plan SHA256: `969ba87ecb88ee6b04fb5ff04694beb5311d8fcf1261c3aede21779ecef42f0a`.
- Native-context SHA256: `ab3c76ec45e0ad224848a1ad18ae23039e3385799ed491e93e9f5c501b974d1f`.
- Terminal execution SHA256: `2f18ac4a41bb02c4eafdb38a8ccfe21f20ffe13974f828d5a4c366c3fa64c998`.
- Gate file-manifest SHA256: `600bffdeaf20b7192979a39f19583920122d68b3503e40355f498776e6016b16`.

The original terminal packet is retained byte-for-byte in four parts. This checkpoint copies existing result bytes; it does not rerun a proof gate, import recovery, graph query, or finite predicate.

## Accepted targets

| Module | Audited endpoints |
| --- | ---: |
| `P196.RetainedIntervalTreeSound` | 3 |
| `P196.NeutralNineCap.EightBulkRetainedTreeDomain` | 2 |
| `P196.NeutralNineCap.EightBulkHeadRigidityAssembly` | 2 |
| `P196.NeutralNineCap.RankDataRecovered.Depth2` | 0 |
| `P196.NeutralNineCap.EightBulkDepthTwoProduction` | 6 |
| `P196.NeutralNineCap.DepthTwoProduction.Source000000Count000064` | 1 |
| `P196.NeutralNineCap.DepthTwoProduction.Retained000000Count000064` | 1 |

[SUMMARY.json](SUMMARY.json) records all source/object SHA256s, exact endpoint names, axioms, original receipt hashes, stage exits, plus timings. Original receipts are in [receipts](receipts); the reconstructed ZIP retains complete logs, source packet, objects, plus the original full gate manifest.

## Byte-exact reconstruction

Read [ARCHIVE_PARTS.json](ARCHIVE_PARTS.json). Concatenate `native_result.zip.part001` through `native_result.zip.part004` in listed order. Require exactly **16,266,595 bytes**, SHA256:

`94748fdc3677366b475d82b5ffd21a362a39b9a67fc47834aacb1cba5842ed0a`

Check per-part sizes, offsets, SHA256s, plus Git blob IDs before concatenation. The archive container was not regenerated. [transport_artifact.json](transport_artifact.json), [PACKER_RECEIPT.json](PACKER_RECEIPT.json), plus [PACKET_FILES.json](PACKET_FILES.json) preserve original bindings.

## Exact accepted intake

The unchanged intake files are in [intake169](intake169):

| File | SHA256 |
| --- | --- |
| [intake_receipt.json](intake169/intake_receipt.json) | `eccf177c4e1c16458dfafdffc667783afe49f554e7b62ebad7de5dd13bdf8600` |
| [modules.json](intake169/modules.json) | `eb0df4bbfa2f1c6bffdcc14cda1b42e2351f3ea0201847fc43963a37c9f89f03` |
| [source_pins.json](intake169/source_pins.json) | `529ea2387811356b85a8e74754afb6296bfc7aae6ac925d37452fe7125e794dc` |

The native proof commit is distinct from this publication commit. The earlier [three-target snapshot](../accepted-targets0-2) remains historical, unchanged. Original pending classification strings remain verbatim provenance; the terminal receipt status fields establish completed outcomes.
