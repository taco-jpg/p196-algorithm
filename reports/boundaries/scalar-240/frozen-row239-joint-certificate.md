# Frozen row239 joint44 certificate and physical application

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source 83b1275926723d001fe6e42eb06e7ce9e1c7ba78. P196 remains unresolved.

Current follow-up: [W20Row239Downstream](closing-edge-downstream-exclusions.md) now formally proves the seven additional downstream exclusions under `capsB 23 rows = true` and this certificate's unchanged frozen `DomainsFit` premise. It does not assert that a later search cursor satisfies those masks. The original ten-exclusion certificate scope and its then-computational downstream status below are retained as the earlier publication record.

## Original certificate scope

Historical scope note (retained): Exact23 by8 input masks,46 checked forward/backward steps,184 output masks and ten direct exclusions. Accepted capsB23 plus explicit frozen-domain membership implies exclusions at actual row0 coefficients8 and9. Seven downstream physical-propagation deletions remain computational evidence. No branch search or global domain hypothesis.

Current follow-through: [W20Row239Downstream](closing-edge-downstream-exclusions.md) now proves the seven downstream exclusions under exactly capsB 23 rows=true and Row239Application.DomainsFit rows. Together with the ten direct closing-edge cuts, all17 measured deletions have conditional physical formalizations. Frozen masks remain explicit hypotheses; producer compatibility, external JavaScript/serialization provenance and clock-one440 support are separate.

Sources: P196.ScalarCapChecks240.Row239JointCertificate, P196.W20ScalarT240.Row239Application. The passed [canonical receipt](../../research/W20Joint44/verification.json) records exact source83b1275926723d001fe6e42eb06e7ce9e1c7ba78. Existing foundational proofs are reused unchanged. Coordination: issue481/8024370154 and8024540997.

The computational input is frozen35434c6b, with complete code/data at8b77db37fbf7375a826102b3a07f01430f1fb125. No DFS, production mutation or complete cap witness. The17-value experiment includes ten direct target exclusions and seven downstream values outside this finite certificate.

## Reproduce the retained certificate source

The [current subject reproducer](../../../reproduction/scalar-cap-240/reproduce_frozen_row239.py) invokes the unchanged [historical generator](../../research/W20Joint44/build_certificate.py) with its committed [frozen input](../../research/W20Joint44/input-row239.json). It requires a new explicit scratch destination, verifies the original source hash, and rebinds only the exact old import to the current Lean package:

```bash
python3 reproduction/scalar-cap-240/reproduce_frozen_row239.py --output-dir /tmp/p196-row239-reproduction
cmp /tmp/p196-row239-reproduction/P196/ScalarCapChecks240/Row239JointCertificate.lean lean/P196/ScalarCapChecks240/Row239JointCertificate.lean
```

This regeneration was checked to reproduce the retained canonical source exactly, SHA256 `5177da896be6fa9c81edad408af8f884367ae3035cb428922c4087939d3a8130`, from input SHA256 `8e27f6a69df57471d0a18edb29016975dbfbb7be69983ce6cbf85f240750c975`. The current import-rebound source has SHA256 `70f3953ef8cbf2ba1a4632a259029a5d629f58228402ab55249e3dd19d5f05dd`; the historical source and current-source receipt are kept separately. It does not compile Lean or repeat the constructor search. The [historical precompile manifest](../../research/W20Joint44/precompile-manifest.json) keeps its original scratch names and uncompiled status; the checkpoint auditor resolves both original hashes to the retained input/source. Current compilation is documented separately by the [canonical receipt](../../research/W20Joint44/verification.json).
