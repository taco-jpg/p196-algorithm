# Frozen row239 joint44 certificate and physical application

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source 83b1275926723d001fe6e42eb06e7ce9e1c7ba78. P196 remains unresolved.

Current follow-up: [W20Row239Downstream](closing-edge-downstream-exclusions.md) now formally proves the seven additional downstream exclusions under `capsB 23 rows = true` and this certificate's unchanged frozen `DomainsFit` premise. It does not assert that a later search cursor satisfies those masks. The original ten-exclusion certificate scope and its then-computational downstream status below are retained as the earlier publication record.

## Original certificate scope

Historical scope note (retained): Exact23 by8 input masks,46 checked forward/backward steps,184 output masks and ten direct exclusions. Accepted capsB23 plus explicit frozen-domain membership implies exclusions at actual row0 coefficients8 and9. Seven downstream physical-propagation deletions remain computational evidence. No branch search or global domain hypothesis.

Current follow-through: [W20Row239Downstream](closing-edge-downstream-exclusions.md) now proves the seven downstream exclusions under exactly capsB 23 rows=true and Row239Application.DomainsFit rows. Together with the ten direct closing-edge cuts, all17 measured deletions have conditional physical formalizations. Frozen masks remain explicit hypotheses; producer compatibility, external JavaScript/serialization provenance and clock-one440 support are separate.

Current modules: `P196.Boundaries.Scalar240.ClosingEdge239.Row239JointCertificate`, `P196.Boundaries.Scalar240.ClosingEdge239.Row239Application`.

Historical source identities: P196.W20ScalarT240.Row239JointCertificate, P196.W20ScalarT240.Row239Application. The passed [canonical receipt](joint-physical-charge-support/evidence/verification.json) records exact source83b1275926723d001fe6e42eb06e7ce9e1c7ba78. Existing foundational proofs are reused unchanged. Coordination: issue481/8024370154 and8024540997.

The computational input is frozen35434c6b, with complete code/data at8b77db37fbf7375a826102b3a07f01430f1fb125. No DFS, production mutation or complete cap witness. The17-value experiment includes ten direct target exclusions and seven downstream values outside this finite certificate.

## Reproduce the retained certificate source

The [generator](joint-physical-charge-support/evidence/build_certificate.py) uses the committed [frozen input](joint-physical-charge-support/evidence/input-row239.json) and requires an explicit scratch destination:

```bash
python3 reports/boundaries/scalar-240/joint-physical-charge-support/evidence/build_certificate.py --output-dir /tmp/p196-row239-reproduction
cmp /tmp/p196-row239-reproduction/P196/Boundaries/Scalar240/ClosingEdge239/Row239JointCertificate.lean lean/P196/Boundaries/Scalar240/ClosingEdge239/Row239JointCertificate.lean
```

This regeneration reproduces the current subject-path certificate exactly, SHA256 `6237fc55137c321110471538c2d0e2864c2fb7173d70564fb7c60be5dd441183`, from input SHA256 `8e27f6a69df57471d0a18edb29016975dbfbb7be69983ce6cbf85f240750c975`. The earlier SHA256 `5177da896be6fa9c81edad408af8f884367ae3035cb428922c4087939d3a8130` identifies the retained original-module version; reversing only the `JointChargeSupport` import relocation recovers that digest. It does not compile Lean or repeat the constructor search. The [historical precompile manifest](joint-physical-charge-support/evidence/precompile-manifest.json) keeps its original scratch names and uncompiled status; the checkpoint auditor resolves both original hashes to the retained input/source. The [canonical receipt](joint-physical-charge-support/evidence/verification.json) retains compilation of its recorded source revision. Verification of the current subject-path source remains a separate source-bound obligation.
