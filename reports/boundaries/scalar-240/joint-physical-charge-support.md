# Same-tuple physical carry and alternating-charge support

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source 83b1275926723d001fe6e42eb06e7ce9e1c7ba78. P196 remains unresolved.

The actual original clock-zero edge supplies all eight physical fields, both boundary carries and the complete ordered source residue. The same tuple supplies both transitions. All fields in supplied domains survive complete support. No clock-one440 relation, JavaScript correspondence or cap existence is asserted.

Current modules: `P196.Boundaries.Scalar240.Core.JointPhysical`, `P196.Boundaries.Scalar240.Charges.JointChargeSupport`.

Historical source identities: P196.W20ScalarT240.JointPhysical, P196.W20ScalarT240.JointChargeSupport. The passed [canonical receipt](joint-physical-charge-support/evidence/verification.json) records exact source83b1275926723d001fe6e42eb06e7ce9e1c7ba78. Existing foundational proofs are reused unchanged. Coordination: issue481/8024370154 and8024540997.

The shared frozen-input provenance and ten-direct/seven-downstream distinction are maintained in the [row239 certificate report](frozen-row239-joint-certificate.md). They do not enlarge this module's theorem scope.


Current follow-through: [W20Row239Downstream](closing-edge-downstream-exclusions.md) now proves the seven downstream exclusions under exactly capsB 23 rows=true and Row239Application.DomainsFit rows. Together with the ten direct closing-edge cuts, all17 measured deletions have conditional physical formalizations. Frozen masks remain explicit hypotheses; producer compatibility, external JavaScript/serialization provenance and clock-one440 support are separate.