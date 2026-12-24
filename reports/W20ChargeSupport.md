# Ordered modulo-eleven support for original W20 rows

Status: LEAN-VERIFIED. Compilation, official kernel replay and endpoint axiom audit passed for source 7672a15e0cf938f42ab035e22fa623b770ed004a. P196 remains unresolved.

The concrete ordered transition carries prefix residue r to (r+q)%11 at even coefficient positions and (r+10*q)%11 at odd positions. Both start residue0 and the actual complete-row charge are retained. The supplied row follows one common sequence of prefix residues; the inherited forward/backward support therefore retains all of its coefficients.

ChargeSupport.coefficient_path, coefficient_boundaries_survive and coefficient_value_survives state this for any supplied complete row and domains containing its actual values. caps_charge_boundaries_survive and caps_coefficient_value_survives bind the result to the exact original capsB, actual independent row t<240, original coefficient order, and width-parity charge. Four public prefix facts expose the same proof for a later joint carry/charge consumer.

The generic support proof is the unchanged N228OddRowSupport.Paths from d64b, issue481/8022504958. Its dependency N228OddCellJoin.Basic is unchanged source992ddcfae97d1f8770b1bc7e2b801988d113090c6efa6e29c109715aaf04732a from476/8021513351. Their canonical intake recovers an established dependency closure; it does not claim new generic mathematics.

Historical scope note (retained): The disposable controls at8b77db37fbf7375a826102b3a07f01430f1fb125 measured zero standalone11-state pruning at root and the frozen35434 cursor. The separate joint44 experiment removed17 values/5 variables after physical propagation. That is computational evidence and is NOT certified by this standalone theorem. That checkpoint preceded the later [clock-zero same-tuple binder](W20JointChargeSupport.md) 和 [width23 row239 certificate](W20Row239Certificate.md). They now prove the ten direct target exclusions under explicit frozen-domain membership; seven downstream propagation deletions, clock-one440 support 和 JavaScript correspondence remain separate. No DFS or live constructor mutation occurred.

Current follow-through: [W20Row239Downstream](W20Row239Downstream.md) now proves the seven downstream exclusions under exactly capsB 23 rows=true 和 Row239Application.DomainsFit rows. Together with the ten direct closing-edge cuts, all17 measured deletions have conditional physical formalizations. Frozen masks remain explicit hypotheses; producer compatibility, external JavaScript/serialization provenance 和 clock-one440 support are separate.

Actual source is lean/P196/W20ScalarT240/ChargeSupport.lean. The passed [complete receipt](research/W20ChargeSupport/verification.json) preserves exact source 和 registered endpoint audits. Issue481/8024370154 records the exact application and ownership.
