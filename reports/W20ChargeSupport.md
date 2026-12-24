# Ordered modulo-eleven support for original W20 rows

Status: LEAN-VERIFIED. Compilation, official kernel replay and endpoint axiom audit passed for source 7672a15e0cf938f42ab035e22fa623b770ed004a. P196 remains unresolved.

Current follow-up: the physical binder and frozen finite application described below as separate work are now verified in [W20JointChargeSupport](W20JointChargeSupport.md) and [W20Row239Certificate](W20Row239Certificate.md). Their exact clock-zero/frozen-domain premises remain separate from this standalone row-support theorem. The [downstream extension](W20Row239Downstream.md) now also certifies the seven additional deletions under the same original frozen-domain premises, completing that conditional 17-deletion interpretation. It does not assert applicability to a later incompatible cursor.

The concrete ordered transition carries prefix residue r to (r+q)%11 at even coefficient positions and (r+10*q)%11 at odd positions. Both start residue0 and the actual complete-row charge are retained. The supplied row follows one common sequence of prefix residues; the inherited forward/backward support therefore retains all of its coefficients.

ChargeSupport.coefficient_path, coefficient_boundaries_survive and coefficient_value_survives state this for any supplied complete row and domains containing its actual values. caps_charge_boundaries_survive and caps_coefficient_value_survives bind the result to the exact original capsB, actual independent row t<240, original coefficient order, and width-parity charge. Four public prefix facts expose the same proof for a later joint carry/charge consumer.

The generic support proof is the unchanged N228OddRowSupport.Paths from d64b, issue481/8022504958. Its dependency N228OddCellJoin.Basic is unchanged source992ddcfae97d1f8770b1bc7e2b801988d113090c6efa6e29c109715aaf04732a from476/8021513351. Their canonical intake recovers an established dependency closure; it does not claim new generic mathematics.

The disposable controls at8b77db37fbf7375a826102b3a07f01430f1fb125 measured zero standalone11-state pruning at root and the frozen35434 cursor. The separate joint44 experiment removed17 values/5 variables after physical propagation. That is computational evidence and is NOT certified by this standalone theorem. A same-tuple physical binder and frozen finite application certificate remain separate work. No DFS or live constructor mutation occurred.

Actual source is lean/P196/W20ScalarT240/ChargeSupport.lean. The complete receipt is reports/research/W20ChargeSupport/verification.json after a successful gate. Issue481/8024370154 records the exact application and ownership.
