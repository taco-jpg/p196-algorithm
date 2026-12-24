# Canonical interval transport subject candidate

This inactive packet adjusts the two accepted generic transport endpoints for the concrete subject migration. It preserves the original accepted source under `original/` 和 the immutable earlier packet at `e57e2681dcc6b703f5907e95185ab935f1e0e6fb`.

`source/CanonicalIntervalValue.lean.txt` differs only in its first two import module tokens. `source-import-only.diff` makes that change explicit. Namespace, endpoint names, statements, proofs, comments, 和 all remaining source bytes are unchanged. The proposed active module is `P196.DigitCarry.CanonicalIntervalValue`; the historical registry key remains `CanonicalIntervalValueR70`. Physical source, registry, result-note, 和 report paths describe the mathematical subject.

`canonical-generic2-subject.patch` adds exactly the four files identified in `INTEGRATION_PACKET.json`. It modifies no existing source, verifier, Lake setting, or toolchain. `STATIC_REVIEW.json` records only the read-only structural checks performed here. The complete original scoped acceptance 和 exact migration identities are retained in `evidence/`.

The old scoped run remains the only accepted native result for this module. New canonical compilation, same-object official replay, imported endpoint axioms, catalog regeneration, 和 maintenance checks remain pending under the existing integration owner. The subject migration itself has no native acceptance in the reviewed manifest. The local migration commit was unavailable through GitHub at review time; no remote publication or whole-project success is inferred.

Run the evidence-only static review with `python3 verify_packet.py`. This script never launches Lean or a kernel checker. The packet remains excluded from the active Lean tree because all source copies end in `.lean.txt`.
