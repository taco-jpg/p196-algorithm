# Exact224 object reuse and proof-only first-target repair

Status: prepared source controls only. No controller runtime or gate activation has occurred from this package.

The original run51625073483 restored all85 absent original accepted objects with exact hashes (receipt7cbfa566). The first new target then failed; no new target was accepted. Artifact17784667000 contains all224 original accepted source/object pairs.

This controller extracts only the224 pinned pairs and preserves the original plan, restoration receipt, failed gate receipt, and failed source/log unchanged under prior/. A separate intake.json records zero accepted-source compilation and zero accepted-object replay. There is no restore mode.

The immutable original17 manifest and33-endpoint registry remain unchanged. Exactly one overlay is allowed: 7185 to58c7, replacing the hright proof's final simp with exact List.take_left. All other16 source files are copied unchanged from the prior artifact. The reviewed overlay is pinned to commit6ed558c09c68bb81c293030e1c17b25523f2c891.

The exact original build.py28f90 is unchanged. New targets compile, replay with the official checker, and receive a separate exact imported-endpoint axiom audit. The limits remain1200seconds and8GiB.

If a target fails, its original source snapshot, receipts and logs remain intact. Any produced object is moved outside LEAN_PATH into a quarantine directory and is never placed in the accepted dependency set. Later targets with missing accepted imports are blocked; independent targets continue. The complete gate succeeds only if all17 modules and33 endpoint audits pass.

Preparation:
python3 reuse_runner.py prepare --prior-artifact ORIGINAL.zip --overlay ROOT_REVIEWED_OVERLAY.lean.txt --work NEW_EMPTY_DIRECTORY --lean EXACT_LEAN --checker EXACT_CHECKER

New proofs:
python3 reuse_runner.py targets --work NEW_EMPTY_DIRECTORY --plan-sha256 SHA_PRINTED_BY_PREPARE

Root owns activation. Upload the whole work directory even on failure. Preserve intake.json separately from the unchanged prior/restoration_receipt.json. Do not copy quarantined objects into any accepted closure.
