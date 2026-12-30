# Frozen z4, z5, z7, z9 and Phase27 verification

This temporary CI packet verifies exactly 218 new Lean modules. It contains the 160 reviewed z4/z5/z7 sources, the 54 reviewed z9 sources plus their three pending suppliers, and the separately reviewed `Terminal20TwelvePhase27Guard`. The thin guard wrapper and later research modules are excluded.

The exact subject order, source identities, printed declarations and import graph are in [RESTORATION.json](gate/RESTORATION.json). The graph has 450 modules: 218 subjects and 232 previously produced original imports, split into 112 accepted-foundation objects and 120 other retained originals. All 424 requested axiom declarations belong to the selected subjects. The checkpoint base is CP128; the later Phase27Guard packet has separate provenance.

## Verification boundary

The controller restores original object bytes and invokes the pinned Lean 4.19.0 compiler only for the selected new subjects. The six earlier official successes are authenticated with their original costs and printed axioms, restored unchanged, and excluded from compilation. Other retained objects keep their existing provenance qualifications. In particular, the three additional local originals retain their unauthenticated-local-distribution qualification.

The latest two official successes have complete selected raw-object custody. Their data-only reader was cancelled after emitting those selected bytes, and only six of twenty opaque ZIP parts were retained. The packet preserves that qualification and does not request another original archive acquisition.

This packet does not change the accepted ledger, reclassify historical acceptance, or establish a whole-paper result. The initial labeled local invocation remains an unknown historical outcome, distinct from its later successful official verification.

## Fixed execution and retention

All 37 synthetic controller cases must pass before restoration or subject compilation. Each subject retains the existing 1,200-second, 6 GiB, one-thread limits, with a 32 MiB process-log bound and a 64 MiB output-file bound. The controller has a 185-minute outer limit and the job has a 200-minute limit. Failed subjects block only their dependent selected subjects.

Successful raw outputs are copied into evidence before printed-axiom acceptance is evaluated. Complete stdout, stderr, process receipts, source bytes and original output files remain in the artifact on every exit. Inline copies use the existing per-file bounds plus aggregate raw-byte caps of 4 MiB for stdout/stderr and 2 MiB for object envelopes. Exceeding an inline cap leaves the complete file in the artifact and records that qualification; it never causes a second compilation or serialization.

The source stage is inert. Activation is a separately checked child changing only the `ready` literal in [INPUTS.json](gate/INPUTS.json) and the corresponding workflow digest. The workflow is push-only on its dedicated temporary branch and rejects repeated run attempts. There is no automatic reference or ledger publication.
