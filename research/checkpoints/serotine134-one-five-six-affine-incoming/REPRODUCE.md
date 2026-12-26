# Reproduce the bounded source checks

Run `node reproduce_source_packet.mjs` from this directory. It verifies the bundled UTF-8 source, audit, complete accepted donor blocks, saved acceptance identity, full API, source assembly and retained scope, then requires the exact serialized117-check result and all file identities. It does not execute Lean or the diagnostic.

The separately saved new-only arithmetic diagnostic is reproducible with `node diagnose_new_scalars.mjs`. It enumerates only the new second/third cells and new center-parity statement. It ran exactly once during this preparation:840 assignments,41 antecedents,zero failures. The normal source reproducer does not rerun it. No accepted source proof or old scalar diagnostic is evaluated by either artifact.

All source parsing, strict Lean compilation, official replay and complete native imported-type audit remain pending. Publication is an immutable research checkpoint, not activation or a main-branch/catalog update.
