# Exact terminal CI bootstrap successor

Status: REVIEW_ONLY. No activation, rerun, host action, provider action or native action occurred in preparing this candidate.

## Original result

Run52758636638 at9795737bdcf824034d0bcdc964fc3be58e5ae5e6 failed in the workflow bootstrap with AssertionError: guard.py. Its maintenance controller, mandatory Python tests, catalog checks, runtime restoration, import-cache builds and native stages were not entered. The native job is actually SKIPPED. The complete original25,166-byte job log and run/job/artifact metadata are frozen in evidence map ee95910f2eee71fd8d0a6a08c830078fd527d1d3. Artifact18244580933 is327bytes and has not been downloaded; no member bytes or controller RESULT are fabricated.

## Exact correction

The sole changed tree path is .github/workflows/p196-terminal-three.yml. Lines65 and140 replace the two obsolete guard SHA256 literals with the exact already-reviewed guard hash4db912559a0058db6a3d4b880a4a6040a99bce38798e36ff2d0b908842b03e1a. Line49 changes only the maintenance checkout from depth1 to depth8. The native sparse checkout stays depth1. Applying the exact inverse recovers every original workflow byte. The original archived workflow.yml.txt remains an immutable historical input, separately pinned; the active workflow raw bytes are bound to the new pin in the activation.

## Bounded ancestry

The candidate's sole parent is9795737b, whose actual sole parent is the frozen catalog snapshotcf4728. Three commits therefore suffice for this exact chain; eight is a finite shallow bound with margin. The existing catalog merge-base --is-ancestor check is unchanged. There is no unbounded history fetch or ancestry waiver.

## Retained gates and identities

The selected guard, five maintenance inputs,607 original source identities/statuses, other61 execution-file rows, ten policy rows, three new Lean targets,22 exact inherited dependency sources, runtime, resource limits and twelve target actions remain literal. Python tests and all required maintenance must actually pass before native readiness. Any real generated-output delta remains blocking and must be exported as an actual patch. No old failed or unknown run is retried.

## Review and activation

The current detached manifest is review-only. A genuine narrow independent PASS may authorize changing only mode, independent_control_review and activation_scope in a final manifest while retaining the same candidate tree, sole parent, base and event.before. Root alone owns the normal forward temporary-ref update. All artifacts here are exact Git blobs; no self commit hash is embedded in the manifest.

## Validation

The reproducible JavaScript checker executed103 checks with0 failures against complete workflow/guard/activation bodies, actual original run/log metadata and actual Git commit/compare metadata. This is source-and-metadata validation, not Python/YAML/maintenance/native execution. The selected leaf's mode100644 and exact blob identity were also read from its actual three-level Git tree path.
