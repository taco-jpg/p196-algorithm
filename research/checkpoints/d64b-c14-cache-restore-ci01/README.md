# C14 exact successful-cache restoration — inert CI proposal

This distinct CI case restores a previously checked cache. It selects 128 exact source modules, reuses 82 retained object bodies from 12 immutable packs, and permits at most 46 reconstruction calls for sources with complete recorded successful results. It gives zero new mathematical credit.

The three uncompiled leaves InnerFour, C14Phase44BoundaryTails and C14Phase45No84312 are excluded. No failed or unknown source body is selected for reconstruction. The earlier CI3 plan remains unchanged.

## Authority and required result

The known-success proposal is 605673682a7be860795aabb4c75b41b70829f15b. Each reconstruction row binds its unchanged source, original successful raw result, complete compiler log, observed audits and original object identity. The No45 record is explicitly an embedded aggregate result row; it is not presented as a standalone historical raw file.

The prior-output map replaces CI02's single Phase17 prior-object field. A reconstructed object counts as restored only after Lean returns zero, the complete expected audits and markers pass, and the object matches its previous byte length, SHA256 and Git blob identity. The runner stops at the first compiler, audit or identity failure. It never updates an expected identity or retries a target.

All 231 source-declared audits are required under their exact observed fully qualified names. They include 66 audits of existing original-Q endpoints and 20 literal completion markers. These are repeated checks for byte restoration, not new endpoints.

## Source paths and cache reuse

All 128 source bodies, module-relative paths, import lists and topological order are unchanged. Five controlled, initially absent source-root aliases point to the single materialized source tree. Each of the 46 calls uses its recorded original absolute source filename and --root. The workflow creates only the empty /workspace/library-files and /workspace/scratch parent directories needed for those aliases. Existing paths fail closed.

The 82 retained modules are copied byte-exact and never compiled. Before each reconstruction, every imported P196 object is checked against its expected bytes in the current build. There is no missing-cache fallback.

## Limits

Every compiler process retains one thread, an 8 GiB address-space limit, a 1200-second CPU limit, a 1200-second wall limit and a zero core-file limit. Source options remain unchanged.

The compiler workflow step is limited to 145 minutes and the complete job to 175 minutes. These whole-run limits are intentionally shorter than 46 times the per-file wall limit, which would be 920 minutes. They do not guarantee all 46 calls will fit. The saved historical durations total 548.6655625119929 seconds, approximately 9.14 minutes, with the largest recorded call about 145.26 seconds. These are historical observations, not a prediction or a new timing measurement. A job interruption must be reconciled from its saved dispatch and output evidence; it does not authorize an unchanged retry.

## Preservation

The executed CI02 preservation design is retained: full source/control/dispatch/raw/log/audit records; raw object bytes saved before audits; clean and quarantined objects kept separately; partial successes preserved; collector and artifact upload run on failure as well as success. The collector emits a small exact envelope pointer rather than a large inline base64 payload. The full envelope and object parts remain in the artifact and the immutable Git publisher.

The publisher can only create immutable Git blobs. Its token is supplied only to that step and is never printed. It cannot change refs or execute proof sources. The create cap is 512, dimensioned for 46 reconstructed outputs; the per-blob cap remains 2,000,000 bytes. The existing 64 MiB envelope limit, 128 MiB per-file limit, 512 MiB evidence-set limit and no-retry behavior are unchanged. Exceeding a bound is preserved as a failure without truncating the existing evidence files.

Every successful published reconstructed object records its prior identity and zero new mathematical credit. An object that fails the identity gate remains quarantined or raw preservation only.

## Review and activation

This bundle is inert. It contains no executable Root release, candidate commit, branch activation or job dispatch. Root owns the actual parent/tree review, all inherited workflow selectors, exact independent runtime peer, fresh guards, unique durable intent and the single branch trigger.

The intended branch is research/d64b-c14-cache-restore-ci01; the proposed workflow is specific to that branch and push attempt 1. Main and active Lean sources are not edited by this bundle. Physical staging is pending while the host is offline.
