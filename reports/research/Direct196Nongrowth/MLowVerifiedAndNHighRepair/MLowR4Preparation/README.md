# MLow R4 — disabled recorded-stop correction

Selected controller: f9f6baa7a3ebeaa0e46da2c17a6c8e393cc13e4d. Selected plan: 0c733c2d3f9cdeff16526b3173f1a0e569bc7190.

This successor addresses the independently reproduced ML04 cleanup-entry signal path. SIGINT/SIGTERM record a request without raising. At-most50ms waits observe that request. Every observed child reaches retained-PGID cleanup; final group SIGKILL is attempted even after leader exit. Requests remain recorded through cleanup and durable accounting. Group exhaustion is not asserted by the signal attempt.

The complete inverse restores exact99b644/a411. Full source/audit/object identities, requested240/120 stages, resources, old charges and unallocated additional360 remain unchanged. The first generated plan mistakenly iterated a dictionary-valued repair history; its exact bytes, builder and records remain in history, and METADATA_CORRECTION.json records the metadata-only fix. The controller was constructed once.

Focused author validation:57 checks and6 isolated pure helper cases, one comparison. No controller import, prepare/run call, real process/signal, native execution or previous78/28 comparison replay. Independent review, genuine365 allocation and current Root activation remain required.
