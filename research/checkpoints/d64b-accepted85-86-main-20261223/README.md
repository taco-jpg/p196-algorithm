# Accepted closing-prefix sources: main integration

This package integrates exact, already accepted mathematical sources from the Phase55,
Frozen25 and Frozen107 packages into current main. It adds forty missing Lean files and
eight original registry fragments. The imported closure has 133 modules: the other
ninety-three source files are byte-identical to the pinned current-main baseline.

The unchanged changed-only verifier selects forty modules and audits 122 endpoint
entries across eight projects. The gate records the actual fresh/reused replay partition,
the ledger before execution, the official checker keys and every requested axiom audit.
No previous replay partition is assumed. The resource limits remain 8 GiB and twenty
minutes per Lean process, with one build/replay worker and one module per replay batch.

The prior accepted packages prove necessary same-word closing constraints and local
exclusions for leading prefixes 85 and 86. Phase55 excludes the two documented phase56
prefixes. They do not prove a whole-prefix85/86 exclusion or original196 reachability.
No model, solver, exploratory predicate, original query, or cursor continuation is part
of this integration. Source-only later drafts are outside this package.

`accepted_components.json` binds the prior accepted records. `ci/verification_inputs.json`
binds the sources, registries, current tools and resource identities. New integration
success is established only by its completed canonical report and source-bound receipt;
this prepared package does not claim that the integration has already passed.

Catalog files are generated solely by `tools/research_catalog.py`. Their staging and
conflict allowlist uses `research_catalog.OUTPUTS`. Main publication requires successful
catalog, reference, checkpoint, preservation, documentation-language and changed-only
proof gates, followed by reconciliation with the current main tip. No force update or
history rewrite is permitted. The isolated remote branch is temporary CI infrastructure.
