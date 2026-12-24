# K1 steady-carry finite gate

Source-only controller and workflow. No Lean compiler, checker, controller, workflow, or remote activation has been run by the preparing subagent. The controller has passed Python AST parsing; independent source review is separate from native acceptance.

## Immutable mathematical scope

Two new roots, with 18 registered endpoints:

- `P196.K1Finite.PeriodicComplementCarries`: 8 endpoints, 9 explicit imported examples (one exposes the exact original two-pass `carryIn` definition).
- `P196.K1Finite.StoredComplementCarries`: 10 endpoints, 10 explicit imported examples.

The registry is `K1SteadyComplement.json`. Both audits print exactly their registered endpoint axioms and retain explicit theorem types. No linter is disabled. All sources are pinned through `source_manifest.json`, which records the exact closed 51-module import graph. The previously accepted six K1 modules and their 36 new endpoints remain unchanged. The scope is coefficient rows, the original two-pass periodic carry, and overflow preservation; it does not assert a physical-centre realization or resolve P196.

The canonical changed baseline is `a820aaed07e4bd31dfc903f1cc07e55c4c4ee275`. The controller requires exactly two active new Lean modules and one new registry fragment relative to that baseline. It pins and preserves the original verifier, Lean source scanner, Lake configuration, runtime toolchain, legacy registry, existing K1 fragments, and canonical workflow. Existing reverse importers of the two new roots are forbidden because they would expand canonical scope.

## Accepted products and prerequisites

The permanent six-K1 product archive is bound to the actual product recovery run `51661715647`, actual proof run `51660873981`, and its exact receipts. All 42 generated facets, six source bindings, and six official accepted keys are checked. No six-K1 compilation or replay is scheduled.

The separate 43-module prerequisite partition is fixed by `recovered_dependency_inputs.json`:

- 11 complete sets: ten actual fresh peer57 official acceptances, plus the original accepted `IncomingCarry` object/trace with its actual exported generated-C companions.
- 5 partial accepted sets.
- 27 absent sets.

The first Lake native guard is `lake --no-build build` for the dependency-closed six K1 modules. All 17 complete sets are byte-checked and protected from recompilation from intake onward. The collective all-49-dependency freshness guard runs after the missing prerequisite facets have been reconstructed and checks every old import. A freshness failure never authorizes rebuilding a protected import.

Only actually missing prerequisite products are reconstructed, in the pinned topological order. Before each target, its direct P196 imports must already have actual acceptance and pass `lake --no-build`. The module is then requested once with `lake build <module>`. All seven actual facets must exist afterward. Source pins and already accepted facets are rechecked.

When the regenerated toolchain/object/trace key equals a pinned actual historical acceptance, that acceptance is reused. When it differs, the controller invokes the pinned official checker exactly once for that target. The required official source commit is `e11f65c651edd58d68ba260015d2bfde5102cd7f`; the actual binary SHA256 is `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`. A successful raw log, zero exit, no timeout/interruption, and unchanged before/after actual facets are required before writing the regenerated key to the canonical ledger. This is prerequisite recovery, with no new mathematical credit.

The direct prerequisite replay intentionally does not call `tools/verify.py`: that script's canonical loop retries failed chunks, conflicting with the one-attempt prerequisite rule. The new two-root proof uses the original canonical verifier unchanged.

## Serialization, limits and evidence

All native stages use the already accepted gate helper's caps: one CPU, one Lean thread, 1,200 seconds wall and CPU limit per stage, 8 GiB address-space limit, and 64 MiB stack. The entire prerequisite worker is one such stage. Its descendants retain the worker's process group, allowing the outer helper to terminate every descendant. No nested new sessions or native parallelism are used.

Stages are rules, protected freshness, bounded prerequisites, all-dependency freshness, strict new-source build, original canonical changed verification, and the two strict imported type/axiom audits. The new-source build uses `lake --wfail`; explicit audits use `-DwarningAsError=true`. Canonical module count must be 2, endpoint count 18, and allowed axioms exactly within `propext`, `Classical.choice`, `Quot.sound`.

Each successful reconstructed module is immediately preserved with its actual build log and receipt. A successful replay is recorded before seeding the ledger or moving on. Repeated gates recognize exact preserved products and acceptance receipts before considering any old partial-carrier restoration. A resumed build-only checkpoint must also pass its own `lake --no-build` freshness check before a pending official replay. A prior failed/interrupted replay for the same key stops for explicit investigation rather than silently replaying again. A new-module ledger key without its preserved actual acceptance evidence likewise stops before a duplicate replay.

Every outcome preserves actual available source, all seven facets per module, ledger, audits, raw logs, canonical reports, prerequisite receipts, and input ZIPs. Partial new canonical acceptance is cached even if another module or audit fails. The workflow always uploads evidence and saves actual Lake progress. Native paths additionally have non-hidden `lake/` artifact aliases to avoid the previous upload omission.

## Activation inputs

The root agent owns activation on the sole finite verification branch. The workflow file is `carry_workflow.yml`; it replaces the previously active finite-branch workflow, rather than creating a competing same-branch native job. It must be installed with the controller and frozen audits under `research/checkpoints/serotine68-k1-parityflip/carry/`, the registry under `lean/registry.d/`, and exactly the two new roots under `lean/P196/K1Finite/`.

The existing original `run_gate.py` and `centre_run_gate.py` remain under the parent checkpoint directory with their original pinned bytes. Their source is imported only for the already accepted limit, hashing, process-group, and axiom-output utilities. The canonical verifier is never imported as Python because it has top-level execution.

Both permanent input manifests must be available: `accepted/products/PARTS.json` (six K1 products) and `carry/inputs/PARTS.json` (selected old dependency products). The already missed original full cache is not retried. Only the carry-progress cache is restored. Source checkpoint `0be11ec695f68eb530534075448343b4d70a39f7` holds the frozen carry source and selected dependency carrier; `d9bf57e25ddc1cdd8bd6e79595f21fd6ebf5619d` holds the permanent six-K1 product parts.
