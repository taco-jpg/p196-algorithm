# Incoming Direct196 A85 tooling compatibility review

Status: source review only. No native tests, mathematical verification, or publication was performed by this review.

## Exact reviewed input

- Repository: taco-jpg/p196-algorithm
- Pull request: 494
- Head: 36697ccec200c9e7e4a476123093fb69e922b386
- Base: e8a9f3dc37d6edb9a1e6b8ff240dd79fc0eec16e
- Scope: 199 changed files, including 85 Direct196Overflow modules and two registry fragments.
- This is distinct from the six-module X07FiveReturnFullGauge installation and the 255-module UniformSixRelaxationProbe installation.

## Catalog interfaces to preserve

The incoming tools/research_catalog.py blob is 02d18cff5a52fd76a66596f14e5d14f502d3ea7e.

Its active_lean_source predicate requires a path beginning with lean/ and ending with .lean. Preserve that active-source boundary while merging recursive registries and migration resolution. Loose Lean sources outside lean/ remain inventoried, hashed, and import-indexed, but are classified as unverified-lean-source. They do not satisfy missing active imports or acquire registered-project attribution.

Preserve active registry/source equality, missing-source failures, optional scope prose through entry.get("scope", ""), the excluded_lean_sources and lean_scope_note summary fields, and the explanatory file-index text. Optional prose does not weaken modules, roots, endpoints, or endpoint_modules contracts. Existing ZIP-member classification remains separate.

## Checkpoint handler dispatch

The incoming tools/audit_checkpoints.py blob is c6fbeb7fc2a40451e42c66a8df94b516880225db.

It imports inspect_a85_export and invokes it with name, value, rows, and root before the previous specialized handlers. The new handler returns None for unrelated paths. A recognized validation failure returns a result with needs-schema-review status and errors; it must not fall through to another handler. Successful records are appended to rows. This interface does not use the other handlers' check callback.

## Historical input universe

The new tools/audit_a85_export.py recognizes:

- calculation/direct196_odd_overflow_5c8c/verification/publication_A85/original/A6.manifest.json
- calculation/direct196_odd_overflow_5c8c/verification/publication_A85/original_workflow_artifact.zip
- calculation/direct196_odd_overflow_5c8c/verification/publication_A85/original/A6.restore_pins.original.json
- calculation/x07_adaptive_collision/restore_accepted_objects.py

It binds the original manifest, pins, helper, outer ZIP, and nested ZIP hashes, then invokes the exact restore helper's read-only validate function. It does not invoke that helper's network or installation entry point.

The helper validates 140 original module paths and the protected inputs tools/verify.py, tools/lean_source.py, lean/lean-toolchain, lean/lakefile.toml, and lean/lake-manifest.json. Physical module/import migration and the recursive-registry verifier change therefore require more than rebinding the outer path constants.

Integration must validate the preserved original bytes in their exact historical input context; establish reversible correspondence to the migrated source; and separately run the required current compilation, kernel replay, and endpoint audits. Do not refresh original pins to current bytes or translate old object keys into acceptance of renamed modules.

The original scope remains 16 selected modules, 140 source/dependency modules, 420 inspected source/object/trace files, and 280 proposed object/trace writes. Preserve selected/unselected statuses, original kernel keys, and false flags for compiler acceptance, canonical acceptance, proof reruns, and ledger modification.

## Original publication controls

These bindings describe the original A85 publication, not the physical migration:

- Historical accepted Lean tree: c5d160bead51a64715c8839c46f80cd4a821a5de
- Publication Lean tree: 7c55dc7efc3dce7ed911df55077872190abc99cc
- Original proof source: bc633b238527d1e581f5eb43c993ea895d99a79b
- Original scope: 85 requested modules, 172 distinct endpoints, 85 exact accepted-key reuses, and zero fresh replays
- Direct196FullAContinuation: 68 endpoint registrations
- Direct196Overflow: 104 endpoint registrations

The lease plan binds 12 raw inputs, including the shared tools, adapter/tests, publisher, catalog driver, restore helper, and workflow controls. New locations or bytes require an explicit new binding. The old publisher intentionally rejects a changed Lean tree or verifier and is not a publication shortcut for this migration.

Both the old publisher and catalog driver derive the repository root with parents[3]. Their moved live execution paths need explicit repairs; frozen controls retain historical context.

## Regression coverage to retain

| Test file | Methods | Contract |
| --- | ---: | --- |
| test_catalog_active_scope.py | 7 | Active/excluded boundary, exact inventory, optional prose, missing-source/import rejection |
| test_a85_export.py | 8 | Read-only inspection, exact dispatch, pins/helper/archive/source/protected-input checks, no records on failure |
| test_a85_publication.py | 6 | All six maintenance phases, exact checkout/output scope, endpoint/axiom bindings, immutable written-tree checks |
| test_a85_transport.py | 12 | One publication attempt, durable unknown outcomes and logs, atomic receipts, exact plan bindings |

Test loaders must follow coordinated live locations while retaining their original assertions and exact helper identity.

Maintenance phases remain tests, write, check, references, checkpoints, preservation, in that order. Generated outputs remain governed by research_catalog.OUTPUTS and OBSOLETE_OUTPUTS; the original A85 receipt additionally expects 14 outputs.

## Review boundary

This document identifies integration obligations from the exact frozen PR source and patches. It does not accept the PR, update a mathematical status, or replace the full combined migration gates.
