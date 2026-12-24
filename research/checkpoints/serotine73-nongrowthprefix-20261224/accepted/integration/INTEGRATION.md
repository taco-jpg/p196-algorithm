# NongrowthPrefix integration draft

Status: metadata prepared; typed imported audit pending native verification.
Source: unchanged owner18 statement, SHA256 `a7be921282693322d5b2d3ebceacfed3aa22429f11110e76e4f634e4f58eb352`.
Endpoint count: five. P196: UNDECIDED.

## Canonical destinations

- Source: `lean/P196/Actual196NongrowthAdjacency/NongrowthPrefix.lean`
- Registry: `lean/registry.d/Actual196NongrowthPrefix.json`
- Imported audit: `reports/research/Actual196NongrowthPrefix/ImportedAudit.lean`
- Scoped integration receipt: `reports/research/Actual196NongrowthPrefix/verification.json`

## Integration prerequisites

The inspected main commit was `00b5f2b7174b5fa27d88b7a18b640f6097964d1a`.
Its active source directory `lean/P196/Actual196NongrowthAdjacency` was absent,
和 neither the legacy registry nor the current fragments registered this family.
The existing accepted `Basic` 和 `Profiles` sources need owner-coordinated canonical
integration with their own original endpoint contracts before target activation.
The target fragment registers only the five original NongrowthPrefix endpoints.

Preserve the exact accepted source bytes, original source/object provenance,
compiler output, official same-object replay output 和 imported axiom output.
The hosted prefix gate is run `51657819813`, job `159679425237`, submitted at
commit prefix `7da9bc79`; its result was not inspected by this metadata task.
The typed audit draft requires its own successful import/type check before any
claim that this particular audit passed. Coordination remains with organizer28.

## Required repository gates

Run from the integration checkout root after reconciling current main 和
completing the prerequisite source/registry integration:

```sh
python3 tools/research_catalog.py --write
python3 tools/research_catalog.py --check
python3 tools/check_references.py --check
python3 tools/audit_checkpoints.py --check
python3 tools/audit_preservation.py --check
python3 tools/verify.py --changed INTEGRATION_BASE_SHA --report-json reports/research/Actual196NongrowthPrefix/verification.json
```

`INTEGRATION_BASE_SHA` must be replaced with the actual immutable pre-integration
base. The verifier performs source/registry checks, the affected module build,
official kernel replay 和 registered endpoint axiom audits. Preserve existing
accepted dependency caches according to the current accepted-object protocol;
this draft does not authorize replay or recompilation of old dependencies.

Run the explicit typed imported audit from the checkout's `lean` directory,
using the pinned Lean4.19.0 toolchain 和 the completed accepted import closure:

```sh
lake env lean -DwarningAsError=true ../reports/research/Actual196NongrowthPrefix/ImportedAudit.lean
```

Allowed endpoint axioms: `propext`, `Classical.choice`, `Quot.sound`.
A change to the verifier, toolchain, Lake configuration, dependency manifest,
or axiom policy requires the full `python3 tools/verify.py` gate.
Use `research_catalog.OUTPUTS` for generated-file staging. Preserve the current
integration lock, reconcile concurrent commits 和 publish through the existing
main-branch mechanism without force-pushing. Record actual gate outcomes only.
