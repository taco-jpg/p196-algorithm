# Whole174135 and TwelveEdges856 main integration

**Integration status: prepared; the current-main canonical gate remains pending. P196 remains unresolved.**

This package restores two independently checked results and their exact dependency closure to the main source tree. The accepted source commits are `f6292af46d19409f28e9e3510fef2086f70aa4b3` and `785ab108262541363e58e4515df9746785225fbf`. The integration is based on main commit `a53cf6a94867837b409ff857fa30f0b0aa97ccb8`.

## Mathematical scope

`N228RootPrefix174135.first228_no_prefix174135` excludes the literal prefix `[17,4,13,5]` at each of the three original roots of an actual `First228` word sequence. The tail is arbitrary. The theorem adds no root-equality, mass, or width premise. Its original canonical gate accepted four selected modules and 23 endpoint audits.

`N228ClosingPrefix856TwelveEdges` gives necessary predecessor conditions for an actual root beginning `[8,5,6]`. It uses the same twelve incoming edges, phases 64 through 75, at each independent root. In particular, the corresponding phase-66 word begins with 5; the phase-65 word begins with 12 and has the recorded actual suffix carry; the phase-64 word begins with 9 with the recorded carry, or begins with 18. Its original canonical gate accepted three selected modules and 13 endpoint audits. These are necessary conditions, not an exclusion of the whole `[8,5,6]` family.

The exact statements, hypotheses and endpoint ownership remain in the unchanged Lean files and original registry fragments. [source_plan.json](source_plan.json) binds all 122 imported source modules: 48 additions and 74 byte-identical main dependencies. Fourteen registry fragments retain 140 unique audit endpoints. No mathematical source body or verifier is edited by this integration.

## Original acceptance and publication

The `whole5/` and `twelve_edges856/` directories retain the original physical artifact ZIPs, canonical reports, source-bound receipts, independent artifact reviews, source closures and publication receipts. They describe the original accepted commits; they do not claim that this integration has already passed its new gate. Pending and failed preparation history remains identifiable through the retained original files and merge ancestry.

- Whole174135: [complete source publication](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8046898080) and [final result](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8046914146).
- TwelveEdges856: [complete source and evidence publication](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8046887886).

## Integration verification

The isolated temporary branch exists only to run the required current-main gate. The CI inputs pin the exact two accepted source parents, current main parent, source union, registry fragments, tools and original evidence. The workflow invokes the unchanged command:

```sh
python3 tools/verify.py --changed a53cf6a94867837b409ff857fa30f0b0aa97ccb8 --report-json "$RUNNER_TEMP/d64b-main-whole5-twelve856/verification.json"
```

The gate must select all 48 added modules and audit all 140 endpoints. Fresh official replays and previously accepted unchanged replay keys are reported separately under the canonical verifier's existing policy. All 48 accepted keys must match the actual compiled objects, Lake traces and replay ledger; an incomplete replay is a failure. The permitted axioms and Lean 4.19.0 toolchain are unchanged.

Only one Lean build worker and one official replay worker run at a time. An inherited 8 GiB address-space limit and 1,200-second CPU limit apply per process. The wrapper additionally samples compiler/checker wall time and resident memory; it records that sampling limitation. Repository catalog, reference, checkpoint, preservation and tooling checks remain required. Generated files are obtained through `tools/research_catalog.py` and its `OUTPUTS` list.

The publication procedure refreshes main, reconciles any concurrent changes, retains the accepted source commits as merge parents, and updates main without force. Temporary refs may be retired only after their exact tips are reachable from main. No original CSP query or exploratory transition evaluation is part of this integration.
