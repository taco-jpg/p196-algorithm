# Serialized W20 profile-to-temporal gate handoff

Status: reviewable local workflow draft. Static YAML parsing, Python syntax inspection, canonical-verifier source review, registry inspection, 和 cache-key inspection completed. No workflow, source guard, Lean compiler, kernel checker, solver, or census was executed. No branch was changed. The live run's success is not asserted.

## Source identity

Replace the existing `.github/workflows/research-w20-window-profile.yml` on `research/494839-w20-window-profile` with the sibling draft under this directory. Preserve its workflow name, branch trigger, push target, 和 concurrency group. Keep the existing archived gate 和 remote pending checkpoint unchanged. The two original workflow texts are copied under `archive/` for review; the patch is in `workflow.diff`.

The source of the current profile run is `e3daa7fa3883510d57441a65b93c2f9e4057f73a`. Read-only run identity binds run `51552516458`, attempt `1`, branch `research/494839-w20-window-profile`, workflow path `.github/workflows/research-w20-window-profile.yml`, event `push`, 和 workflow ID `466628831`. Acceptance remains conditional on the completed canonical receipt 和 cache-save result.

The exact candidate accepted-cache key is:

```
w20-window-profile-e3daa7fa3883510d57441a65b93c2f9e4057f73a-51552516458-1
```

The pending seven-source recipe was read at checkpoint `aec82d955ca84f6a87cdc2b36b92d0f9ee6813ec`, directory `research/checkpoints/494839-w20-temporal-cuts/pending-gate`. The ten-source draft keeps `--changed e3daa7fa3883510d57441a65b93c2f9e4057f73a`. Main `56820e91` is outside this gate's source baseline. Reconciliation belongs to a later run after the new source package has been accepted.

## Serialized handoff conditions

The whole current profile job must finish, with the expected accepted receipt committed 和 the exact cache save confirmed, before any same-branch push. The current concurrency group has `cancel-in-progress: true`; an early push can cancel the ongoing run. The old receipt-publishing step occurs before its final cache save, so the receipt commit alone is insufficient evidence that the cache is available.

The follow-on source commit must descend from the accepted profile state, retaining all existing Lean sources, import paths, registries, toolchain, Lake configuration, verifier, 和 verifier support bytes. Its Lean diff against `e3daa7fa` consists of the ten additions in `registry_v3.json`. Adding another workflow with the same trigger would run two jobs; the draft replaces the existing filename instead.

| New registry | Sources | Registered endpoints |
| --- | ---: | ---: |
| W20PrefixWindowEdges | 2 | 5 |
| W20SavedFiveCuts | 6 | 29 |
| W20PrefixWindowRefined | 2 | 6 |
| Total | 10 | 40 |

The source guard now checks the exact ten-module/three-project union in `registry_v3.json`, with forty endpoints. The report writer updates all three project reports. Failure diagnostics build `PrefixWindowRefinedTable`, `SavedFiveValues`, 和 `SavedFiveCarry`. The accepted-profile receipt, cache key, eleven-module validation, unchanged canonical command, 和 source baseline remain fixed. The previous seven-module workflow, source guard, handoff, static review, 和 manifest are preserved under `archive/`.

## Receipt 和 cache binding

The first step validates the accepted profile receipt at `reports/research/W20PrefixWindow45/verification.json` 和 its source manifest. It checks source `e3daa7fa`, comparison base `df040211b2bfb2d518ac6ef309928368ec0a9bc9`, passed source/build/replay/axiom phases, zero incomplete replays, exact eleven selected modules, exact three audit projects, 和 38 audited endpoints. All observed axioms must be in the existing set `Classical.choice`, `Quot.sound`, `propext`.

The receipt's aggregate source-tree hash is recomputed from its module map, registry digest, 和 toolchain. Current bytes of all eleven accepted profile sources are compared with both receipt 和 manifest. Existing-source changes are also rejected by the Git diff guard. The canonical verifier must retain SHA-256 `825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9`; its support script must match the accepted receipt.

Before new report writing, the accepted receipt is copied byte-for-byte to `reports/research/W20PrefixWindow45/verification-fresh-e3daa7fa.json`. The source manifest is similarly archived as `source_manifest-fresh-e3daa7fa.json`. A preexisting archive with different bytes causes failure.

The restore step requests only the exact key above, with `fail-on-cache-miss: true` 和 no fallback prefix. It restores the entire `lean/.lake`, including Lake build metadata, object files, trace files, the checker build, 和 `kernel-replay-ok.json`.

The next step requires `cache-hit == true` 和 the exact matched key. For every accepted profile module, it computes the canonical key:

```
SHA256(toolchain.strip().encode() || olean_bytes || trace_bytes_if_present)
```

That value must equal both the accepted receipt's module key 和 the replay ledger entry. This binds the eleven restored accepted objects to the receipt without invoking Lean. The resulting binding JSON records the accepted source tree, receipt hash, manifest hash, run/attempt, exact restored key, 和 module keys.

The canonical verifier itself is unchanged. Its changed-source selection should request only ten new modules 和 three new projects; Lake still reads the restored dependencies. Reusing exact artifacts avoids intentionally rerunning the unchanged finite proof. This is not a claim that dependency import/loading costs are zero.

## Direct refined-table export

The new exporter is included at `tools/research/export_w20_refined_edges.lean.txt` under this draft directory. It imports `PrefixWindowRefinedTable`, reads `refinedFlatTable` directly, 和 exports the same twenty-four actual source/carry/target coordinate groups. The phase lookup uses `t % 80`; coefficient 和 inward-carry IDs use the full actual `t`. The moving target length remains `profileWidth s - advance s`.

The workflow runs this exporter immediately after the existing temporal-table exporter, writing `reports/research/W20PrefixWindowRefined/temporal_relations.json`. The exporter was inspected against Refined source `67bc690b3b5f2400dbe665f73a8cc2a0c836acb05de66dec832ca67cb1974878` 和 RefinedTable source `6c3f7dc3239f74a6f94145e916a824d21a42b336f1b25e3bab56caa97c8be47c`. No Lean invocation was performed; its first execution belongs to the owner-run canonical workflow after the ten modules pass.

## Failure behavior

Two defects in the unmodified pending recipe are addressed:

1. A new sibling temporal branch cannot use the profile branch's cache merely through `restore-keys`. GitHub's cache scope allows the same branch 和 the default branch; sibling branches are excluded. The draft stays on the same profile branch.
2. An unconditional `if: failure()` diagnostic build would start `lake build` after a cache/source guard failed. The diagnostic now requires `steps.verify.outcome == 'failure'`, so a skipped verifier cannot trigger it.

The progress-cache save now follows the canonical verifier immediately, before the potentially long diagnostics. It runs only when the verifier actually ran with success or failure. Cache/source-guard failures therefore skip both the Lean diagnostic 和 progress-cache save. The upload step still preserves any available guard receipt 和 archived acceptance evidence.

## Exact-cache miss recovery

A cache miss fails before builds. A different retained cache can be selected only by an explicit exact key after identifying its run/attempt 和 validating that the same accepted eleven object/trace/ledger keys are present. No wildcard restore or implicit cold build is enabled.

If matching artifacts survive only on another branch, a separate serialized cache-export-only workflow on the branch that owns that cache can restore it 和 publish a portable `.lake` archive with the accepted receipt, source manifest, module-key record, 和 archive hash. The consumer can verify those identities, seed a new exact cache on the profile branch, 和 then resume the unchanged ten-source gate. Such an export is a distinct owner action; this draft does not start it. The current profile workflow uploads its JSON receipt only, so that existing upload cannot be mistaken for compiled artifacts.

If no matching binary cache or archive survives, the receipt cannot reconstruct Lean objects. A controlled canonical rebuild of the unchanged dependencies is then required. This draft deliberately does not initiate that rebuild.

## Sources

- Exact active workflow: `https://github.com/taco-jpg/p196-algorithm/blob/e3daa7fa3883510d57441a65b93c2f9e4057f73a/.github/workflows/research-w20-window-profile.yml`.
- Exact canonical verifier: `https://github.com/taco-jpg/p196-algorithm/blob/e3daa7fa3883510d57441a65b93c2f9e4057f73a/tools/verify.py`.
- Pending recipe: `https://github.com/taco-jpg/p196-algorithm/tree/aec82d955ca84f6a87cdc2b36b92d0f9ee6813ec/research/checkpoints/494839-w20-temporal-cuts/pending-gate`.
- Official branch-cache scope: `https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching`.
- Official restore inputs/outputs: `https://github.com/actions/cache/blob/v4/restore/action.yml`, blob `3c5e5aeae0bba2d2e1b58b05768cf7e023dc835f`.
- Official save inputs: `https://github.com/actions/cache/blob/v4/save/action.yml`, blob `6696d458e9dfe68967b7064a77a50b460291df47`.

