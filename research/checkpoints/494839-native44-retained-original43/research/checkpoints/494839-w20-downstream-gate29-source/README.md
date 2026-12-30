# W20 downstream gate proposal

Status: SOURCE-ONLY. The workflow is excluded and has not been launched. `INPUTS.template.json` deliberately contains `ready: false` and missing accepted-artifact fields.

## Exact scope

The union contains 29 owned Lean modules, 11 registry groups and 96 registered endpoint entries:

| Cohort | Modules | Groups | Endpoints |
|---|---:|---:|---:|
| Previously accepted prefix/profile/temporal package | 21 | 6 | 78 |
| Outer51Downstream | 3 | 1 | 9 |
| LowCarryUnits | 1 | 1 | 2 |
| Outer49Downstream | 1 | 1 | 1 |
| OuterSecond51 | 1 | 1 | 2 |
| Conditional Terminal53 profile | 2 | 1 | 4 |
| Total | 29 | 11 | 96 |

Terminal53 keeps its explicit phase53 premise. These sources do not assert a cap witness or resolution of P196. All pending Lean sources and registry/report bytes are retained unchanged under `inputs/` for source intake; their canonical paths are pinned in the configuration.

## Fresh-main preservation

The observed base is `40851a9c3ef23e775739a109646ff48a26d58b90`; the parent must replace it with the reviewed final base if main advances. This observed base includes the exact accepted `OuterThird49Finite` and `OuterThird49` dependency pair and its two-endpoint registry. If a proposed base lacks them, the source guard stops with the explicit additional requirement of two modules, one group and two endpoints: 31/12/98 if that dependency were added too. It does not silently enlarge the declared gate.

The research branch is proposed as `research/494839-w20-downstream`. The normal `.github/workflows/verify.yml`, canonical verifier, toolchain, Lake inputs, frozen registry policy, current catalog/audit tooling and preservation receipt remain byte-identical to the selected fresh base. No normal-main artifact-intake workflow is installed. Current-main catalog generation retains all 14 outputs, including `audits.json` and `endpoints.csv`.

The guard requires exactly the 29 new source paths and 11 new registry fragments against the base. Existing Lean files and existing registry fragments must be preserved. Unrelated source additions or registry prose already present in the fresh base are allowed: the old cohort's full global registry hash is never compared with the new tree.

## Accepted21 artifact and actual ledger

The reserved source is `2769d8645037f2d0a459ef804a2adb72b68ef66d`, run `51570179554`. Its success is not assumed. Readiness requires its actual completed-success run metadata, receipt commit, six receipt/artifact files, immutable artifact ID, digest and archive digest.

The unchanged reviewed helper `gate/w20_accepted_cache.py.txt` has SHA-256 `684e51cb4ca20e8c48f8aa9ceb04396e8a1997e1e9031ade20a593e1b3c41084`. It authenticates the old artifact and imports the archive's actual saved replay ledger. The surrounding research guard then requires all21 exact object/trace/ledger identities before starting Lean. An expired/deleted artifact with missing accepted objects stops this gate; it does not silently start a long replacement build. A compatible cache that already contains all21 accepted identities can be used directly.

The current canonical verifier/support, Lean toolchain, Lake inputs, selected21 source bytes, selected six registries and actual transitive local import closure must match the accepted cohort. This check does not impose equality on unrelated global registry entries or unrelated source files. No receipt key is written into a ledger by either guard.

## Reviewable binding and rendering

`bind_inputs.py` is a source-preparation utility. It reads the actual successful run JSON and the six accepted21 report files and writes a filled configuration. It has no network, compiler, cache or Git mutation actions. The future CI source guard independently rechecks the live successful-run identity and the exact receipt commit.

```bash
python3 bind_inputs.py \
  --evidence-dir /absolute/path/to/actual/W20WindowReconciliation \
  --run-json /absolute/path/to/actual-run-metadata.json \
  --fresh-main-base FULL_REVIEWED_MAIN_COMMIT \
  --receipt-commit FULL_ACCEPTED_RECEIPT_COMMIT \
  --output INPUTS.json
python3 render_workflow.py --inputs INPUTS.json \
  --output .github/workflows/research-w20-downstream.yml.txt
```

The renderer embeds the exact configuration SHA-256. The staged gate configuration and three runtime scripts belong under `research/checkpoints/494839-w20-downstream-gate/`; only the final reviewed workflow text is promoted to its `.yml` path. The active earlier workflow remains untouched. These commands only prepare files; no launch is performed here.

## Canonical command and evidence

The workflow runs the unmodified command:

```bash
python3 tools/verify.py --changed "$FRESH_MAIN_BASE" \
  --report-json "$RUNNER_TEMP/w20-downstream-verification.json"
```

The existing operating contract is preserved: 120-minute job, 100-minute canonical step, 80-minute replay budget and replay batch size1. The heavy accepted21 cohort must already pass the physical reuse guard; these bounds do not authorize rebuilding it.

Postconditions require exact29 build/replay coverage, exact11 selected registry groups, exact96 endpoint audits, allowed axioms only, no errors or incomplete replay, all29 actual object/trace/ledger matches, and preservation of all21 prior accepted keys. The receipt binds the new current global source/registry tree in its own right. The old receipts and direct Lean exports remain unchanged.

Successful new evidence is stored separately under `reports/research/W20DownstreamIntegration`. Each selected report keeps one `Status:` line; an appended `Verification:` block points to the new receipt without rewriting mathematical hypotheses. Current tooling regression checks, checkpoint hashes, reference checks and preservation checks remain required. The final branch push refuses to overwrite an advanced research branch.

Build-progress caches remain distinct from accepted artifacts. After canonical success, `bundle.py.txt` packages only the exact29 owned module-stem outputs under `.lake/build/lib/lean` and `.lake/build/ir`, plus the actual saved ledger. It records every member's path, size and digest. This is the independently reviewed compact packager with only the report location, module count and artifact directory/name adapted. It avoids repackaging the shared dependency tree. Normal main CI remains unchanged and does not automatically import this artifact.

## Local runtime intake

The pinned executable still exists at `/workspace/scratch/3bf3583add39/p196_runtime/installed/lean-4.19.0-linux/bin/lean`; the pinned checker exists at `/workspace/scratch/3bf3583add39/p196_runtime/cache/bin/lean4checker`. Targeted reads found no ready W20 object tree or replay ledger in either known checkout. No compiler or dependency rebuild was launched. The two owned compressed receipt copies total 608,836 bytes; their expanded identities match the existing remote accepted receipts. No foreign files, toolchain, object cache or ledger were deleted.
