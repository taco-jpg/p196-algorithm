# Workflow live-state overlay

**Partial: workflow states and branches captured; run endpoints denied.**

Repository: `taco-jpg/p196-algorithm`. Source review: `5f6db41cacd5be114d2e9ec79901830b72cc91af`. API results captured from `2026-12-24T21:39:52.781Z` through `2026-12-24T21:41:33.067Z` (UTC capture bounds).

## Observed state

- 74 source-scoped YAML paths matched 74 distinct live workflow IDs; all 74 returned `active`. No disabled or deleted state was observed within this 74-path scope.
- The branch collection returned 58 unique branches in one page of 100; that page completes the collection at capture time.
- Main points to `e8a9f3dc37d6edb9a1e6b8ff240dd79fc0eec16e`, matching the source review's declared reviewed commit.
- The workflow collection endpoint was denied. Individual workflow-by-filename reads are explicitly supported by the connector and supplied the scoped IDs; the denied collection was not retried through an alternative route.
- The latest-run, in-progress-run and queued-run endpoints were denied. Further requests in that endpoint family stopped. Run activity and latest-completed results remain unknown.

## Source review distinctions

- `.github/workflows/organization-archive-parallel.yml` is marked confirmed-retired by the owner source review but the API reports workflow ID `466505117` as `active`. This is a distinction between source semantics and API enablement, not a new retirement decision.
- The census lists five unique literal target branch names. `main` exists; the following four are absent from the captured branch collection:
  - `consolidation/p196-single-branch-20261224`
  - `maintenance/archive-parallel-20261223`
  - `maintenance/organization-final-20261223`
  - `maintenance/organization-merge-20261223`
- Carrier context `maintenance/subject-migration-20261224` is also absent at capture time.
- Research family rows in the source review do not contain per-file literal branch names. This overlay preserves the complete branch collection for the static reviewer without deriving target branches from workflow filenames.
- Branch absence, run age, and API state do not establish retirement.

## Access limitation

The four denied reads returned exactly:
```text
HTTPError: 400: GitHub Fetch URL is not an allowed public GitHub repository or search endpoint. (Response: None)
```
Connector code: `INVALID_ARGUMENT`. The denial is an endpoint allowlist rejection, not evidence of a missing GitHub workflow or an empty run collection.

## Evidence files

The complete original evidence package is [workflow-live-state.zip](workflow-live-state.zip); the scoped machine-readable join is [workflow-live-state.json](workflow-live-state.json). The remaining files described below are retained inside the ZIP.

`workflow-live-state.json` and `.csv` hold the scoped join. `branches.csv` and `branch-census.json` hold branch observations. `responses.json` binds each URL, available request/capture times, exact returned UTF-8 body hash, and connector-envelope hash. `raw/` contains those preserved bodies and envelopes. `errors.json` retains exact denials. `connector-snapshots.json` and `initial-fetch-responses.json` retain the original captured result bundles.

No workflow/source/ref mutation, workflow invocation, Serotine use, source-inventory re-review, or lifecycle decision was performed.
