# Research history

The [current state](../CURRENT_STATE.md) describes the live problem. The documents below retain earlier assumptions, failed searches and partial constructions. Read a search result with its original predicate, period and width bounds.

| Subject | Preserved material |
| --- | --- |
| Decimal problem | [Early results narrative](research/legacy-results.md) and [October gap map](research/decimal-lychrel-gap-map-2026-10-29.md) |
| Rooted W9/U3 boundaries | [Regeneration checkpoint](boundaries/rooted-w9-u3/regeneration-checkpoint-2026-10-29.md), [carry and mass constraints](boundaries/rooted-w9-u3/carry-mass-constraints.md), [search ledger](boundaries/rooted-w9-u3/search-ledger-2026-10-29.md) and [morning report](boundaries/rooted-w9-u3/checkpoint-2026-10-29-0659.md) |
| Return certificates | [Construction dependencies](certificates/decimal-construction-dependencies.md) and [time versus spatial growth](certificates/literal-return-clock-and-growth.md) |
| Automata | [Full-band port methods](automata/decimal-full-band-port-tools-2026-10-28.md) |
| Earlier collaboration | [Former instructions](AGENTS_2026-10-29.md), [archived releases](../../ARCHIVE.md) and [previous branch consolidation](BRANCH_CONSOLIDATION_2026-12-24.md) |

## Find a renamed source

Start from the repository root. An old filename or complete path still works in the [catalog](../catalog/sources.json).

```sh
python3 tools/research_catalog.py --query reports/Agent10Base50NeutralCycle.md --limit 1
```

The first source record gives the old citation as `former_path` and the [base-50 report](../../reports/nondecimal/neutral-cycles/base-50-neutral-cycle.md) as `path`. Its [short note](../../results/nondecimal/neutral-cycles/base-50-neutral-cycle.md) remains a separate record. A paper and a note can have different evidence and qualifications.

The [preservation ledger](../audit/preservation_changes.json) maps every moved document from `original_prefix` to `current_prefix` in `path_mappings`. These entries use complete Markdown filenames. The earlier computation directory mapping still uses a trailing slash. Older registry citations, scripts and frozen records can retain the original spelling.

The migration uses [the original main tree](https://github.com/taco-jpg/p196-algorithm/tree/24312e308a8bac32b6d3105f1531c98e688690c3) for all document contents. It reuses only the destination names from the [subject migration preview](https://github.com/taco-jpg/p196-algorithm/blob/519f1ffb5a9a4868c71b824c4a32bb43157fd259/docs/history/physical_migration.json). The active Lean modules, imports, registry fragments, workflow files, raw computations and checkpoint evidence keep their existing paths. Older results stay bound to their original verification scope.

Three earlier manifests bind the catalog and audit tools by digest. Their [original Git blobs](../audit/history/tooling/24312e30/) are stored as inert files. The checkpoint checker validates those bytes against the original digests. The current tools receive their own maintenance tests.

To inspect an earlier version with its original relative paths, use the corresponding source revision in a separate checkout.

```sh
git show 24312e308a8bac32b6d3105f1531c98e688690c3:reports/Agent10Base50NeutralCycle.md
```

## Branch history

The [branch inventory](repository/branch-heads-24312e30.tsv) records each observed head and its full commit ID against main at `24312e30`. The ancestry column records Git reachability at that snapshot. It says nothing about current ownership, running jobs or whether a branch is safe to retire. A unique commit on a moving branch requires a durable ref before retirement. This inventory retires no branches.

For an ancestor, use `git show <commit>` or `git worktree add --detach <directory> <commit>` in a clone that contains the recorded history. For a branch still in use, check its latest tip and open pull requests before relying on the historical snapshot.

The [forward-invariant census restoration record](forward-invariant-census-restoration.json) identifies the canonical files and exact pre-migration checkout.
