# Research history

The [current state](../CURRENT_STATE.md) describes the live problem. The [authoritative obligation table](../OPEN_PROBLEMS.md#authoritative-obligation-table) remains the sole global research backlog. The documents below retain earlier assumptions, failed searches and partial constructions. Read a search result with its original predicate, period and width bounds.

| Subject | Preserved material |
| --- | --- |
| Decimal problem | [Early results narrative](research/legacy-results.md) and [October gap map](research/decimal-lychrel-gap-map-2026-10-29.md) |
| Rooted W9/U3 boundaries | [Regeneration checkpoint](boundaries/rooted-w9-u3/regeneration-checkpoint-2026-10-29.md), [carry and mass constraints](boundaries/rooted-w9-u3/carry-mass-constraints.md), [search ledger](boundaries/rooted-w9-u3/search-ledger-2026-10-29.md) and [morning report](boundaries/rooted-w9-u3/checkpoint-2026-10-29-0659.md) |
| Return certificates | [Construction dependencies](certificates/decimal-construction-dependencies.md) and [time versus spatial growth](certificates/literal-return-clock-and-growth.md) |
| Automata | [Full-band port methods](automata/decimal-full-band-port-tools-2026-10-28.md) |
| Earlier collaboration | [Former instructions](coordination/AGENTS_2026-10-29.md), [archived releases](../ARCHIVE_CONTENTS.md) and [previous branch consolidation](repository/branch-consolidation-2026-12-24.md) |
| Fixed-publication intakes | [Chronological publication record](repository/publication-intake.md), exact source/provenance routes and historical status qualifications |

## Find a renamed source

Start from the repository root. The [file inventory](../FILE_INDEX.md) explains the current catalog; use the query below with an old filename or complete path.

```sh
python3 tools/research_catalog.py --query reports/Agent10Base50NeutralCycle.md --limit 1
```

The first source record gives the old citation as `former_path` and the [base-50 report](../../reports/nondecimal/neutral-cycles/base-50-neutral-cycle.md) as `path`. Its [short note](../../results/nondecimal/neutral-cycles/base-50-neutral-cycle.md) remains a separate record. A paper and a note can have different evidence and qualifications.

The [preservation ledger](../audit/preservation_changes.json) retains 750 exact published citation aliases from `original_prefix` to `current_prefix` in `document_aliases`. The historical `path_mappings` array, including the earlier computation directory mapping, stays unchanged. Document aliases use complete Markdown filenames; the directory mapping uses a trailing slash. The live readers require each alias to agree with the [canonical preservation map](physical_migration.json) whenever that map is present. Older registry citations, scripts and frozen records can retain the original spelling.

The [original document publication](https://github.com/taco-jpg/p196-algorithm/tree/8b7561d2708ebabfe445a25cd4d95cbf3b72cf30) retains its complete original document versions and parent history. The current integration preserves all 750 existing canonical document-destination bodies: 17 destinations already have the exact published bytes, while 733 retain their different current bytes. The [composition record](maintenance/document-move-compatibility/ORIGIN_MAP.json) binds all 750 destinations and the exact tool changes. That earlier document-only migration retained the then-existing paths of Lean modules, imports, registry fragments, workflows, raw computations and checkpoint evidence. The current mathematical subject structure is recorded in the canonical preservation map linked above. Earlier verification results remain bound to their original module identities and source versions.

Three earlier manifests bind the catalog and audit tools by digest. Their [original Git blobs](../audit/history/tooling/document-move-preimages/) are stored as inert files. The checkpoint checker validates those bytes against the original digests. The current tools receive their own maintenance tests.

To inspect an earlier version with its original relative paths, use the corresponding source revision in a separate checkout.

```sh
git show 24312e308a8bac32b6d3105f1531c98e688690c3:reports/Agent10Base50NeutralCycle.md
```

## Branch history

The [branch inventory](repository/branch-heads-before-document-migration.tsv) records each observed head and its full commit ID against main at `24312e30`. The ancestry column records Git reachability at that snapshot. It says nothing about current ownership, running jobs or whether a branch is safe to retire. A unique commit on a moving branch requires a durable ref before retirement. This inventory retires no branches.

For an ancestor, use `git show <commit>` or `git worktree add --detach <directory> <commit>` in a clone that contains the recorded history. For a branch still in use, check its latest tip and open pull requests before relying on the historical snapshot.

## Complete d044→c561 content correspondence

The [final frozen-interval preservation index](../audit/subject-preservation/original-d044-c561/remaining-family-closure/INDEX.json) records the remaining exact original bodies, aliases, author/committer headers and before/after versions. [Inactive original workflow history](workflow-sources/d044-c561/README.md) stays outside the active workflow directory. [The original-role composition input](../audit/subject-preservation/original-d044-c561/remaining-family-closure/ORIGINAL_ROLE_INPUT.json) is preserved for the separate complete current-source origin measurement; no old request domain is silently reused as coverage for these additions.
