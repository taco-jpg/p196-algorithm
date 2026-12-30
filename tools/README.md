# Repository tools

The [research guide](../docs/RESEARCH_GUIDE.md) explains the mathematics. These tools maintain or verify the recorded evidence. A successful source, reference or preservation check is separate from a Lean proof.

## Canonical maintenance commands

| Tool | Purpose and output |
| --- | --- |
| [research_catalog.py](research_catalog.py) | The single generated research catalog. `--write` updates the existing indexes and `docs/catalog/`; `--check` verifies them against current sources. `--query N228CycleLift` searches the same result and source records. |
| [check_references.py](check_references.py) | The single reference-checking entry point. `--check` checks active references and recorded historical dispositions; its support module supplies the deeper source, archive and citation scan. |
| [audit_checkpoints.py](audit_checkpoints.py) | Checks JSON/JSONL syntax, retained manifest payloads, source identities and consolidated outcome paths. `--verify-generated` additionally runs the existing bounded three-cell witness check. |
| [audit_preservation.py](audit_preservation.py) | Requires every original file, one-to-one move and reviewed content edit to match the [preservation receipt](../docs/PRESERVATION.md). It does not auto-approve changed hashes. |
| [verify.py](verify.py) | The active Lean source rules, Lake build, kernel replay and endpoint axiom audit. Full and changed-only verification have different scopes; see [verification evidence](../docs/VERIFICATION.md). |
| [check_lean_evidence.py](check_lean_evidence.py) | Read-only comparison with the recorded mathematical-input manifest. Run without arguments. It checks proof-input identity separately from the verifier implementation; it does not execute Lean, and changed proof inputs require fresh verification. |
| [verify_archive.py](verify_archive.py) | Audits or restores the historical math bundle into a separate registered project. `--audit-only` does not extract or compile; `--prepare-only --work-dir PATH` prepares the isolated project. See the [archive verification guide](../docs/archive/LEAN_SOURCES.md) for full verification and its resource limits. |

The current file inventory and the immutable preservation baseline serve different purposes. Keep one current catalog; do not add another independent list of supposedly proved or unformalized results.

## Mathematical computation helpers

| Tool | Exact boundary |
| --- | --- |
| [alert_check.py](alert_check.py) | Two independent ordinary-number engines compare the supported fixed T* `B34/W9/U3` template schema at exactly `t=120` and `t=240`. The implementation rejects other shapes and epoch lengths. A pass is finite differential replay, not an all-width lemma or all-time witness. |
| [parametric_verify_r30.py](parametric_verify_r30.py) | Entry point for the R30 two-parameter decimal-return checker in its existing source package. Its mathematical scope remains that package's documented model. |
| [universal_edge_verifier.py](universal_edge_verifier.py) | Q50's exact one-parameter folded-pairword edge checker with affine normalization and physical guard conditions. Python execution and the underlying paper argument must not be relabeled as a registered Lean theorem. |

See also the [research table exporters](research/README.md), grouped by mathematical subject and kept separate from the verification and maintenance tools.

Run each helper with its documented input schema and preserve the associated source predicate, parameters and outcome. An abstract, bounded or conditional check cannot fill an unrelated physical-return hypothesis.

## Small Lean worker checkouts

Start with [small checkouts and durable evidence](AGENT_STORAGE.md) for
a first clone, an offline object cache or [evidence recovery](EVIDENCE_PACK.md).
Run [lean_worker.py](lean_worker.py) with Python 3 and Git with sparse checkout
support. Keep [worker_cache.py](worker_cache.py) beside it for offline use.
Give each worker a new directory outside the source checkout. Offline
`--cache` workers require a read-only mount by default. See the storage
guide for the explicit owner agreement needed on writable storage.

```sh
python3 tools/lean_worker.py ../p196-seed
python3 tools/lean_worker.py --seed ../p196-seed ../p196-worker
cd ../p196-worker
git switch -c my-local-proof
python3 tools/verify.py --rules-only
```

The first command fetches one tip of `main` with a blob filter, then checks
out root files, all of `lean/` and `tools/`, and the U44 regression test and
its lattice data. The profile covers both the main layout at `24312e30` and
the proposed U44 paths at `519f1ffb`. Recheck these paths after any moves.
Use `--branch NAME` for another branch and `--expect SHA` to reject a moving
tip before checkout. A failed tip check leaves the metadata-only clone at
the new destination. Both workers start detached. Create a local branch
before committing.

On the same computer, choose a destination outside all linked worktrees.
The `--seed` option creates a linked worktree at the seed's
original commit, even if the seed has since advanced. Git stores each fetched
blob once. Workers have separate source files, indexes and build directories,
but share branches, Git configuration and objects. Keep the seed directory
in place while linked workers exist. Use independent seeds across trust
boundaries. To retire a clean linked worker after saving its work, run
`git worktree remove` with its path from the seed.

### Restore omitted files

The local ref `refs/p196/worker-base` pins the entire original tree. At any
time, `git ls-tree -r refs/p196/worker-base` lists the original mode, object
ID and path for every file, including duplicate paths. To read a particular
original file use `git show refs/p196/worker-base:path/to/file`. Restoring
uncached blobs needs access to the remote. Git verifies their object IDs.

To add one directory at the **current** commit, run
`git sparse-checkout add '/research/orbit196/nongrowth-windows/source-history/actual-ancestry-and-growing-word-restrictions/'`, substituting the
needed subdirectory to limit the download. To restore all tracked paths at
the current commit, run `git sparse-checkout disable`. These commands affect
only the current worktree. Save local edits before changing the selection.

Run catalog generation, documentation checks, checkpoint audits and publication
from a complete checkout. A sparse checkout omits evidence, and the catalog
generator treats absent paths as deletions. Fetch any required historical
commits separately. Filtering reduces worker transfers and leaves repository
history intact.

## Historical document citations

The [research history guide](../docs/history/README.md) explains the exact historical document aliases retained by the current catalog. `source_coverage.document_moves` checks the published Markdown aliases against the canonical preservation map whenever that map is present. The catalog records the original citation as `former_path` and ranks an exact former-path query as an exact match. Only non-clickable literal source citations may use this historical fallback; broken clickable links still fail the reference audit.

The checkpoint reader selects retained tool bytes only for three exact frozen manifest identities and their named targets. A current tool already matching the expected digest remains the selected input. A different current tool may select its bound inert snapshot, while the existing SHA256, Git identity and byte-count checks still apply.

`test_document_moves.py` retains the four original published tests. `test_document_move_composition.py` adds eight tests for strict canonical-map agreement, path rejection, existing assessment and registry resolution, former-path ordering, exact retained-tool selection and literal prior-art provenance. Run the two suites on the selected current source:

```sh
python3 -m unittest discover -s tools -p 'test_document_move*.py' -v
```

The SOURCE proposal preserves these twelve cases without claiming execution. Actual test results belong to a separately retained current execution receipt. Historical workflow reports and tool snapshots do not establish current native acceptance.

## Historical maintenance-test data

The maintenance suites preserve their original manifest keys and assertions.
Their [frozen test-input plan](frozen_test_inputs.json) binds thirteen exact data
scopes, including the current physical paths and whole historical identities.
The [data-view helper](frozen_test_inputs.py) copies those selected bytes into
private temporary directories outside the repository. It never recreates
permanent compatibility directories, invokes Git or a network request, or runs
an archived program. Use a complete checkout containing the selected archives.

Thirty-four exact historical Lean provider texts and the original archival
manifest are embedded as inert test data. Their original module labels exist
only inside the temporary test views. They do not satisfy current active
imports, replace current proofs, or transfer historical native acceptance.

Whole-tree hashes or exact file identities must match before a view is used.
The helper rejects missing, ambiguous, symbolic, changed or oversized inputs.
It permits at most 4,096 files, 64 MiB per file, and 512 MiB per view and across
cached views; it checks a 600-second materialization deadline between file
operations. Temporary data is removed when the test process exits normally.
Filesystem stalls still require the enclosing test job's timeout.

Run the existing maintenance suites through the normal Python test command.
[The adapter's owned tests](test_frozen_test_inputs.py) cover exact copies,
tampering, path/symlink rejection, bounds, cleanup and plan identity. The CP431,
CP432 and CP433 suites additionally exercise their physical subject locations
without changing original proof-status assertions. Source review does not
establish that these new test cases have run.

The former Root797 preparation workflow is preserved as
[inert historical infrastructure](../docs/history/infrastructure/publication-workflows/preparation-maintenance/README.md).
It is not installed as a current publisher.

The historical organization reader keeps its exact 715-row binding document
at the original path or the canonical
`docs/audit/history/manifest-inputs/pre-organization-source-bindings.json` path.
It accepts exactly one location and checks the complete Git, SHA256 and byte
identity before a lazy lookup. The original manifest, source, ancestry and
expected-digest checks remain required; this routing adds no current proof
credit. [Four owned route tests](test_audit_historical_organization.py) exercise
both exact locations, missing/ambiguous/changed inputs, lazy lookup and the
unchanged original-evidence requirements. Their execution remains pending.

`check_checkpoint_folder_browser.py` remains the original-layout navigation
utility. Its command compares immediate `research/checkpoints` folders, so run
that command in an isolated worktree of the preserved original snapshot, not
against the reorganized subject tree. The current organization workflows run
its four offline function tests; they do not invoke that historical-layout CLI.
The canonical research navigation remains covered by the current catalog and
reference checks.
