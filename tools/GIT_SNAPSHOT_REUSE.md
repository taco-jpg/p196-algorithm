# Compact custody of an unactivated, add-only historical snapshot

Use only for an independently reviewed, **unactivated, source-only** packet
whose producing Git commit added files and did not modify or delete previously
live paths. Do not use to remove needed active research inputs or running
workflows. Keep the exact producing commit reachable under an explicitly
reviewed immutable custody tag, plus an independently accessible recovery
copy. Do not allow an archival tag to become a substitute for originally
required verification or native acceptance.

The snapshot manifest binds the retained tag, producing commit and its exact
single parent, both tree IDs, complete add-only path count and SHA-256 of the
NUL-delimited Git inventory (path, mode, object type and blob ID). Every path
must be a regular Git file. It preserves the exact original path identities
even if the entire frozen packet has been removed from the live working tree.
Its metadata checker also requires that the original addition paths no longer
be tracked in the current checkout. It does not claim original payload bytes
were rehashed.

Before the maintenance gate, fetch the exact reviewed tag and its recorded
parent into an approved local checkout, retaining the corresponding source and
parent tree objects. Use your normal Git transport. A missing tag or tree is a
gate failure. This helper never requests network access or creates references.

Use the exact reviewed manifest file (not an untrusted replacement):

```sh
python3 tools/git_snapshot_reuse.py --repo . verify "$MANIFEST"
python3 tools/git_snapshot_reuse.py --repo . objects "$MANIFEST"
python3 tools/git_snapshot_reuse.py --repo . paths "$MANIFEST"
python3 tools/git_snapshot_reuse.py --repo . restore "$MANIFEST" "$FRESH_EXTERNAL_DIR"
```

The `objects` command lists the unique original Git blob IDs in deterministic
order. The `paths` command emits the exact original paths separated by NUL,
for an independent transaction review. It does not remove files. The
`restore` command requires complete local payload objects; it uses Git's
sequential batch reader, checks every restored raw blob against its Git hash,
computes an independent SHA-256 receipt for every logical path, and restores
the original executable mode. Restore fails closed without exposing completed
output if any file is absent or changed. The resulting path/bytes receipt is
not an execution receipt.

The CP434 Native44 frozen packet, if retired under this mechanism, retains the
entire original add-only commit under its immutable custody tag. Future
Native44 verification must first restore the exact packet into a separately
authorized, isolated checkout. Do not create or dispatch an activation merely
because the pointer verifies. Do not rerun earlier native computations or
claim that archival custody establishes any theorem.

Offline tests: `python3 -B -m unittest discover -s tools -p test_git_snapshot_reuse.py`.

The later [Native44 activation run](https://github.com/taco-jpg/p196-algorithm/actions/runs/52663769898)
is separately recorded by the cancellation manifest. Its observed job completed
with cancellation during checkout; the native restore/verification step was
skipped and the receipt preservation step failed. These are recorded workflow
observations, not claims independently reverified by the Git-only auditor.
The exact activation request itself is retained under its own reviewed tag.

## Pre-publication snapshot guard

Both `tools/research_catalog.py --write`/`--check` and
`tools/audit_checkpoints.py` reject loose copied repository trees beneath
`research/checkpoints/` before inventorying their contents. The standalone
metadata-only check is `python3 -B tools/checkpoint_snapshot_guard.py --repo .`.
It uses shared root layout, not agent names: at least 1,000 actual paths,
100 nested `lean/P196` sources, three `.github/workflows` YAML files, a root
README, a Lean registry and two additional repository directories. It does not
reject scoped evidence based on a large file count alone. The exact CP434
source tree fails this guard (90,435 paths, 6,590 Lean sources, 25 workflows,
220 registry files); the retired canonical tree passes. A valid compact
custody manifest must still pass the separate exact Git evidence audit.

This is a fail-closed local/canonical verification check, not a server-side
push prohibition. It cannot stop direct writes that bypass repository checks;
require those checks through normal GitHub repository rules when authorized.
For shallow canonical checkouts, prepare the exact custody refs before audit:
`python3 -B tools/prepare_git_evidence_refs.py --repo . --fetch-missing`.
