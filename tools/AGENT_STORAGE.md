# Small P196 checkouts and durable evidence

**For one task**, start with a shallow, filtered checkout. **For several
trusted workers on one computer**, use a private seed and a separate linked
worktree per worker. A seed shares Git objects. Each worktree has its own
index, files and Lean build directory. Linked worktrees share refs and some
configuration, so use separate seeds across trust boundaries.

## Start small

Start in a new private directory. Use a recent Git supporting filtered
clones, sparse checkout and worktree-specific configuration. Use Python 3
for the helpers. If you have an existing trusted copy of the tools, skip
this clone and use that copy in the next section.

```sh
umask 077
git clone --depth=1 --single-branch --branch main --no-tags \
  --filter=blob:none --sparse https://github.com/taco-jpg/p196-algorithm.git p196
git -C p196 sparse-checkout set tools
git -C p196 rev-parse HEAD
```

Check the full commit against your assignment before running project code.
For a single source inspection, use `git -C p196 sparse-checkout add lean`.
Depth limits history. The filter defers file downloads until needed. Sparse
selection keeps the checkout small. Select directories before requesting
individual missing files so Git can batch their downloads.

## Share an exact revision

Run the following commands from the parent directory of `p196`. Set `rev`
to the approved full commit. The example takes it from the checked copy.
Every destination must be new, outside existing checkouts and the object
store. One owner should manage seed creation and worker registration.

```sh
umask 077
rev=$(git -C p196 rev-parse HEAD)
python3 p196/tools/lean_worker.py seed --branch main --expect "$rev"
python3 p196/tools/lean_worker.py worker-a --seed seed --expect "$rev"
python3 p196/tools/lean_worker.py worker-b --seed seed --expect "$rev"
```

If the remote branch advanced, confirm the intended revision before trying
a new destination. A failed fresh clone can leave a directory without a
checkout. Keep the original seed at its registered path and use it only for
coordination. In each worker, create a unique local branch before committing.

**Offline alternative.** For separate local refs and configuration, skip all
three helper commands above. Use a trusted, complete Git object directory
that the same user owns and explicitly agrees to retain. Set `OBJECTS` to
its stable absolute path on a read-only mount. Keep all objects on that
mount without symlinks or writable submounts. Run one command per worker.

```sh
python3 p196/tools/lean_worker.py worker-a --cache "$OBJECTS" --expect "$rev"
python3 p196/tools/lean_worker.py worker-b --cache "$OBJECTS" --expect "$rev"
git -C worker-a remote
```

**Writable stores require separate consent.** On Git 2.56.1, changing
sparse patterns or staging duplicate content can refresh modification
times on a borrowed pack or loose object. Even a pack with mode 0444 can
have its timestamp changed by its owner. The helper checks the mount flags
before creating a worker. If the mount is writable or the system cannot
confirm read-only access, use a separate seed or a dedicated retained
cache whose owner explicitly permits these timestamp updates. Only in
the latter case add `--allow-cache-mtime` to each `--cache` command.
This flag grants no permission to change object contents or run maintenance.
Keep the same access restrictions for the worker's entire lifetime.

Offline workers have independent Git directories and no remote. Use an
existing parent directory. A missing object can leave a metadata-only
destination. After the owner restores the pinned objects, retry with a
fresh destination. Each worker borrows the pinned objects. Use a
complete donor with no chain of alternates. Keep the revision reachable
through a retained ref and the directory accessible until every borrower
has saved and independently verified all new commits and outputs. Never prune,
repack, move or change another worker's objects. An active checkout needs
specific permission before it can serve as a donor. No automatic network
fallback takes place. If the donor disappears, preserve local work and
restore access before continuing.

In both modes keep writable Lean build directories private. Only reuse
read-only imports after matching source and object digests, toolchain
version and accepted verification receipts.

## Verify and expand deliberately

```sh
git -C worker-a rev-parse HEAD
git -C worker-a sparse-checkout list
(cd worker-a && python3 tools/verify.py --rules-only)
```

The worker profile targets the main layout at `24312e30`, including the
U44 regression and its lattice input, plus the proposed U44 paths at
`519f1ffb`. Check the fixture paths before using another layout. To
inspect a specific checkpoint, select its directory in just the worker
that needs it.

```sh
git -C worker-a sparse-checkout add '/research/orbit196/nongrowth-windows/source-history/actual-ancestry-and-growing-word-restrictions/'
```

Use a complete checkout for the [publication checks](README.md). With
sufficient space, `git -C worker-a sparse-checkout disable` restores the
current tree. A filtered clone needs network access for missing objects.
A depth-one checkout still needs the exact comparison base and any pinned
historical sources required by verification. To compare the full mapping
without materializing every blob, compare `git ls-tree -rz HEAD | sha256sum`
in the worker and the trusted source. Also compare `git write-tree` with
`git rev-parse 'HEAD^{tree}'` before any edits. The two IDs should match.

At `24312e308a8bac32b6d3105f1531c98e688690c3` the full depth-one pack
used 512,083,947 bytes. A fresh filtered worker used 16,644,223 pack bytes
and materialized 7,872 paths totaling 94,782,543 bytes. A second linked
worker added zero pack bytes and a separate working tree. These are local
observations. The complete working tree held 25,635 paths and 1,327,141,558
bytes. Borrowing the full verified cache added no pack bytes. The original
cache still occupies disk space. Transfer size, filesystem allocation and
build caches vary.

At that exact revision the SHA-256 of `git ls-tree -rz HEAD` was
`0c70a80a9b0a6e348d61399592a762e7761557ddfffdd58d44ea7a413cc4ce4c`.
An offline restore of `docs/CURRENT_STATE.md` using sparse checkout yielded
60,854 bytes, SHA-256
`06e71e0483dcebc047cea099e21bfbf7fd8e2c34d2441f20461d593d69ee37f4`.

Before retiring any worker, check its status, save untracked outputs and
retain commits on a named branch. Verify recovery first. Only the owner
should remove a clean worktree through Git. Keep the seed and any donor
until all dependents have finished.

## Preserve new evidence

Use the [evidence packaging guide](EVIDENCE_PACK.md) for new bulky outputs.
Keep source, small receipts and the content-addressed manifest in review.
Verify restored bytes in a fresh directory and reproduce the documented
command on the pinned source and toolchain. Record the original outcome,
including unsuccessful runs. A matching digest establishes byte identity.
Mathematical acceptance still requires the project verification gates.

Keep the original payload until there is an independently verified durable
copy. Local packaging alone cannot preserve data after a workspace expires.
Choosing a release destination and retention policy is a separate maintainer
decision. The helpers perform no uploads or historical migrations.
