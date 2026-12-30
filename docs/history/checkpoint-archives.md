# W20 scalar seam checkpoint archives

Historical source-progress snapshots for the W20 scalar seam at period 240 are preserved in Git. The [restoration manifest](checkpoint-archives.json) binds each original path to the exact tree and checkpoint record. Its counts cover the physical directory. Internal receipts may also inventory evidence held elsewhere.

| Checkpoint | Contents | Archived files |
| --- | --- | --- |
| [CP431](https://github.com/taco-jpg/p196-algorithm/tree/e5cf080527138839260d082b26ee328f296a674e/research/checkpoints/494839-source-progress-cp431) | Seventeen-incoming sources, peer reviews, and Original43 recovery records | 24 |
| [CP432](https://github.com/taco-jpg/p196-algorithm/tree/e5cf080527138839260d082b26ee328f296a674e/research/checkpoints/494839-source-progress-cp432) | Original43 results, measured repair variants, and historical source drafts | 119 |
| [CP433](https://github.com/taco-jpg/p196-algorithm/tree/e5cf080527138839260d082b26ee328f296a674e/research/checkpoints/494839-source-progress-cp433) | Original43 custody records and Native44 preparation | 45 |
| [CP435](https://github.com/taco-jpg/p196-algorithm/tree/0df6163b8a95a7ba76045a16d99ce33ff3a3bd18/research/checkpoints/494839-source-progress-cp435) | Conditional source drafts filed after the cancelled Native44 run | 38 |

To extract a snapshot, set `path` to its `original_path` from the manifest. Use its `archive_commit` if the snapshot specifies one. Then run the following from a repository clone. The first command must print the snapshot's recorded `tree`.

```sh
revision=e5cf080527138839260d082b26ee328f296a674e
git rev-parse "$revision:$path"
git archive --format=tar "$revision" -- "$path" > checkpoint.tar
```

A shallow clone can fetch the pinned revision with `git fetch --depth=1 origin "$revision"`. Extract the tar archive in a separate directory to reproduce the original layout.
