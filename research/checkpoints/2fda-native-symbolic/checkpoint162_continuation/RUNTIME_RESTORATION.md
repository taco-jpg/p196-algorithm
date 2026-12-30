# Restore historical checkpoint runtime records

The repeated runtime indexes, logs, receipts, and restoration records share exact payloads. The [restoration manifest](runtime-restoration.json) records each retired path, its surviving copy, and the original Git blob, mode, byte count, and SHA-256. The original checkpoint layouts and manifests are available together at the immutable source commit.

Use an isolated Git worktree for the original reproduction commands.

```sh
git fetch --depth=1 origin e5cf080527138839260d082b26ee328f296a674e
git worktree add --detach ../p196-historical-runtime e5cf080527138839260d082b26ee328f296a674e
```
