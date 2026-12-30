# Runtime controls for the decimal first-palindrome attempts

The [restoration manifest](native-runtime-controls.json) records the exact copies
of three runtime controls retired from completed attempts. The listed canonical
paths retain the bytes and Git modes. The [source commit](https://github.com/taco-jpg/p196-algorithm/tree/e5cf080527138839260d082b26ee328f296a674e)
retains the complete original directory layout, its logs and its input manifests.

For a historical replay, use a detached worktree at the source commit. If a
shallow checkout lacks that commit, fetch it first.

```sh
git fetch --no-tags --depth=1 origin e5cf080527138839260d082b26ee328f296a674e
git worktree add --detach ../p196-first-palindrome-replay e5cf080527138839260d082b26ee328f296a674e
```

Follow the archived reproduction instructions in that checkout. To inspect an
individual retired file, use the exact path from the manifest with
`git show <source-commit>:<path>`. The file’s Git blob and mode are recorded in
each manifest entry.

