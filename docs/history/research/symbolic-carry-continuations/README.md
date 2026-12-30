# Symbolic carry continuation archive

The archive preserves the original first-hit and carry-recurrence checkpoint, including failed runs and full reproduction inputs. The [restoration manifest](source_manifest.json) records the original Git tree and each omitted path. Every omitted nonempty file has a byte-identical retained copy. Empty files are kept in the original tree.

To reproduce a historical run, check out the original layout in a separate worktree.

```sh
git fetch --no-tags origin undefined
git worktree add --detach ../p196-symbolic-carry-original undefined
cd ../p196-symbolic-carry-original/research/checkpoints/2fda-native-symbolic/checkpoint162_continuation
```

Use the original checkpoint's commands and acceptance records in that worktree.
