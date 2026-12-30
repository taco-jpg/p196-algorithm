# Archived checkpoint execution logs

The [restoration index](execution-log-restoration.tsv) records 216 repeated logs removed from the live checkpoint directories. Each row binds its original path, mode, blob identifier, byte count and an identical copy still present in this snapshot. Of these copies, 202 are empty logs. The original attempt receipts and all distinct log content remain available.

The immutable archival tree is [9465c9f7bb63](https://github.com/taco-jpg/p196-algorithm/tree/9465c9f7bb63a5179c392737f5e1a66fe82ad4cb/research/checkpoints/2fda-native-symbolic). Git stores each distinct log blob once while the archival tree retains every original path. To reproduce an original execution packet, use a separate checkout with its original layout.

```sh
git worktree add --detach ../p196-checkpoint-archive 9465c9f7bb63a5179c392737f5e1a66fe82ad4cb
```

Use the original attempt inventory against that checkout. For a single log, read `git show 9465c9f7bb63a5179c392737f5e1a66fe82ad4cb:<original_path>`. Compare the bytes with the size in the restoration index and the output of `git hash-object --no-filters`. An empty replay log records only its original bytes. The associated result receipt determines the outcome.
