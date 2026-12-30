# Empty outputs from archived computations

The [restoration manifest](empty-computation-outputs.json) records 533
empty output paths in their [original Git snapshot](https://github.com/taco-jpg/p196-algorithm/tree/085c86967571ba6478494e78f03100df3157c750).
Every path has the same recorded zero-byte blob and file mode. The output still
linked from the current research notes remains at its original path.

For a reproduction that needs the original layout, open a detached worktree.

```sh
git fetch --no-tags --depth=1 origin 085c86967571ba6478494e78f03100df3157c750
git worktree add --detach ../p196-runtime-evidence 085c86967571ba6478494e78f03100df3157c750
```
