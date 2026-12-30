# First-hit verification runtime receipts

The checkpoint audit resolves the retired paths through the retained copy and checks the original digest from each frozen checkpoint manifest.

The original first-hit verification runs recorded the same runtime export receipt and archive index in 23 locations. The [retained copy](../../../../research/checkpoints/2fda-native-symbolic/checkpoint162_continuation/native-originals/attempt001/runtime-originals/) contains both original files. The [restoration record](runtime-restoration.json) lists every former path, the shared Git tree, and the two Git blob identities.

Open the [archived checkout](https://github.com/taco-jpg/p196-algorithm/tree/4b08db4a16b6b3a9f3017554ddc1a30a4bc06f3f/research/checkpoints/2fda-native-symbolic/checkpoint162_continuation/attempt009/full-originals/runtime-originals) to inspect the original evidence in place. To reproduce a run with its original layout, create a separate checkout from that same commit.

```sh
git worktree add --detach ../p196-first-hit-runtime 4b08db4a16b6b3a9f3017554ddc1a30a4bc06f3f
```
