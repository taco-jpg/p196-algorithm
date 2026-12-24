# Exact original changed-source verification

Source commit: c8cf42b01cf6f21ff19028106d30c2d104460b4f. Base: 1e5e7663ac86cfbeeb5f54b962b9451c624652ac. Actual run 51647708768, job 159645688937, artifact 17792789568.

The original unchanged canonical gate passed source rules, compilation of 13 selected modules, 3 fresh official kernel replays, reuse of 10 exact accepted replay keys, and 74 imported endpoint axiom audits. This is a changed-source gate, not a whole-repository build or main activation. The existing SmallFlankObstruction dependency retains its original proof credit and exact original object; the two new mathematical modules are NeutralSmallSpacers and Incoming1000Prefix.

Actual workflow command, with BASE_COMMIT equal to the base above:

```sh
set -o pipefail
ulimit -v 8388608
timeout 1200 python3 tools/verify.py --changed "$BASE_COMMIT" --report-json "$RUNNER_TEMP/r17-adjacency-verification.json" 2>&1 | tee "$RUNNER_TEMP/r17-adjacency-verification.log"
```

The original job uses LEAN_NUM_THREADS=1, KERNEL_REPLAY_JOBS=1, KERNEL_REPLAY_BATCH_SIZE=1. The complete original job and verifier logs are retained, together with the untouched downloaded archive and report. Artifact-binding.json identifies every source, object, original trace, and recomputed canonical replay key. Researcher18 and researcher25 independently checked their respective endpoint evidence; their own receipts are retained.

The separate incoming1000-nine-boundary packet is source-reviewed and UNCOMPILED at this checkpoint. No result from that pending packet is certified by this gate. P196 remains unresolved.
