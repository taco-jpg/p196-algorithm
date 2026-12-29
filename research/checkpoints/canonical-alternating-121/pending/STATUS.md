# Five-observation follow-up under review

**All three sources in this directory are unverified proposals.** The last checked checkpoint is [855e7d2d](https://github.com/taco-jpg/p196-algorithm/commit/855e7d2d5d2e93fa7d58952988d9f1004d1ed30b). The proposal uses its unchanged `CarryMemory` provider. Copy each `.lean.in` to its own `.lean` filename outside the main build for verification.

* `FiveWeights` attempts to cancel the sixth measurement in the scalar modular law and express exactly when the first measurement can contribute. The first single-thread compiler attempt timed out at 150 seconds with exit 124. Its captured output is in [the first log](FiveWeights-1.log). A longer bounded retry is pending at this checkpoint.
* `SharpWindow` attempts a two-seed ordinary-decimal counterexample to a decoder that omits the first observation. The proposed witnesses are unrelated to membership of either seed in the 196 orbit.
* `CriticalMemory` attempts an explicit failure of naive four-term truncation on a particular true 196 window. It uses consecutive twenty-step kernel reductions to check the anchors and no externally accepted values. This would be a claim about a specific decoder, not the optimality of all conceivable ones.

The last two proposals have no compiler receipts at this checkpoint. Do not count any of the three as checked until a subsequent commit records the exact source, object, replay and imported audit. P196 remains open.
