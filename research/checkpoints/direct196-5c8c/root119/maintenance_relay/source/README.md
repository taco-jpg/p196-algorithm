# Exact maintenance artifact relay

This provisional research-branch packet reads one already-produced artifact from failed run 52624858656. It cannot invoke Lean, lean4checker, a native target, a provider build, repository maintenance, or a ref update. The original run executed zero proof actions because mandatory maintenance failed and its dependent native job was skipped.

The relay authenticates artifact 18187644053, its original run and commit, its complete ZIP length and SHA-256, and every member's bounded decompressed bytes and CRC. It emits the exact small result, declared-output list, working-tree status, activation guard, and failed-command logs with explicit size bounds. Large generated files and patches retain exact member identities and remain in the original complete artifact; no truncated content is represented as complete.

This is diagnostic transport only. It does not satisfy repository maintenance, generate or apply catalog changes, or enable a native job. The unchanged original native workflow remains blocked by its failed maintenance result. A future native successor must stage only genuinely generated outputs after review and pass every original full-checkout maintenance check before the unchanged native gates can run. No maintenance failure is waived, and no original failed attempt is relabeled.

The previous session 8810 remains HOST_LOSS_UNKNOWN and is neither read nor resumed. Only the owned temporary research branch may be advanced, with an exact expected-head lease. The main branch is not modified. The relay itself remains a provisional research artifact until the subsequent mandatory maintenance checks cover it.
