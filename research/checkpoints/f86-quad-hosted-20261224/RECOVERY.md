# Hosted continuation of the existing quadruple query

The second Functions runtime replacement interrupted cell g13:27 after authenticated chunk 15. Chunks 16–18 have UNKNOWN execution outcomes. The retained boundary is commit 872be24bfca955719056919323a388c1a8a9c492, actual row 108, cursor 3211, 640000 complete source states and 24320000 local assignments. This controller restores that exact durable boundary; it does not claim that unknown lost CPU work never ran.

The original query program and input are unchanged. All 16 retained chunk digests, the complete phase/state memo and every completed actual-row frontier are authenticated before continuation. Each new chunk is serialized, fsynced, hashed and included in the checkpoint before another advance call. Completed batches are uploaded before the next process. Discovery is uploaded before the single original analysis call. Attempt reruns are refused until previous outputs are reconciled.

This branch is a concrete, read-only-permission native CI continuation. It does not write remote refs or publish to main. It does not run old pair, triple or finite-width domains. It supplies no theorem acceptance: a resulting witness or forcing certificate still needs Lean 4.19 compilation, unchanged canonical replay and axiom audits. P196 remains undecided.

Reproduction uses the exact candidate checkout with its parent restored (fetch-depth 2), Node 22, GITHUB_RUN_ATTEMPT=1, RUNNER_TEMP and the immutable manifest. Commands are in .github/workflows/research-f86-quad-hosted.yml. All output files remain under RUNNER_TEMP/f86-quad-hosted and in the actual job artifacts.
