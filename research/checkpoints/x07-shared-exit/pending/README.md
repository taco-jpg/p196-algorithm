# Frozen follow-up status

The original ExitPalindrome source here now has completed compile, same-object replay and imported audits. Its path is retained to keep the original snapshot byte-identical. See [the checked results](../README.md). ExitGuard and ExitStability are still unverified at this revision.

## Historical status when first submitted

# Continuation beyond the checked 24-step exclusion

The parent [185615ff](https://github.com/taco-jpg/p196-algorithm/commit/185615ff2c5d16d06a783e54e9749b0a1de15a87) remains the completed 11-module exclusion.

* `ExitPalindrome.lean.in` asks for the exact palindrome clocks on all inputs k ≥ 4 through t = 24. The candidate is precisely k = 4, t = 6, with value 49985258994. The first strict compile exited 0 after 491.817 s. Its object SHA-256 was `3907777123585e265a5ffc22b556d09bd2cd48430054164af0cf35516136d494`. Replay and a separate imported audit are pending at this snapshot.
* `ExitGuard.lean.in` asks for the permanent lower bound after the first exit, sufficient to rule out any guarded width ≤ k at every positive time. The first bounded invocation timed out after 550 seconds on the shared executor. No Lean verdict was returned.
* `ExitStability.lean.in` is source-only. It aims at a uniform truth value across sufficiently large input widths **for every fixed finite clock window**. The proposed proof recovers literal rows by signed borrows and uses the exact imported `X07EndpointFactorRigidity.numerical_factor_rigidity` to derive a converse with the true cap and charge. Its cutoff may depend on the window.

The earlier failing Guard wrapper and original Palindrome compiler exit are recorded. All these additions remain outside the active build. No theorem is credited to this partial checkpoint.
