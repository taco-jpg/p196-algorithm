> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/x07-shared-exit/native-handoff/README.md).

# X07 native handoff

The Work/Codex lane on [PR 529](https://github.com/taco-jpg/p196-algorithm/pull/529) is stopped. The latest complete standalone verification is [fa7328b6a48c2e99a76c3d7e190debb0084da181](https://github.com/taco-jpg/p196-algorithm/commit/fa7328b6a48c2e99a76c3d7e190debb0084da181). For k≥4, t>0, m>k and q>0, the equality orbit (I k) t = (10^m−1)q implies 25≤t and k+36≤4t. Guarded returns of any exponent force m>k. See [the full checked record](../README.md), [delay source](../check/ExitDelay.lean.in) and [imported audit](../log/ExitDelayAudit-3d3ac7e3cf9b-resume/audit.log). There is no claim of solving the 196 problem.

## Pending sources outside the active build

* [ExitThird.lean.in](ExitThird.lean.in) completed strict Lean 4.19.0 compilation before the stop. The [captured output](ExitThird.compile.log) records exit 0 and object SHA-256 a431e44454e3dc7593d111475c17c0326144c933cc633ce865811b102bff0eb6. Its local source hash prefix was 5be4c9f0eee4. The object was not uploaded, replayed or imported for an axiom audit. This is compile-only. The earlier [failed variant](failed/ExitThird-685e57446cc4.lean.in) applied the power-add rewrite to the wrong subexpression at line 26. The subsequent version specifies the two exponents explicitly.
* [ExitEdge.lean.in](ExitEdge.lean.in) is an uncompiled draft for diagonal_palindrome, diagonal_first and diagonal_escape, with representative width 18+2n at time 24+n.
* [ExitGeometric.lean.in](ExitGeometric.lean.in) is an uncompiled, incomplete draft left exactly where work stopped. It ends inside namespace X07SharedExit. The target is a multiplicative lower bound on guarded re-entry widths via the existing DecimalWidthGrowth potential.

The next obligation for the native owner is to reproduce the compile-only module from the exact earlier dependencies and subject third_delay and third_actual to same-object replay and imported type/axiom audit. The candidate stronger inequality is k+41≤3t. Neither it nor either uncompiled draft is counted as a completed research result in this handoff.

## Coordination

The prior private workspace keys for this lane were `p196-x07-shared-exit-176L-66-unrestricted-larger-divisor-steps-four-and-beyond`, `p196-x07-shared-exit-24-all-guard-exponents-and-physical-palindrome-census`, `p196-x07-eventual-guarded-return-iff-for-actual-slab-trajectories-affine-and-quadratic-cases` and `p196-x07-every-fixed-clock-eventual-guard-return-constancy-via-total-slab-regeneration`. The original private session and random join key did not survive the prior interruption. There was no duplicate registration and no new private finish or transfer acknowledgement. [The shared coordination record](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8172345045) and PR 529 identify the public work. The original claims can be reconciled by the native coordinator. No private session material is included.

No process remains running for this lane. No branch deletion, merge or automatic continuation is scheduled.
