> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/x07-shared-exit/README.md).

# X07 common next exit

## Stopped for native handoff

The last fully checked standalone milestone is [fa7328b6](https://github.com/taco-jpg/p196-algorithm/commit/fa7328b6a48c2e99a76c3d7e190debb0084da181). The [pending handoff](native-handoff/README.md) preserves a subsequent compile-only refinement and two unchecked drafts. The active Work/Codex research on this branch has stopped. All attached jobs have exited. No build, replay, or audit was started after the stop instruction.

The ordinary integer under study is

`I(k) = (10^k − 1)(88 · 10^(k−2) + 22)`, with `k ≥ 4`.

Time zero is the last guarded input. Time one is the exit sum, including its factor `10^k − 1`. In particular, the first step is not an iteration on the unguarded quotient. The common entrance is identified by [PaperX07NextExit](https://github.com/taco-jpg/p196-algorithm/blob/24312e308a8bac32b6d3105f1531c98e688690c3/lean/P196/PaperX07NextExit/Main.lean) at `h = k−1` after four guarded steps from the returned quotient `11 · 10^(k−2)`. The entry theorem is referenced separately. No identification of a literal 196 iterate with this input is assumed.

The question is whether any of the first 24 positive ordinary iterates can equal `(10^m−1)q` for any `m>k` and any positive natural `q`. This includes unguarded multipliers and every larger exponent. The earlier full-family exclusions addressed input words of specified bridges.

## Checked 24-step result

[ExitMain.lean.in](check/ExitMain.lean.in) proves `X07SharedExit.no_larger_repunit`. Given any `k ≥ 4`, `1 ≤ t ≤ 24`, `m > k` and `q > 0`,

`Lychrel196.orbit ((10^k−1) * (88*10^(k−2)+22)) t ≠ (10^m−1)*q`.

The companion `after_entry` works at any actual time `s+t` given the literal integer equality at time `s`. Any larger guarded return after this input needs at least 25 additions. No positivity-time upper bound is placed on a subsequent unknown return.

* [ExitSlabs](check/ExitSlabs.lean.in) certifies ordinary decimal reversal on a least-significant-first word with two equal-length runs independently filled by zeroes or nines. It derives integer quadratic coefficients for the literal word and its reversal.
* [ExitQuadratic](check/ExitQuadratic.lean.in) checks 24 transitions on these words. It proves the orbit formulas for `k ≥ 18`. For example the fourth sum is `729300 X² + 691097 X − 6974`, with `X = 10^(k−2)`. For `k ≥ 34`, the 24 triples satisfy the hypotheses of the archived leading-residue exclusion with bound `1,100,000,000,000,000` and cutoff 2. This covers every larger exponent, including width-dependent choices.
* [ExitFinite](check/ExitFinite.lean.in) proves the finite test sound. Modules ExitF4, ExitF9, ExitF14, ExitF19, ExitF24, ExitF29 and ExitF33 cover widths 4–33, disjointly. For each of 24 positive clocks they check the actual step, every exponent from `k+1` through 83, and the strict inequality `x < 10^84−1` covering all larger exponents. All closed tests use Lean kernel reduction.

All eleven fresh modules compiled with warnings fatal and passed same-object kernel replay. The [separate imported audit](log/ExitAudit/audit.log) checked 45 declarations, using only `propext`, `Classical.choice` and `Quot.sound`. Both public conclusions use exactly these three axioms. The [main compile](log/ExitMain-04cdd7c849df/compile.log) and [main replay](log/ExitMain-04cdd7c849df/replay.log) exited 0. The original object for ExitMain has SHA-256 `a8ed83723daeb3fca98004317548ba3167be2e6f84ba27fb7177ba43d69f545f`.

To reproduce the completed module order after input preparation, run

```sh
bash .work/run.sh ExitSlabs ExitFinite ExitQuadratic ExitF4 ExitF9 ExitF14 ExitF19 ExitF24 ExitF29 ExitF33 ExitMain
LEAN_PATH="$PWD/.work/objects:$PWD/.work/cache" lean -j1 -DElab.async=false -DwarningAsError=true -R .work/check .work/check/ExitAudit.lean
```

The first partial snapshot was [9efdfd7](https://github.com/taco-jpg/p196-algorithm/commit/9efdfd7e97a9db0053a9f07463e92a1e5d943586). This completion supersedes its pending checks.

The [new objects](objects/exit24.zip) are stored in a 1,710,415-byte ZIP, SHA-256 `6f5bb84ea748f63f6e17a86d3abaacbffadb1f7789faa63e87ffca9b7d11e566`. For reuse, unpack them in `.work/objects/` with the immutable inputs served separately.

## Complete palindrome scan at times 0 through 24

The extension [ExitPalindrome.lean.in](pending/ExitPalindrome.lean.in) proves

`X07SharedExit.terminal_iff : ∀ k t, 4 ≤ k → t ≤ 24 → (Palindrome (orbit I(k) t) ↔ k = 4 ∧ t = 6)`.

The exceptional state is exactly **49,985,258,994** by `width_four_hit`. Inputs of width four therefore first hit a palindrome six additions after this last guarded input. The remainder of the scan follows the mathematical iteration even after the stopping test succeeds.

For k ≥ 18 the proof uses the verified quadratic row formulas at the actual input. Taking up to five low and reflected high digits of the canonical decimal words produces a mismatch at every clock. This includes the near-match at step fifteen. For k = 4…17 a separate kernel reduction checks the ordinary decimal test at all 25 clocks and a general induction proves the scan sound.

The exact source (SHA-256 `e2e46cd4a977212196b3d8b8428ee92f2f51b91e01bc4646e14d327fd0ce586e`) first appeared in [8a4acec](https://github.com/taco-jpg/p196-algorithm/commit/8a4acec28cbb8ca4303d9721c07de92af913bd90). The original object SHA-256 is `3907777123585e265a5ffc22b556d09bd2cd48430054164af0cf35516136d494`. The [object archive](objects/palindrome.zip) is 93,653 bytes and has SHA-256 `e97843755d6e1c038e6685f7a2e3b67a5d9970dc316775d3e95887890dcc05de`. The [strict compiler](log/ExitPalindrome-e2e46cd4a977/compile.log) and [same-object replay](log/ExitPalindrome-e2e46cd4a977/replay.log) both passed. Import the eleven prior objects, then compile only ExitPalindrome or reuse the pinned object for the separate [type and axiom check](log/ExitPalindromeAudit/audit.log).

All seven imported endpoint checks passed. The exact axioms of `terminal_iff` are `propext` and `Quot.sound`, and `width_four_hit` uses no axioms. The original source path in the pending folder is retained for provenance. Copy it to `.work/check/ExitPalindrome.lean` before invoking the recorded compiler command.

## Positive-time floor and stabilization at arbitrary finite horizons

[ExitGuard](pending/ExitGuard.lean.in) establishes `persistent_floor` for every k ≥ 4 and every positive clock t. The ordinary iterate is at least (10^k−1)10^k, so every guarded representation has exponent m>k. Combining this with the finite unconditional larger-divisor exclusion gives [guard_delay](log/ExitGuardAudit-c36935958eb8-resume/audit.log). Every such return has t≥25. The [compiler](log/ExitGuard-ef59b95aeaad-resume/compile.log), [kernel replay](log/ExitGuard-ef59b95aeaad-resume/replay.log) and five imported checks passed. The [source and object hashes](pins/ExitGuard.json) cover the same source as in the earlier timeout. The floor and lower-exponent exclusion depend on propext and Quot.sound. The delay also uses Classical.choice.

[ExitStability](check/ExitStability.lean.in) proves `fixed_clock_form` without any orbit hypothesis. For every t there are s≥4 and an integer quadratic p with leading coefficient at least 2 such that the ordinary clock-t integer from I(r+s) equals p(10^r) for every r≥0. To propagate to the next time, `realize_quad` shifts the width and realizes the exact integer as two variable decimal runs with explicit borrow flags between three fixed digit blocks. The existing literal reversal proof for those runs supplies the successor quadratic.

In the tail where X=10^r exceeds both 64 B² and B·10^s for B≥1 bounding all three coefficient magnitudes, `larger_guard_iff` reduces the existence of a larger guarded exponent to `Predicted p s`. Write p(X)=aX²+bX+c. There are two alternatives.

* There exist j>s and u≥1 with a=10^j u, b=−(10^j c+u), (u−c) mod 9=2 and either u<10^j or u=10^j and c>0.
* b=0, −c>0, (−c) mod 9=2 and either a or −c is the other times a nonnegative integer power of ten.

Necessity reuses the imported `X07EndpointFactorRigidity.numerical_factor_rigidity`. The converse constructs guarded witnesses including the charge and strict upper bound on the quotient. Thus `fixed_clock_criterion` gives one predicate for each fixed clock, and `finite_history_stability` gives

`∀ T, ∃ K≥4, ∀ k,l≥K, ∀ t≤T, Larger k (orbit (input k) t) ↔ Larger l (orbit (input l) t)`.

The threshold may depend on T. This result does not decide whether a positive return happens. The [compiler](log/ExitStability-53a04b6a4ca5-resume/compile.log), [kernel replay](log/ExitStability-53a04b6a4ca5-resume/replay.log) and [26 imported checks](log/ExitStabilityAudit-d8600638acd8-resume/audit.log) passed. The last four endpoints depend only on propext, Classical.choice and Quot.sound. See [exact source and object hashes](pins/ExitStability.json). The earlier draft is preserved at [pending/ExitStability.lean.in](pending/ExitStability.lean.in).

The two [original checked objects](objects/guard-stability.zip) are 624652 bytes compressed with SHA-256 `1108ffeff4a0fac45f9454c57371b25a9ebeb3057f91cc22000ae0156b29eb58`. For standalone checking, restore the previous modules, copy the successful guard source from the pending folder as `.work/check/ExitGuard.lean` and the successful stability and audit sources from the check folder, dropping the final .in. Use the commands at the top of the individual logs, one stage at a time. This revision used one low-priority Lean thread with a 35-second CPU and 100-second wall limit per stage after acquiring the shared build lock.

## Joint history of actual terminal and guarded states

[ExitHistory](check/ExitHistory.lean.in) uses exact canonical reversal and the existing small-multiple lemma twice. At a fixed clock the palindrome test on all sufficiently large widths reduces to equality between the slab polynomial and its flipped polynomial. This remains valid with a zero units digit. The separate guard predicate quantifies over every exponent, and `X07GuardBridge.guarded_nonpal` excludes a simultaneous hit.

The endpoint `joint_history` shows that both event flags agree at every positive clock through T once k and l exceed a threshold depending on T. Consequently `first_event_alternatives` gives either a common first clock t≥25 of one common kind for all sufficiently large widths or absence of either kind of event on a width tail for each finite horizon. This result alone does not distinguish the alternatives.

[Strict compiler](log/ExitHistory-0f90bbe39d5a-resume/compile.log), [same-object replay](log/ExitHistory-0f90bbe39d5a-resume/replay.log) and [11 imported checks](log/ExitHistoryAudit-f7185b86086a-resume/audit.log) passed. Both endpoints use propext, Classical.choice and Quot.sound. See [exact pins](pins/ExitHistory.json) and the [original object](objects/history.zip), 227329 bytes compressed with SHA-256 `348cead194f2f7d3a707c3074f4d0867f1d21b788d459984f53d3a55cf9b49f7`. Import ExitPalindrome, ExitGuard and ExitStability before this file.

## Return time grows at least linearly with the starting width

For I(k) as above, [ExitDelay.width_delay](check/ExitDelay.lean.in) proves the following without any quotient cap or residue condition.

`k≥4, t>0, m>k, q>0, orbit (I k) t = (10^m−1)q  ⇒  25≤t ∧ k+36≤4t.`

The endpoint is `X07SharedExit.width_delay`. For any guarded representation at any exponent, `return_width_delay` gives the same delay. Given an actual equality at time s, `actual_width_delay` proves m>k and both lower bounds for a guarded state at s+t. In particular `no_fixed_returns` eliminates all positive-time guarded returns through every T with 4T<k+36. The earlier history alternative now reduces to `terminal_or_escape`. A common eventual first event at a fixed positive time must be a palindrome. The alternative allows the first event to move to unbounded times or never occur.

[ExitBlocks.positive_trajectory](check/ExitBlocks.lean.in) starts from the exact clock-12 coefficients and propagates three positive blocks separated by zeroes. Write n=t−12 and w=10+n. For k≥18 and k≥12+2n the ordinary state has the form

`10^u a X² + b X + c`, where `X=10^(k−2−n)`, `n≤u≤2n`, `10^(w−1)≤a<10^w`, `0<b<10^(w+u)`, `0<c<10^w`.

The three blocks a,b,c have widths w,w+u,w. Reversal is literal. The two outside blocks gain one place per time step and the middle block gains two or three depending on the leading carry. The same triple works across all widths in the stated range.

If a positive multiple of dX−1 equals this quadratic, `factor_excess` gives integers v,E≥1 with E=dv−10^u a and EX=b+v+dc. For d=10^j, either d or 10^u divides E. In both cases d≤E·10^w. This yields the explicit obstruction `blocks_no_factor`, used in `cone_no_divisor` for every m≥k−2−n when k≥13+4n and k≥23+3n. The original 24-step certificate covers the short clocks.

Both modules passed strict Lean 4.19.0 and official same-object kernel replay. The three principal endpoints positive_trajectory, width_delay and terminal_or_escape depend on propext, Classical.choice and Quot.sound.

|Module|Exact files|Strict Lean|Kernel replay|Separate imported audit|
|---|---|---|---|---|
|ExitBlocks|[pins](pins/ExitBlocks.json)|[compile](log/ExitBlocks-5c5eacc50fc2-resume/compile.log)|[replay](log/ExitBlocks-5c5eacc50fc2-resume/replay.log)|[6 checks](log/ExitBlocksAudit-7e0206cb311f-resume/audit.log)|
|ExitDelay|[pins](pins/ExitDelay.json)|[compile](log/ExitDelay-527a5ebb20e2-resume/compile.log)|[replay](log/ExitDelay-527a5ebb20e2-resume/replay.log)|[11 checks](log/ExitDelayAudit-3d3ac7e3cf9b-resume/audit.log)|

The [two original objects](objects/blocks-delay.zip) are 525216 bytes compressed with SHA-256 `0abb9c00e87bfa212b8ce01ef9aa8bdd4a15bba52498ee52f27e2142016c2c9b`. Restore ExitHistory first and then these modules in table order.

## Verification and reproduction

All sources here are excluded from the active build. For a standalone check, use Linux Lean 4.19.0 (6caaee842e94) with Std and [lean4checker e11f65c6](https://github.com/leanprover/lean4checker/commit/e11f65c651edd58d68ba260015d2bfde5102cd7f). No custom axiom, proof placeholder or native decision procedure is used. The repository-wide gates and main integration are separate.

The accepted input archive is the [corewidth artifact, run 51670841923](https://github.com/taco-jpg/p196-algorithm/tree/8da63378de1a63589e46ebec10b1fc29885a7aaf/research/checkpoints/serotine57-t5-full-gauge/accepted/a7267ae6/artifact-parts). Materialize its nine numbered parts at that checkout-relative path, retaining their original order. The complete 17,423,665-byte file has SHA-256 `79f259dd657d49563c460a50cb494d66e077a8b2c2afe7144de9d06c5aa8a82d`. The saved preparation script verifies this and extracts an exact source/object subset, including the existing X07EndpointFactorRigidity.no_larger_factor_of_leading_residue, PaperX07Predecessors.decimal_step_eq and X07FiveReturn.value_nines/value_zeros. No imported proof is replayed.

In a temporary working directory create `.work/{check,objects,log,cache}`. Copy the successful `check/*.lean.in` files to `.work/check/` removing only the final `.in`. Restore `prepare.py.txt`, `run.py.txt` and `run.sh.txt` under `.work/` without the final `.txt`. Run `python3 .work/prepare.py`. The sibling toolchain and checker locations are in these scripts. The raw invocations at each stage are in `log/`. Set `LEAN_PATH=$PWD/.work/objects:$PWD/.work/cache`. The initial three modules predate the additional `-DElab.async=false` option. The actual per-file logs take precedence.

The input pair identities are recorded in `inputs.json`. The file `hashes.json` records original SHA-256 values before the text transport suffix. Failed source attempts, including a thread-creation failure on the unsplit finite table, are retained under the corresponding log directory. Later finite tables use disjoint width groups to limit per-file work.

This is finite-time research. Decimal196, unrestricted recurrence and decimal Lychrel existence remain open.
