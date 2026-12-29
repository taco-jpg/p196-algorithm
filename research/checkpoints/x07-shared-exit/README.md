# X07 common next exit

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

## Verification and reproduction

All sources here are excluded from the active build. For a standalone check, use Linux Lean 4.19.0 (6caaee842e94) with Std and [lean4checker e11f65c6](https://github.com/leanprover/lean4checker/commit/e11f65c651edd58d68ba260015d2bfde5102cd7f). No custom axiom, proof placeholder or native decision procedure is used. The repository-wide gates and main integration are separate.

The accepted input archive is the [corewidth artifact, run 51670841923](https://github.com/taco-jpg/p196-algorithm/tree/8da63378de1a63589e46ebec10b1fc29885a7aaf/research/checkpoints/serotine57-t5-full-gauge/accepted/a7267ae6/artifact-parts). Materialize its nine numbered parts at that checkout-relative path, retaining their original order. The complete 17,423,665-byte file has SHA-256 `79f259dd657d49563c460a50cb494d66e077a8b2c2afe7144de9d06c5aa8a82d`. The saved preparation script verifies this and extracts an exact source/object subset, including the existing X07EndpointFactorRigidity.no_larger_factor_of_leading_residue, PaperX07Predecessors.decimal_step_eq and X07FiveReturn.value_nines/value_zeros. No imported proof is replayed.

In a temporary working directory create `.work/{check,objects,log,cache}`. Copy the successful `check/*.lean.in` files to `.work/check/` removing only the final `.in`. Restore `prepare.py.txt`, `run.py.txt` and `run.sh.txt` under `.work/` without the final `.txt`. Run `python3 .work/prepare.py`. The sibling toolchain and checker locations are in these scripts. The raw invocations at each stage are in `log/`. Set `LEAN_PATH=$PWD/.work/objects:$PWD/.work/cache`. The initial three modules predate the additional `-DElab.async=false` option. The actual per-file logs take precedence.

The input pair identities are recorded in `inputs.json`. The file `hashes.json` records original SHA-256 values before the text transport suffix. Failed source attempts, including a thread-creation failure on the unsplit finite table, are retained under the corresponding log directory. Later finite tables use disjoint width groups to limit per-file work.

This is finite-time research. Decimal196, unrestricted recurrence and decimal Lychrel existence remain open.
