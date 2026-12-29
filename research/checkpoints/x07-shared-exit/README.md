# X07 common next exit

The ordinary integer under study is

`I(k) = (10^k − 1)(88 · 10^(k−2) + 22)`, with `k ≥ 4`.

Time zero is the last guarded input. Time one is the exit sum, including its factor `10^k − 1`. In particular, the first step is not an iteration on the unguarded quotient. The common entrance is identified by [PaperX07NextExit](https://github.com/taco-jpg/p196-algorithm/blob/24312e308a8bac32b6d3105f1531c98e688690c3/lean/P196/PaperX07NextExit/Main.lean) at `h = k−1` after four guarded steps from the returned quotient `11 · 10^(k−2)`. The entry theorem is referenced separately. No identification of a literal 196 iterate with this input is assumed.

The question is whether any of the first 24 positive ordinary iterates can equal `(10^m−1)q` for any `m>k` and any positive natural `q`. This includes unguarded multipliers and every larger exponent. The earlier full-family exclusions addressed input words of specified bridges.

## Partial checkpoint

Strict Lean compilation and same-object kernel replay have passed for ExitSlabs, ExitFinite, ExitF4, ExitF9, ExitF14 and ExitF33. In particular `exclude4` through `exclude18` and `exclude33` cover each indicated input for every time from one through 24. The executable predicate verifies every ordinary step, tests every possible larger exponent through 83 and proves the strict numerical bound that discards all remaining exponents. The checked reusable `Slab.transition` proves a single physical step uniformly in the gap length.

ExitF19, ExitF24, ExitF29 and ExitQuadratic remain pending at this snapshot. The intended large-width proof certifies a quadratic with parameter `10^(k−2)` from two variable decimal runs. It would then consume the archived leading-residue theorem at `k ≥ 34`. No all-width conclusion or completed endpoint axiom audit is claimed in this snapshot. Review the finite-group staging and the symbolic hypotheses independently of the still-running checks.

## Verification and reproduction

All sources here are excluded from the active build. For a standalone check, use Linux Lean 4.19.0 (6caaee842e94) with Std and [lean4checker e11f65c6](https://github.com/leanprover/lean4checker/commit/e11f65c651edd58d68ba260015d2bfde5102cd7f). No custom axiom, proof placeholder or native decision procedure is used. The repository-wide gates and main integration are separate.

The accepted input archive is the [corewidth artifact, run 51670841923](https://github.com/taco-jpg/p196-algorithm/tree/8da63378de1a63589e46ebec10b1fc29885a7aaf/research/checkpoints/serotine57-t5-full-gauge/accepted/a7267ae6/artifact-parts). Materialize its nine numbered parts at that checkout-relative path, retaining their original order. The complete 17,423,665-byte file has SHA-256 `79f259dd657d49563c460a50cb494d66e077a8b2c2afe7144de9d06c5aa8a82d`. The saved preparation script verifies this and extracts an exact source/object subset, including the existing X07EndpointFactorRigidity.no_larger_factor_of_leading_residue, PaperX07Predecessors.decimal_step_eq and X07FiveReturn.value_nines/value_zeros. No imported proof is replayed.

In a temporary working directory create `.work/{check,objects,log,cache}`. Copy the successful `check/*.lean.in` files to `.work/check/` removing only the final `.in`. Restore `prepare.py.txt`, `run.py.txt` and `run.sh.txt` under `.work/` without the final `.txt`. Run `python3 .work/prepare.py`. The sibling toolchain and checker locations are in these scripts. The raw invocations at each stage are in `log/`. Set `LEAN_PATH=$PWD/.work/objects:$PWD/.work/cache`. The initial three modules predate the additional `-DElab.async=false` option. The actual per-file logs take precedence.

The input pair identities are recorded in `inputs.json`. The file `hashes.json` records original SHA-256 values before the text transport suffix. Failed source attempts, including a thread-creation failure on the unsplit finite table, are retained under the corresponding log directory. Later finite tables use disjoint width groups to limit per-file work.

This is finite-time research. Decimal196, unrestricted recurrence and decimal Lychrel existence remain open.
