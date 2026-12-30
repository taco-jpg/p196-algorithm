# One equal-length obstruction for the four remaining reset tables

The decimal 196 conjecture is unresolved. This checkpoint answers the four open cases in the [compact terminal search](../folded-dfa-196-fusion/compact-terminal-search/README.md) at `e6d0e2734b22fa0d689001bbb089ecf7da050c6b`. It reuses the original Horn closure, safety rows, one-hot constraint and seed. No terminal saturation or new search over millions of product nodes is needed.

## Result

At time 74, counting the starting number 196 as time zero, the folded pair word is `rbhqjgdjgkiqdmlpc` with center coefficient 6. Compare `b`, thirteen copies of `a`, then `fsn`, with the same center. Both inputs have exactly 17 pairs. The second is the folded word of 10000000000000599349000000000000000. It reaches 44440000000030985599558903000000004444 in eleven ordinary additions. It is a substitute. No assertion puts that integer on the orbit of 196.

| Reset round | Table size | Required edges | Common state | Lean exclusion |
| --- | ---: | ---: | ---: | --- |
| 2 | 1788732 | 29 | 1048006 | `excludes2` |
| 3 | 1788702 | 29 | 1048030 | `excludes3` |
| 4 | 2423928 | 30 | 1683238 | `excludes4` |
| 5 | 2423956 | 30 | 1683230 | `excludes5` |

[Lean proofs](PaddedAliases.lean.in) in `Fusion196.Padded` reuse `initial_accept` through time 41, then check every intervening transducer edge and terminal via `walk_ok`. The witnesses for the substitutions use `Fusion196.Loops.check_ok`. They consist of nine transfers for `efoC` and ten for `fsnE`, ending in a forbidden low word. A self-loop at the same cut in every transfer handles all additional zeros. For every passing Boolean certificate and every natural n, `efoC_rejected` and `fsnE_rejected` forbid the two words with **5+n** zero pairs after the leading 1. The literal suffixes are [4,5,14] with center 2 and [5,18,13] with center 6. The letters C and E encode those centers. The five `separate` theorems use actual forced inputs at times 59, 74, 96, 109 and 118. A substitute with thirteen zeros takes n = 8.

[ResetTraces](ResetTraces.lean.in) uses only 29 or 30 explicit transitions for each round. The kernel checks both paths, including exact length and center, and excludes **every** completion of each fragment under `checkBooleanCertificate196`. This leaves all other transitions and all terminal choices free. It does not assert that every conceivable reset counter fails.

The external [matrix replay](verify_tables.py) reconstructs each complete matrix using the predecessor's original functions and emitter, compares all four SHA-256 hashes and walks the two paths from state 0. [The receipts](matrix-paths.jsonl) also contain independent traces at time 96 and time 109 or 118. Matrix generation, file hashes, the mapping from bytes to the explicit Lean edge fragments and the displayed ordinary decimal values are executable evidence. The logical refutations use the folded transducer directly. No trusted arithmetic oracle or inference from a resource limit enters them.

## Replay and scope

Run in this directory with Python 3.11 or later, GCC with C++20, Lean 4.19.0 and Bash.

```sh
bash run.sh quick
FILTER6=/absolute/path/to/filter6.dfa bash run.sh tables
CHECKER=/absolute/path/to/lean4checker bash run.sh lean
```

The filter is the entry `filter6.dfa` of the project Round 2 ZIP (SHA-256 `3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54`). Its full digest is checked before use. The quick mode regenerates the Lean inputs. The table mode replays the exact formerly open cases. The Lean mode builds the [25 dependencies](dependencies.sha256) in order unless supplied via P196_LEAN_OBJECTS. The source files and the verifier logs are preserved outside the active tree. The compiler used `lean -j2 -o MODULE.olean MODULE.lean`, Lean 4.19.0 commit 6caaee842e94. Both modules exited 0 and their new declarations replayed with `lean4checker -v PaddedAliases ResetTraces` at upstream e11f65c651edd58d68ba260015d2bfde5102cd7f. The endpoint audits report only propext and Quot.sound, or no axioms. [Build timings](build.log) list dependency, elapsed seconds and status. This is a standalone checkpoint from a pinned source subset. Full repository verification and integration with the moving catalog are separate.

The witnessed defect persists even with any statistic of exact length or the product of these four final-state observations. The concrete 17-pair test should precede any larger search reusing these transition recipes. A general safety proof for the original seed still requires a different invariant or a direct argument.
