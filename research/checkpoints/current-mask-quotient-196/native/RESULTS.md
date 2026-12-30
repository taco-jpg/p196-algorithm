# Current-mask congruence quotient: native implementation

## Scope

This change reduces a candidate DFA for the exact current eleven-bit terminal-mask assignment before calling the archived compact closure/safety engines. It establishes no decimal-196 certificate. Only synthetic differential tests were run by this implementation task; no historical candidate or reset search was replayed.

`current_mask.hpp` rebuilds the quotient for every `check` and `unsafe` call. It uses the archived `line` and `hashline` Moore signatures from `base/automata.hpp`; equality compares all twenty signature integers. The original-to-quotient map is retained. An independent finite gate checks the initial state, exact mask equality at every original state, all nineteen commuting transitions, valid state references, and surjectivity. Hash equality never substitutes for a certificate check. Terminal slot A (no center) and B (center zero) remain different bits.

Every emitted closure or safety word is replayed against the original DFA. Closure replay also recomputes its successor and finite failure distance. `compact_reused.hpp` changes only the two exposed function names, removes the static reverse-index cache, and updates that cache comment. A new quotient can have different transitions and size even when the original transition graph is unchanged.

## Integration

Compile the existing terminal driver with:

```sh
g++ -O3 -std=c++20 -DP196_PRUNE_OUTPUT -Ibase -include current_mask.hpp terminal.cpp -o terminal-current-mask
```

Set `P196_QUOTIENT_TRACE=1` to record each call's source/quotient state counts, partition rounds, product visits, witness count, exhaustion flag, and timings. The quotient and its certificate are discarded after each call. No mutable cross-call structural cache is retained.

## Reproduction and acceptance

```sh
python3 run_differential.py
```

The script compiles both plain and dead-output-pruned variants and runs seeds 196 through 201. Each seed tests six random duplicated-state transition graphs under seventeen mask assignments, including full acceptance, empty acceptance, copy-preserving and copy-splitting masks, all eleven individual terminal slots, and changes back to empty masks. Exact closure existence is compared against `archived_check` with bound `n*n*160+256`, exceeding the complete finite product. Every returned quotient witness is replayed on the original DFA. Complete searches must exhaust. Safety-witness existence is also compared with the archived engine.

Across both variants: 1,224 cases; 430,848 sampled all-slot acceptance comparisons; 540 in-process malformed-certificate rejections; 2,916 emitted closure witnesses replayed on original automata. Each variant had 126 exhausted closed cases and 486 cases with a counterexample. These are synthetic tests, not research-candidate progress.

For the exhausted closed cases in each variant, product visits fell from 489,648 to 2,484 (197.12 times fewer). Across all cases, visits fell from 541,227 to 35,429. Plain measured closure time was 0.24407 s archived versus 0.01281 s with quotient construction and verification included; pruned timing was 0.28367 s versus 0.01231 s. Timings are single-run small-test observations, not a performance guarantee for large research automata.

`validate_quotient.cpp` is a standalone consumer of externally supplied `ORIGINAL.dfa QUOTIENT.dfa PROJECTION.txt`. The projection file contains its length followed by the class of each original state. It never invokes the quotient producer. The saved external fixture was accepted; a wrong projection, wrong symbol-18 transition, and no-center/center-zero confusion were independently rejected.

Actual commands, exit codes, complete stdout/stderr, aggregate JSON, fixtures, and exact hashes are in `differential_logs/`. `NATIVE_RECEIPT.json` binds this implementation and evidence. The source provenance of archived dependencies is retained in `base/EXTRACTION.json`; the original compact source is unchanged in `original/compact.hpp`.
