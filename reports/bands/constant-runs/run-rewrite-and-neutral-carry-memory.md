# REPORT_205 D1–D2: complete run rewrite and neutral carry memory

## Exact source scope

This package converts Theorems D1 and D2 of `reports/boundaries/multiband/interfaces-finite-states-and-run-growth-paper.md`, including the full carry table, all displayed no-overflow and overflow run formulas, all explicit interface specializations, the positive-length carry-memory family, and the resulting failure of every bounded geometric radius. It uses the existing decimal normalizer and the original ordinary reverse-and-add step.

The source assumes a maximal-run decomposition. The formal theorem supports every decomposition into positive constant runs; maximality is unnecessary. A run is represented by its symbol and an `extra` parameter, so its literal length is `extra+1`. Zero-length runs are never silently processed. Singleton runs and both possible overflow cases are included.

## D1: actual scans and the complete successor word

`f s a=(s+a)/10` and `g s a=(s+a)%10`. These agree with the source's carry and emitted digit. Existing `Agent109.norm_band` supplies nonneutral normalization, and existing `PaperThreeRun.norm_nine` supplies neutral normalization. The complete carry table is also exposed directly by `carry_table`.

`rightCarry rs b` is the final carry obtained by normalizing the reversed literal suffix from the actual boundary carry `b`. `rightDigits` reverses the digits produced by that scan back into physical word order. These are definitions in terms of the established normalizer, not hypotheses or unconstrained annotations. `left_split`, `right_split`, and `rightCarry_cons` prove how the scans enter each positive run.

For zero overflow, `runFold` is exactly the source's three cases:

| Run | Complete contribution |
|---|---|
| Neutral `9`, length `n` | `(18-9*(a+b))^n` |
| Nonneutral singleton `s` | `[g s a+g s b]` |
| Nonneutral `s`, length at least two | `[g s a+D_s] ++ (2*D_s)^(n-2) ++ [D_s+g s b]` |

`two_sided_fold` proves that concatenating these contributions is the actual zip of the two normalized directional digit words. Symmetry then identifies the right word with the reversal of the actual left word, giving `zero_overflow_rewrite`.

For overflow one, `rewriteBonds` inserts `n-1` internal-bond symbols for every run and the exact single interface

`g s (f t a)+g t (f s b)`

between successive runs. The arguments `a` and `b` are the actual directional carry states computed from the complete prefix and suffix. `two_sided_bonds` proves this concatenation equals the shifted zip of normalized digits. `pair_append_one` accounts for the new most-significant digit and both endpoint contributions. `one_overflow_rewrite` therefore gives the complete literal successor, including the source endpoint `g s₁ 0+1` at both ends.

`exact_run_rewrite` selects the case using the actual final carry; bounded coefficients prove that this carry is zero or one. `rewrite_length` accounts for every output position and proves length `L+delta`. The scalar interface module proves all four nonneutral zero-overflow cases, the nonneutral overflow simplification, the two oriented neutral interfaces, and the invariant contribution of an artificially split neutral run.

`ordinary_run_rewrite` has only an ordinary integer, a positive run list, and the literal equality between its canonical pair word and that run list. It derives boundedness and symmetry from the actual integer, and concludes the exact pair word of the original `Lychrel196.step`. It neither assumes a symbolic carry schedule nor replaces ordinary reversal with padded reversal.

## D2: all positive lengths and actual ordinary realizations

Write words in units-first order. The source families are

`8^n 9^m 10^r 9^m 8^n` and `8^n 9^m 8^r 9^m 8^n`.

The formal package defines explicit digit words

`4^n 9^m d^r 0^m 4^n`, with `d=5` or `d=4`.

Their pair words are exactly the two source families. For every `n,m,r>0`, the digit words are canonical and represent positive ordinary integers. The middle digit is explicitly `5` or `4`; thus every odd central width is covered without omitting the even-center-coefficient realizability condition.

`memory_no_overflow` proves both final carries are zero. `memory_low_fold` gives the whole low-family successor

`16^n 18^m 16^r 18^m 16^n`.

For `n=N+1`, `m=M+1`, and `r=R+1`, `memory_high_fold` gives the whole high-family successor

`16^N [17] 9^(M+1) C_R 9^(M+1) [17] 16^N`,

where `memory_center_fold` proves `C_0=[0]` and, for `R>0`, `C_R=[1] 2^(R-1) [1]`. Both neutral runs, every outer boundary, and all central-width cases are therefore accounted for. `ordinary_memory_family` exposes the positive ordinary realizations, both complete input profiles, zero overflow, and the output `9` versus `18` at every cell of the left neutral run; the full-word formulas also contain the reflected right run.

For each geometric radius `R`, choose `n=r=1`, `m=2*R+1`, and observed index `R+1`. The complete radius-window is exactly `9^(2*R+1)` in both input profiles, both full widths equal `4*R+5`, and the observed window lies strictly inside the profile. Nevertheless the actual next ordinary coefficients are `9` and `18`. `all_radius_counterexample` states this directly for positive integers. `no_bounded_radius_rule` rules out any function of the width, absolute index, and local window that computes the next coefficient for every ordinary input. The counterexamples even share overflow zero, as proved by the family theorem.

## File and endpoint map

| Module | Main responsibility |
|---|---|
| `Local` | Actual positive-run normalization, neutral bits, no-overflow local fold and internal bonds |
| `Lists` | Exact shifted concatenation and overflow endpoint accounting |
| `Scans` | Actual suffix/prefix carry bridges and full no-overflow concatenation |
| `Bonds` | Full overflow concatenation, actual clock selection, exact width |
| `Interfaces` | Complete carry table and every displayed interface case |
| `Ordinary` | Full D1 in original ordinary integer semantics |
| `Memory` | Complete parameterized D2 words, exact folds, canonical positive realizations |
| `Nonlocal` | Full neutral-interval contrast and the all-radius ordinary obstruction |

There are eight modules and 33 fully qualified registered endpoints. The root is `P196.DigitCarry.RunDynamics.RunRewrite.Nonlocal`. Each endpoint has an axiom report; only `propext`, `Classical.choice`, and `Quot.sound` occur. The parent verification process additionally replays the registered modules with the repository's official verifier and lean4checker.

## Remaining source obligations

This package does not claim REPORT_205 D3–D7: isolated two-sided interface dynamics, exact reflection/translation laws, finite isolation bounds, repeated-interface and alternating-interface growth restrictions, finite dictionaries, or complement-reflection zero-growth consequences. Those statements require their own global and finite-word isolation bridges. No finite growing decimal template or decimal Lychrel number is constructed here.
