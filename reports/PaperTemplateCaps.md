# REPORT_201 empty templates and independent maximal-run caps

Source: [REPORT_201.md](certificates/bounded-templates/decidability-paper.md), Theorems 201.5a and 201.8. The package converts both complete mathematical statements; it does not repeat the finite validation program as evidence for an unbounded claim.

## The original empty-block class

`Empty.lean` works with the original `Agent109.Cert.State`, `Link`, `LocalOK`, `Certificate` and Boolean `check`. `EmptyBlocks s` means exactly `s.B=[]`, `s.A=[]` and `s.C=[]`. No alternative acceptance test is introduced.

For every low phase `1<=c<=8`, `empty_low_data` evaluates the original normalizer and raw interface to terminal carry 0, successor phase `2*c`, and interface `[2*c+1,17-2*c]`. An empty target interface would require a concatenation of repetitions of `2*c` and `18-2*c`. Its first actual interface symbol belongs to neither possible even-valued run. This excludes all natural trim lengths, including zero.

For every high phase `10<=c<=17`, `empty_high_data` gives terminal carry 1, successor phase `2*(c-9)` and singleton raw exterior `[c-9]`. An empty target exterior forces its trim length to 1 and the impossible positive equality `c-9=2*(c-9)`. The two symbolic cases exhaust the original `Phase` predicate, which excludes 9.

`empty_raw_obstruction` uses only these literal exterior and interface equations; the center equation, safety guard and lower thresholds are not needed. `empty_local_impossible` applies it to the unchanged full `LocalOK`. From `check_sound`, `accepted_has_nonempty_block` proves that an accepted certificate has some phase with a nonempty B, A or C. It does not claim that every individual phase must be nonempty. `empty_class_rejected` and `zero_block_cap_rejected` state the equivalent full-class rejection for arbitrary periods and lower thresholds, including rejection of period 0 by the original checker.

## Exact maximal-run semantics

`Caps.lean` imports the already verified `PaperThreeRun.Count` theory. A `Reduced` run list has strictly positive lengths and distinct consecutive run symbols; `reduced_exists` and `reduced_unique` prove its existence and uniqueness for every finite coefficient word. `maximalRuns` chooses this unique decomposition. The use of classical choice changes no quotient semantics and requires no new axiom.

`capDescription K q` maps every actual maximal run `(a,n)` to `(a,min(n,K))`, preserving the complete ordered symbol sequence. `capDescription_of_reduced` gives the exact source formula for any proved maximal decomposition. Its list length equals the original `runCount q`, its symbols are unchanged, and every resulting length is at most K. For `K>0`, the capped description is still reduced and is exactly the maximal decomposition of its expanded `capWord`. Thus neither the construction nor the distinction argument can split a constant block into artificial subruns or merge separated repeated symbols.

## Actual decimal normalization and realizations

`Ordinary.lean` imports the existing complete carry-and-fold formulas from `PaperThreeRun.Normalize` and `PaperThreeRun.Folds`, together with `Agent109.Compat` for the accepted `Lychrel196` ordinary semantics. It does not postulate a run rewrite.

`seed n` is the actual natural value `evalL(replicate n 5)`. `fiveDigits_canonical` proves this digit word is canonical. `seed_positive`, `seed_digits`, `seed_width` and `seed_profile` prove positivity for `n>0`, exact canonical decimal digits, exact width n, and mirrored pair word `replicate n 10`. The numeric realization is supplied explicitly rather than assumed. Distinct widths give distinct seeds.

`normalize_tenWord` proves the full original normalization identity

`normalize (replicate n 10) 0 = [0] ++ replicate (n-1) 1 ++ [1]`

for every `n>0`; the last 1 is the overflow digit. `fold_tenWord` pairs that normalized word and proves exactly `[1] ++ replicate (n-1) 2 ++ [1]`. `seed_successor_profile` transports this to `pairWord (Lychrel196.step (seed n))` through the existing ordinary-step equality.

All successor coefficients are 1 or 2. Their actual normalization has zero carry and leaves the symmetric word unchanged. `seed_orbit_two_palindrome` therefore proves `Lychrel196.Palindrome (Lychrel196.orbit (seed n) 2)` for every `n>0`, through the full ordinary palindrome equivalence. This is an actual integer conclusion, not a claim about symmetry of an unconnected symbolic word.

## Every fixed cap fails

For every `K>=2`, `capped_inputs` gives the same singleton run description `[(10,K)]` for the two input words `10^K` and `10^(K+1)`. `capped_successors` gives exactly

- `[(1,1),(2,K-1),(1,1)]` for the width K seed;
- `[(1,1),(2,K),(1,1)]` for the width K+1 seed.

The positive middle lengths make these the actual three maximal runs. `capped_successors_ne` proves their inequality. `capped_successor_words_ne` also proves inequality after expanding the descriptions, using uniqueness of the actual maximal decomposition.

`ordinary_cap_counterexample` assembles explicit positive distinct integers, both exact canonical digit words, both original pair words, both actual successor pair words, equal capped inputs, unequal capped successors, and both ordinary step 2 palindrome conclusions. It quantifies over every `K>=2`, with no finite bound.

`no_exact_cap_quotient` excludes every deterministic function on capped run descriptions that would agree with the actual ordinary successor on all positive integers. `no_exact_capped_word_quotient` gives the corresponding expanded-word statement. These are stronger than merely displaying two synthetic coefficient lists and directly establish the source's failure of an exact one-step quotient on realizable inputs.

## Scope and verification

The empty-class theorem concerns the original complementary-phase two-band checker. The cap theorem concerns precisely independent truncation of every actual maximal run to a common fixed K. Neither theorem establishes undecidability, rules out another quotient or template framework, supplies an infinite nonpalindromic ordinary orbit, or settles 196. The counterexample seeds are expressly palindromic at step 2.

All five modules compile with Lean 4.19.0 and Std. Main lists all 31 registered endpoints for axiom inspection, and every new module is independently replayed with `lean4checker`. The only permitted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. No admitted proof, native proof evaluation, additional axiom, assumed recurrence or parameter cutoff is used.
