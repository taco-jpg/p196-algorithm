# Complete three-run escape and ordinary-orbit density

This formalizes REPORT_207 Theorems 207.1–207.2 and its three literal sharpness
controls in 207.5. The adjacent parity and consecutive-even-profile theorems
207.3–207.4 remain in the existing `PaperEvenProfiles` package, which is imported
for its ordinary-width monotonicity result.

## Exact semantic scope

For an ordinary decimal integer `n`, `profileRuns n` counts the maximal nonempty
constant runs in `Agent109.pairWord n`, the complete canonical digit-pair sum
word. It does not count only designated long bands. `profile_length` identifies
its length with the existing `decimalLength n`; `profile_step` identifies the
paper's folded successor with the complete profile of the actual ordinary
addition. `palNext_iff` identifies the normalized output-word palindrome
condition with `Lychrel196.Palindrome (Lychrel196.step n)`. These bridges use
the unchanged canonical integer semantics, including ordinary unpadded reversal
and the actual terminal overflow digit.

`ordinary_two_step_escape` states: if the canonical width is at least five and
the current profile has at most three runs, then the first or second ordinary
sum is palindromic, or the first or second successor profile has at least five
runs. No assumed carry regime, template decomposition, subsequent width, or
run-count recurrence appears in its hypotheses.

## From maximal runs to exact carry cases

`runCount` counts adjacent changes plus one on a nonempty word. `Reduced`
records a maximal run decomposition with positive lengths and unequal adjacent
labels. The package proves existence, uniqueness, exact equality between its
length and `runCount`, and compatibility with reflection. Thus a nonempty
symmetric word with at most four runs has exactly one or three runs. The
three-run shape is derived as `a^u b^v a^u`, with positive `u,v` and `a != b`.

The normalization and folding theorems are equations for the existing
`Agent109.norm`, `normalize`, and `stepWord`, rather than a replacement carry
model. All seven paper regimes are covered:

| Original exterior and center | Formal normalization/folding |
|---|---|
| `a <= 8`, `b <= 9` | `norm_three_low`, `fold_three_low` |
| `a <= 8`, `10 <= b` | `norm_case_II`, `fold_case_II_one`, `fold_case_II` |
| `a = 9`, `b <= 8` | The same exact low normalization |
| `a = 9`, `10 <= b` | `norm_case_IV`, `fold_case_IV` |
| `10 <= a`, `b <= 8` | `norm_case_V`, `fold_case_V` |
| `10 <= a`, `b = 9` | `norm_case_VI`, `fold_case_VI` |
| `10 <= a`, `10 <= b` | `norm_case_VII`, `fold_case_VII` |

The one-run low and high cases are separate and exact. Empty tails after
subtracting one or two from the original positive run lengths remain in every
formula. In particular, `u=1`, `v=1`, and `v=2` are not suppressed by an
asymptotic or long-run assumption.

## Exact survivor classification and second addition

Under `1 <= a <= 18`, `b <= 18`, `a != b`, positive `u,v`, and `5 <= 2*u+v`,
`three_survivor_iff` proves that the next complete profile has at most three
runs exactly when at least one of the following holds:

1. `a <= 9` and `b <= 9` (the immediate-palindrome regime).
2. `a <= 8`, `b=a+10`, and either `u=1, v>=3` or `u>=2, v=2`.
3. `10 <= a <= 17` and `b=a-9`.
4. `10 <= a`, `u=1`, and `b=0` or `b=9`.

Exact run-count identities cover all folded shapes, including coinciding
labels and zero-length tails. `IIA_escape`, `IIB_escape`, `ridge_escape`, and
`high_second_escape` then handle every surviving nonpalindromic family on the
second addition. `word_two_step_escape` assembles the complete word theorem
under symmetry, bounded coefficients, positive exterior, width at least five,
and the actual run-count bound. It does not require the central parity that
ordinary odd-width profiles additionally possess.

## All-time ordinary consequences

`reaches_width_five` derives eventual width at least five for every positive
ordinary seed from the existing actual width-growth theorem. Ordinary width
monotonicity then applies at every later time. For a positive seed satisfying
the existing `Lychrel196.IsLychrel` predicate, `eventual_three_windows` gives an
actual profile with at least five runs in every sufficiently late block of
three consecutive states.

`visitTimes n t0 N` is a filtered `List.range' t0 N`. Its membership theorem
states exactly `t0 <= t < t0+N` and at least five profile runs. It is
duplicate-free, and `visitCount_eq_length` identifies the recursive numerical
count with this literal list length. Thus the counting result does not count
repeated witnesses or an unrelated indicator sequence.

For any starting time `t0` at which the actual width is at least five,
`orbit_count_bound` proves

`N / 3 <= visitCount n t0 N`.

Here division is natural-number floor division. `density_error_bound` gives
the exact residual estimate `N <= 3*visitCount n t0 N + 2`.
`global_density_error` removes the initial shift: a fixed natural constant `C`
satisfies `N <= 3*visitCount n 0 N + C` for every prefix length. Finally,
`global_density_one_third` proves, for every positive integer `k`, an eventual
uniform inequality

`(k-1)*N <= 3*k*visitCount n 0 N`.

This is the rational-tolerance statement of lower asymptotic density at least
one third, without introducing real analysis into the dependency graph.
`no_eventual_three_run_orbit` gives the paper's complete eventual-template
exclusion for an actual orbit whose entire profiles are bounded by three runs.

## Sharpness controls and limits

`one_step_bound_sharp` checks the exact ordinary segment
`47770 -> 55544 -> 100099`, its literal profiles and run counts `3,3,5`, and
the first palindrome at time five. `width_five_bound_sharp` checks the entire
displayed `1990` segment through `16225`, the literal profiles and run counts
`3,3,3,3,5`, and the first palindrome at time five. `isolated_even_control`
checks `158 -> 1009 -> 10010 -> 11011`, all three profiles, all complete
incoming-carry words including the terminal carry, and the first palindrome
at time three. These proofs use kernel reduction, not a native evaluator.

No thousand-step replay is used in any proof. The result does not claim that
the density constant is optimal, that templates with two long bands and
additional interface runs are excluded, that a small run count at separated
return times is impossible, or that a decimal Lychrel integer exists. The
scope does not silently replace full profiles with designated band counts.

## Files and checking

The ten modules are `Normalize`, `Folds`, `Count`, `FoldCounts`, `Survivors`,
`Classification`, `WordEscape`, `Ordinary`, `Density`, and `Witnesses`.
The registered root is `P196.DigitCarry.Centres.ThreeRun.Witnesses`, with fifty printed
endpoints. Local Lean 4.19.0 compilation succeeds; endpoint axiom reports use
only `propext`, `Classical.choice`, and `Quot.sound`. The repository's official
combined verifier and independent kernel replay are handled by the integrating
agent before publication.
