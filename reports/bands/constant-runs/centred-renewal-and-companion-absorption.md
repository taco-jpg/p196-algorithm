# Exact centered-run renewal and companion absorption

## Source and definitions

This package completes the new paper claims in [REPORT_216](../../obstructions/finite-centres/centre-abstraction-and-run-renewal-paper.md), Theorems 4–6. Its preceding center abstraction is covered separately by [`PaperCentreAbstraction`](../../automata/centre-abstractions/complete-realizable-state-graph.md). Existing extreme-symbol ancestry, ordinary canonical semantics, the complete next-palindrome criterion, and the ordinary digit-width lower bound are reused.

All coefficients are the actual reflected decimal digit sums, indexed from the units end. `MaxBlock q L P a` says the centered interval `[a,L-a)` is nonempty, every coefficient there satisfies P, and either a is zero or the preceding coefficient does not satisfy P. On an actual symmetric folded word this is full maximality at both ends. `run_iff_maximal` proves equivalence with the repository's existing `RunAncestry.MaximalRun` for the constant-symbol case.

`maximal_block_exists` derives a maximal centered block whenever the actual center satisfies its alphabet predicate. It finds the least valid cut and proves the outside exclusion using reflection symmetry. `block_unique` proves uniqueness of the cut. `Length q L s r` denotes the actual maximal centered s-run length: positive lengths require a maximal centered run with that exact length; length zero requires the actual central coefficient to differ from s. `length_exists` and `length_unique` prove that this is well-defined on every admissible word. Empty descendants are not represented by an arbitrary chosen empty interval.

Set `kap(s)=1` for s at least ten and zero otherwise, `base(s)=s-9*kap(s)`, and `F(s)=2*base(s)`. For every bounded coefficient except nine, the actual outgoing carry is `kap(s)` independently of its incoming bit. For nonextreme s between 1 and 17, excluding nine, `base(s)` lies between 1 and 8.

## Theorem 4: exact one-step maximal lengths

`no_overflow_exact` proves the complete nonnine no-overflow formula

\[
r'=\begin{cases}
r,&c_p=\kappa(s),\\
\max(r-2,0),&c_p\ne\kappa(s).
\end{cases}
\]

The result uses the actual full-word final carry, actual entry carry at the run cut, and actual normalized successor. The interior membership theorem proves exactly which original run positions remain equal to F(s), including the case where the two boundary positions coincide at a singleton center. A mismatched carry removes both endpoints; singleton and length-two disappearance are handled explicitly through the zero-length definition.

For a matched entry carry, the proof also excludes expansion into the neighboring coefficient. It retains the equation forcing the entry carry from the preceding actual column. With that equation, equality of the neighboring output with F(s) would force the old outside coefficient to equal s, contradicting maximality. This argument covers all s from zero through eighteen except nine, including the extreme symbols.

For overflow, `overflow_exact` applies to a maximal centered block over the companion alphabet `{a,a+9}`, with 1 at most a at most 8. It proves that the actual maximal centered `2a`-run has exactly

\[
r'=B-1
\]

positions, where B is the companion block length. Inside the block, both actual carries are forced by the neighboring coefficients; the two emitted digits cancel their carry contributions exactly. At an outside boundary, the actual preceding column constrains the incoming carry, and equality with `2a` would force that outside coefficient into the companion alphabet. If the block fills the word, the actual overflow forces its outer coefficient to be `a+9`; the resulting new outer folded coefficient is a, which differs from `2a`. Thus the proof includes whole words and prevents an unjustified merger at either endpoint.

For B equal to one, the two new central positions are exactly the excluded boundary positions, so the target run length is zero. No positive-length assumption on the descendant is inserted.

`companion_exists` derives the appropriate maximal companion block for every current nonextreme constant run. `companion_gain` proves its cut u is no larger than the original run cut p, and

\[
B=r+2(p-u).
\]

Hence the paper's half-gain is the actual nonnegative integer `p-u`; its integrality and geometric alignment are conclusions. The existing extreme zero/eighteen overflow specialization is already proved in `RunAncestry.central_run_step` and is not duplicated.

## Theorem 5: actual growth balance and absorption obstruction

For a genuine finite orbit segment, `transition_balance` derives each one-step length equation from the preceding exact maximal-run theorems and uniqueness of the successor's actual maximal length. The supplied data are actual maximal runs, actual maximal companion blocks on overflowing steps, and the source's displayed bulk-symbol itinerary. The proof does not assume a run-length recurrence, carry agreement, an independent clock, or the balance it seeks to prove.

Define O as the sum of actual overflow bits, E as the number of no-overflow steps with a mismatched entry carry, and H as the sum of actual companion half-gains on overflow steps. `growth_balance` proves the natural-number equality

\[
r_M+O+2E=r_0+2H.
\]

This is the source's signed telescoping identity without truncated subtraction. `positive_growth_iff` gives the exact condition `2H>O+2E`. The hypothesis of run length at least three is retained where the finite-segment balance requires it. `ordinary_growth_balance` additionally exposes the canonical digit representation of every actual ordinary integer in the segment through the existing `iterPairs_representation` theorem.

`bulk_cycles` checks both displayed cycles and proves that every nonextreme nonneutral symbol enters their eight symbols after one step. At an even-symbol phase, strict companion enlargement must begin with the other alphabet member. `strict_absorption_odd` proves that the actual neighboring coefficients on both sides are odd, using maximality and actual reflection symmetry.

The infinite no-absorption obstruction includes small runs. `no_absorption_step` derives

\[
r_{t+1}+c_{L_t}\le r_t
\]

when the actual maximal companion block has the same length as the current run on each overflowing step. `equal_companion_length` shows that equality of these centered lengths implies equality of their cuts, so alignment is not an extra premise.

Induction gives `r_t+L_t <= r_0+L_0`. Every tracked run is nonempty, while the already proved ordinary width bound forces unbounded `L_t`; applying it at `4*r_0+1` gives a contradiction. `no_persistent_equal_companion_lengths` states the source's exact hypothesis B equal to r, and `no_persistent_ordinary_band` supplies the ordinary canonical-integer version. The proof does not assume infinitely many overflows as an oracle.

## Theorem 6: a growing center can still terminate

`whole_companion_profile` proves the entire actual successor profile of a word over `{a,a+9}` whose outer coefficient is `a+9`:

\[
q'=(a,(2a)^{L-1},a).
\]

It derives the overflow, next width, both endpoints, and every interior coefficient. For a between 1 and 4, every successor coefficient is at most eight. The existing complete next-palindrome criterion then proves `whole_companion_two_steps` for the actual ordinary integer operation.

`growing_center_realization` includes canonical digits for 2119 and 11231, both exact folded words `[11,2,2,11]` and `[2,4,4,4,2]`, their maximal central run lengths two and three, and the exact ordinary steps

\[
2119\to11231\to24442.
\]

The middle integer is nonpalindromic and the last is palindromic. Thus the control verifies the claimed center growth as well as the numerical additions.

## Verification and limitations

All eight modules compile under Lean 4.19.0, and `Main.lean` prints the axioms of all 31 registered endpoints. Independent semantic review passed for the exact run statements, actual carry boundaries, small-center cases, telescoping balance, and ordinary-orbit adapters. Publication is gated by the official isolated kernel-replay and endpoint-axiom audit in `tools/verify.py --changed`.

The infinite obstruction retains the source's tracked nonextreme bulk-symbol itinerary and absence of companion absorption. It does not exclude constructions that replenish companion material, keep richer interface data, or replace a vanished center ancestry. The balance is derived from actual transitions; arbitrary numerical half-gains and carry bits are not asserted to be jointly realizable. No returning finite template, unrestricted center obstruction, or decimal Lychrel conclusion is claimed.
