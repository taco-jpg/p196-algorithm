# Improved protected-band reserves and exact finite-horizon families

## Source and completed scope

This package formalizes the remaining mathematical claims of `reports/bands/protected-cores/exact-band-algebra-and-reserves-paper.md`, Sections 5–7. It covers the two-step protected-core improvement, its two exceptional phases, arbitrary disjoint-pair accounting, the uniform `3/2` and `5/3` reserves, the interface-free closure obstruction, and the complete literal finite-horizon families. The existing full palindrome-predecessor theorem is reused and connected directly to the actual ordinary integers used here.

The package does not claim an optimal erosion rate, a sustainable interface return, an indefinitely reusable finite seed, or decimal Lychrel existence. The statement about finite horizons retains the quantifier order `for every T, there is a positive seed depending on T`. The source's numerical 1000-step experiments are not rerun or treated as proofs. Their displayed parameters instead receive symbolic corollaries of the general theorem, covering every time through 1001.

## Existing semantics reused

The proof imports the frozen `PaperBandBudgets` run, reset, core, and maximal-run results, which in turn reuse `PaperCompanionRuns`, `PaperBulkArithmetic`, and the original decimal foundations. It does not introduce another transition system or assume a carry itinerary.

The basic objects are the existing ones:

- `DecimalDigits.carry`, `output`, and `columnSum` are the original decimal normalization operations.
- `FoldedDecimal.nextColumns` and `nextWidth` include both actual terminal-carry cases and the appended leading digit.
- `OverflowCarryNormalization.iterPairs` iterates those operations with their changing widths.
- `PaperCompanionRuns.clockAt` is the actual terminal carry at each iterated state; `PaperBandBudgets.overflows` sums those computed bits.
- `Lychrel196.step`, `orbit`, and `Palindrome` are the ordinary integer reverse-and-add operation, its orbit, and ordinary decimal palindromicity.

`Admissible L q` means a nonempty, bounded, symmetric finite coefficient word with positive outer coefficient and an even coefficient at an odd-width midpoint. These are precisely the established canonical realization conditions. Values of the function outside its first `L` positions are irrelevant. Every ordinary bridge starts with actual canonical digits, derives this admissibility, and retains the exact canonical successor or orbit representation.

All intervals in the Lean files are half-open. Thus the paper's inclusive interval `[A,B]` is represented by `[a,b)` with `a=A` and `b=B+1`. `Band q a b s` imposes constancy on that specified interval; it does not assume maximality. Maximality is required separately, with its literal established definition, for the pure-band closure theorem.

## Actual two-step improvement and its exceptions

Write `kap(s)=1` for `s>=10` and zero otherwise, and `F(s)=2*(s-9*kap(s))` for a noncritical coefficient. `Eligible s` excludes exactly `4`, `9`, and `14`.

For a run `[a,b)` of length at least three, with both next terminal carries equal to zero, `paired_step` proves

\[
q^{(2)}_i=F(F(s))\qquad(a+1\le i<b-1).
\]

There is no restriction on exterior coefficients, which may include carry-sensitive nines. The first boundary coefficient is derived from the existing exact reflected-run identity:

\[
q'_a=F(s)+c_a-\operatorname{kap}(s).
\]

`endpoint_reset` checks the complete bounded local arithmetic for the possible incoming bits and every eligible coefficient. `first_successor_carry` then derives the actual first-successor carry at every cut needed by the protected interval. Applying the same result to the reflected original band supplies the other carry. Both digits in the second refolding are therefore the stabilized digits of `F(s)`. The proof never assumes that the first successor's whole word avoids nine.

`Controls` checks the source's exact length-ten rows for phases four and fourteen, including both intermediate terminal carries being zero. The initial protected band is `[2,8)`. At positions three and six, the actual second coefficients are respectively `17` instead of `F(F(4))=16`, and `1` instead of `F(F(14))=2`.

These are not merely abstract row tables. `exception_four_actual` and `exception_fourteen_actual` construct positive canonical integer realizations through the established `wordSeed_realization` theorem, derive their ordinary two-step representations, and expose the same mismatching coefficients in canonical digits of the actual second orbit values.

## Arbitrary selected pairs and exact source accounting

`Selection clock label t l r m` is an inductive chronological tiling of the first `t` steps. Each tile is either a single actual step or an eligible consecutive `00` pair. Its indices record left loss `l`, right loss `r`, and pair count `m`. A single step adds losses `(1,1-clock(t))`. A selected pair adds `(1,1)` and increases `m` by one. The constructors preserve temporal order and disjointness without a separate matching assumption.

For any binary clock, the proof derives

\[
t=l+M,\qquad N_0(t)=r+M,
\]

where `zeroCount` literally counts zero-clock steps. Its equality to `t-overflows(t)` is proved from the bit bounds. Consequently

\[
l+r=t+N_0(t)-2M.
\]

`selected_core` instantiates this tiling with the original computed `clockAt` and the iterated bulk phase. A positive final protected interval implies every preceding single-step guard and the length-three guard at every selected pair. Thus no intermediate positivity, band recurrence, or schedule realization is supplied as an extra hypothesis.

`selected_source_interval` presents exactly the source coordinates:

\[
[a+t-M,\ b+K_t+M-t),\qquad K_t=\mathrm{overflows}(t),
\]

equivalently `[a+t-M,b-N_0(t)+M)`. Its positive length is proved to equal

\[
(b-a)-t-N_0(t)+2M
\]

as an integer identity. The natural-number form places the saved `2M` before subtraction, so truncating natural subtraction cannot silently change that formula.

The earlier generic reserve is reused from `PaperBandBudgets.protected_core`: `[a+t,b+K_t-t)` with length `(b-a)-t-N_0(t)`. It is not re-advertised as a new transition theorem.

## The two uniform reserve bounds

The formal selection proof uses fixed adjacent time blocks. It does not assert that its chosen matching is the maximal-zero-block matching displayed in the paper. The existence of an eligible disjoint selection with the required unmatched-zero bound is sufficient for precisely the same protected-core conclusions.

For starting phases `0,6,12,18`, every subsequent phase is eligible. In a block of two steps, either both are zero and are paired, or at most one zero is unpaired. The total erosion is at most three. A possible single remaining step costs at most two. This yields

\[
l+r\le 3\lfloor t/2\rfloor+2(t\bmod2)
=\left\lceil\frac{3t}{2}\right\rceil.
\]

For starting phases in `2,4,8,16,14,10`, the actual scalar phase remains in that six-cycle. Any two consecutive possible pair starts include an eligible one. In a triple containing an overflow, leaving all steps single costs at most five. In a `000` triple, selecting an eligible adjacent pair costs four. At most two remaining single steps contribute at most two each. Therefore

\[
l+r\le5\lfloor t/3\rfloor+2(t\bmod3)
=\left\lceil\frac{5t}{3}\right\rceil.
\]

`fast_unmatched_bound` and `six_unmatched_bound` separately give the source unmatched-zero bounds. `exact_ceiling_reserves` identifies the executable expressions `(3*t+1)/2` and `(5*t+2)/3` with the stated ceilings through their defining integer inequalities.

The protected-core theorems quantify over every actual clock and every starting phase of the respective class. No overflow frequency, eventual phase choice, exterior recurrence, or upper width bound is assumed. `ordinary_fast_reserve` and `ordinary_six_reserve` transport the intervals into canonical digits of the actual ordinary orbit, at the proved width `L+K_t`.

## Local interfaces and the maximal-run closure obstruction

The two interface endpoints allow nines anywhere outside the local runs. In the nonoverflow case, only the last two positions of the left run and the first two of the right run are used. Their local reset columns determine all four required carries, including the reflected carries. In the overflow case, the two adjacent noncritical columns already determine the relevant carries.

For `1<=c<=8`, the complete values are:

| Local direction | No-overflow boundary values, in spatial order | Overflow bond value |
| --- | --- | --- |
| `c` to `18-c` | `2*c+1`, `17-2*c` | `9` |
| `18-c` to `c` | `17-2*c`, `2*c+1` | `9` |

The pure complementary closure theorem assumes that every coefficient is one of those two symbols, both symbols occur, and every genuine maximal run has length at least three. `LongRuns` uses the established `RunAncestry.MaximalRun`, including the two actual boundary inequalities; it is not a predicate about an arbitrary chosen splitting.

The proof derives maximal runs through actual occurrences. Each has a nonempty protected bulk core. A literal boundary of the first maximal run gives an odd interface value. The output therefore contains the two distinct even values `2*c` and `18-2*c`, and a third odd value. `ordinary_pure_complementary_not_closed` supplies the corresponding three coefficients in actual canonical successor digits.

The broader symbol-only obstruction is an iff: for a globally noncritical word, no overflow together with exact componentwise evolution `q'_i=F(q_i)` holds precisely when every coefficient is at most eight. The forward proof includes the physical endpoint at position zero and derives all reset bits to be zero. The reverse direction also derives the terminal carry, rather than assuming it. The ordinary output is then a palindrome by the existing exact predecessor criterion.

## Exact palindrome safety and literal finite-horizon integers

`ordinary_palindrome_iff` reuses the existing complete foundation theorem, retaining the actual canonical leading-digit hypothesis. It gives the exact two alternatives: all coefficients at most nine, or outer coefficient eleven and every coefficient zero or eleven. Two complementary interior coefficients exclude both alternatives, with no requirements about the interface, midpoint location, or maximality.

The separate `zero_outer_caveat` checks the source's artificial coefficient word `[0,1,0]`. Its raw fixed-width emitted digits are symmetric, but their integer value is ten and is not a palindrome. It does not claim that this word is the canonical pair word of a positive integer.

`familyDigits c r` is an explicit digit function, not a chosen realization. `family_blocks` identifies its four length-`r` blocks in units-first order as

\[
0^r\ (9-c)^r\ 9^r\ c^r.
\]

Thus `familyNumber c r` is exactly the paper's most-significant-first decimal integer

\[
N_{c,r}=\overline{c^r\,9^r\,(9-c)^r\,0^r}.
\]

Its canonical width is `4*r`, its leading digit is `c`, and its units digit is zero. Positivity and initial nonpalindromicity are proved. Direct digit pairing proves the entire input coefficient word

\[
c^r\,(18-c)^{2r}\,c^r.
\]

For every natural `T`, including zero, the two public family theorems state:

\[
\begin{aligned}
r\ge\left\lceil3T/2\right\rceil+1
&\Longrightarrow \forall t\le T+1,
\ \neg\mathrm{Palindrome}(\mathrm{orbit}(N_{6,r},t)),\\
r\ge\left\lceil5T/3\right\rceil+1
&\Longrightarrow \forall t\le T+1,
\ \neg\mathrm{Palindrome}(\mathrm{orbit}(N_{2,r},t)).
\end{aligned}
\]

At each time through `T`, the proved reserves provide actual occurrences of both complementary bulk coefficients. Their complementarity is derived for every scalar iterate. The exact ordinary palindrome criterion excludes the next value, including time `T+1`; time zero is covered independently by the unequal endpoint digits. The proof does not suppose that a fixed width, a pure three-run shape, or the initial interfaces persist.

`displayed_family_horizons` specializes this theorem to `r=1501` and `r=1668` at `T=1000`, still proving the entire ordinary horizon through time 1001 symbolically. `every_finite_horizon` exposes the correct existential quantifier order and makes no all-time claim.

## Source-to-endpoint map

| Source | Principal endpoints |
| --- | --- |
| Section 5.1 generic actual core | Reused `PaperBandBudgets.protected_core` and `ordinary_protected_core` |
| Section 5.2 paired improvement | `endpoint_reset`, `first_successor_carry`, `paired_step` |
| Section 5.2 exceptional phases | `exception_rows`, `exception_clocks`, `exception_bands`, `exception_four_actual`, `exception_fourteen_actual` |
| Section 5.3 arbitrary selected pairs | `selected_core`, `selection_source_formula`, `selected_source_interval`, `selected_zero_accounting` |
| Section 5.4 uniform fast-cycle reserve | `fast_protected_core`, `ordinary_fast_reserve`, `fast_unmatched_bound` |
| Section 5.5 uniform six-cycle reserve | `six_protected_core`, `ordinary_six_reserve`, `six_unmatched_bound` |
| Section 6 local interface formulas | `complementary_interface_no_overflow`, `complementary_interface_overflow` |
| Section 6 pure maximal-run closure | `pure_complementary_not_closed`, `ordinary_pure_complementary_not_closed` |
| Section 6 symbol-only obstruction | `componentwise_possible_iff`, `ordinary_componentwise_palindrome` |
| Section 7.1 exact criterion and safety | `ordinary_palindrome_iff`, `ordinary_complementary_safe`, `zero_outer_caveat` |
| Section 7.2 literal families and full horizon | `family_blocks`, `family_canonical`, `family_columns`, `family_fast_horizon`, `family_six_horizon`, `every_finite_horizon` |

## Validation

The package contains ten modules and fifty-three registered endpoints. All ten modules compile with Lean 4.19.0. Independent semantic review passed the paired and selection semantics, exact ceilings, maximal-run obstruction, and complete ordinary/family/control chain. It requested removal of an unnecessary global nonnine premise from the two interface endpoints; the corrected proofs derive those carries locally and passed a second review together with the complete metadata and source report.

Independent `lean4checker` replay passed for every module, followed by a direct fifty-three-endpoint axiom audit. The run was pinned to one CPU with an eight-GiB address-space limit and a twenty-minute wall deadline. Kernel replay took 10.657 seconds; the axiom audit took 2.092 seconds; the total was 12.750 seconds. Peak child RSS was 959,100 KiB. Every audited endpoint uses only `propext`, `Classical.choice`, and `Quot.sound`, or a subset. Registry/module/endpoint consistency, prohibited-token scanning, frozen-source hashes, whitespace checks, and the thirteen-line result-note cap passed.

The local logs are `/workspace/scratch/ca9e5a206d56/sharp-reserves-checker.log`, `sharp-reserves-axioms.log`, and `sharp-reserves-verification.json`; the JSON records individual module timings and source hashes. Parent integration runs the repository's official verifier on its committed snapshot separately. Only package-owned files and metadata are changed; no shared audit map or Git operation is part of this package. All package files are now frozen.
