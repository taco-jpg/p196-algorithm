# Complete regular doubling/reset family in every base

This package formalizes the overlapping regular-family proofs in REPORT_202
section 5, REPORT_203 Theorem R and its reset obstruction, and REPORT_212
section 4 and Appendix A. It retains the full literal digit words and uses the
existing `Agent120.Neutral` ordinary base-b arithmetic. It does not replace
the source mechanism with an assumed scalar recurrence.

## Literal words and parameter correspondence

The source papers print words most-significant first. Lean stores every word
units first. In the following display only, juxtaposition denotes the source's
most-significant-first concatenation; each parenthesized expression is one
digit, and exponent zero denotes an empty run. Let B=b-1, b>=2, and 1<=a<b:

\[
W_b(k)=10B^k(b-2)B0^k,\qquad
\widetilde W_b(k)=10B^k(b-2)B0^{k+1}.
\]

\[
P_a(r)=aa0^r(b-a)(b-a-1)^3B^r(a-1)a.
\]

For Q, the center is `(b-a)(b-2a-1)(b-a-1)` when `2a<b`, and
`(b-a-1)(2b-2a-1)(b-a-1)` otherwise; the surrounding blocks are
`aa0^r` and `B^r(a-1)a`. The Lean definition uses these two branches
explicitly, so natural subtraction does not silently truncate the source's
signed intermediate expression.

REPORT_202 uses P with `r=k-2` and calls the second-stage Q word R with
`r=k-1`. REPORT_203 calls the first-stage words V and separates the second
stage into U and its final H. These are the same literal words at the given
parameter substitutions. REPORT_212 uses the P/Q parameterization directly.

`W_canonical`, `Wt_canonical`, `P_canonical`, and `Q_canonical` prove bounded
digits and a nonzero most-significant digit. The W/P/Q nonpalindrome theorems
apply to the actual integers obtained by the existing positional evaluator.
W and W-tilde have opposite endpoint digits; P and Q have unequal second
digits from the two ends, including when the repeated bands are empty.

## Complete carry calculations

`pairs_W`, `pairs_Wt`, `pairs_P`, `pairs_Q_low`, and `pairs_Q_high` identify
the entire coefficient words obtained from the literal digit words and their
actual reflections. The calculations then use the unchanged `norm` function.
The auxiliary `norm_cons_digit` checks a column by its exact digit/carry
equation, and `norm_neutral_band` threads the computed entering and exiting
carries through every repeated neutral band.

The resulting transitions are:

| Source | Hypothesis | Exact successor |
|---|---|---|
| W(k) | k>=2 | P_1(k-2) |
| W-tilde(k) | k>=1 | Q_1(k-1) |
| P_a(r) | 2a<b | P_(2a)(r) |
| Q_a(r) | 2a<b | Q_(2a)(r) |
| P_a(r) | 2a=b | W-tilde(r+2) |
| Q_a(r) | 2a=b | W(r+2) |
| P_a(r) | 2a>b | The literal `pOvershoot` word |
| Q_a(r) | 2a>b | The literal `qOvershoot` word |

The eight `norm_*` results expose the full normalized word and final carry.
The eight `ordinary_*` results expose the corresponding ordinary numeric
addition. Their bridge, `ordinary_step`, proves that evaluating the emitted
normalized word gives the unchanged `step b` of the canonical source integer.
The proofs cover r=0, b=2, both cases of `4a<b`, and both possible outgoing
middle carries in the Q overshoot. No sampled base or run-length census is
used to justify these quantified transitions.

Writing z=2a-b and u=2b-2a in the strict-overshoot case, the source's P output
is exactly

\[
1(z+1)(z-1)B^r(u-1)(u-2)^2u0^rzz.
\]

For Q, its center in most-significant-first order is
`(u-2+mu)(M mod b)(u-1)`, with M=2u-2 and mu=M/b. The normalization proof
derives mu<=1 and uses the exact quotient/remainder identity. Thus this is
the source expression `(K+mu)(M-b*mu)(K+1)` with K=u-2, including both carries.

## Actual infinite orbits in every power-of-two base

The induction endpoints `P_power_orbit` and `Q_power_orbit` derive each
successive parameter from the actual ordinary iteration. `first_phase` and
`second_phase` place these words at their exact times after W and W-tilde.
For b=2^ell, ell>=1, `first_reset` and `second_reset` join the two phases.

`power_two_return` proves, for every k>=2,

\[
\operatorname{orbit}_{2^\ell}
  (\operatorname{val}_{2^\ell}(W_{2^\ell}(k)),2\ell+2)
=\operatorname{val}_{2^\ell}(W_{2^\ell}(k+1)).
\]

`cycle_prefix_nonpal` checks every intermediate ordinary time in that cycle.
`cycle_rounds` proves the exact word after any number of complete rounds.
Division of an arbitrary time by the positive cycle length then yields
`power_two_lychrel`, using the existing predicate whose quantifier includes
every time from zero onward. `exists_lychrel_power_two` additionally supplies
an explicitly positive ordinary integer witness, taking k=2.

The pre-existing A120PowerTwo module has separate concrete certificates in
bases 2, 4, 8, 16 and 32. This result covers all exponents and the exact source
digit family. It neither changes those certificates nor treats their finite
list of bases as a proof for arbitrary exponents.

## Necessary reset and first non-power-base exit

`ordinary_P_reset_iff` and `ordinary_Q_reset_iff` prove that the actual clean
reset addition is possible exactly when 2a=b. The converse uses the derived
ordinary transitions, canonical digit injectivity, and the literal endpoint
digits; it does not assume the desired reset condition.

`RegularWord` is the union of the four literal families with their admissible
parameter ranges. `RegularInteger` is the set of their actual positional
values. All members have canonical representations. Every strict overshoot
has most-significant prefix `[1,z+1]`, with z>0. This differs from the `[1,0]`
prefix of W/W-tilde and the equal leading pair of P/Q. Both overshoot outputs
are themselves canonical, so the exclusion also holds for the actual
integers, not merely for their syntactic words.

`clean_reset_iff_power_two` states an iff about actual ordinary orbit times:
there exists j with 2^j<b for which the orbit from W(r+2) at time j+2 is the
prescribed W-tilde(r+2) exactly when b is a power of two. The bound 2^j<b
keeps this assertion on the reachable displayed doubling chain.

The threshold is the existing `PaperPureProfiles.ceilingLog2 b`.
`threshold_data` proves it is positive and brackets the first doubled
parameter around b. `regular_prefix_before_threshold` puts every earlier
ordinary state in the displayed families and proves it nonpalindromic.
`nonpower_first_overshoot` gives the exact state at threshold+1 in every
non-power base and proves that integer lies outside all four families.

## Decimal controls and exclusions of scope

`decimal_fifth_digits` gives the complete fifth ordinary output for every
source W_10(r+2), with r>=0. Reversing the units-first Lean list recovers
`175 9^r 3224 0^r 66`. `decimal_fifth_nonregular` excludes that output from
every admissible member of the four regular families. The k=8 value is checked
exactly as `175999999322400000066`.

`decimal_regular_counterexample` checks the source's entire displayed orbit
from 10998900 through 49985258994, nonpalindromicity at times zero through
nine, and a palindrome at time ten. This is a kernel-checked finite
counterexample to the proposed decimal transplant; no thousand-step replay
enters the universal proof.

No conclusion excludes a later return after leaving the displayed phase
families. No primitive-period optimality or decimal Lychrel witness is
claimed. REPORT_202 section 4 / REPORT_212 section 3's general nonneutral
bulk-order classification, and REPORT_212 section 2's sixteen-step
uniform-fixed-time nonreturn argument, remain separate obligations.

## Checking

The eight modules are `Definitions`, `Canonical`, `Carry`, `FirstStage`,
`SecondStage`, `Orbit`, `Overshoot`, and `Decimal`. The registered root is
`P196.RegularInvariantLanguages.RegularFamilies.Decimal`. All fifty-one registered endpoints have
fully qualified axiom-print commands. Local Lean 4.19.0 compilation succeeds
with only the approved axioms. The integrating agent runs the official
combined repository verifier and independent kernel replay before publication.
