# Independent review: zero-front amortized erosion

Status: paper derivation and computational review. The actual-front all-width
Lean proof is owned by `repo_survey`; the finite potential and telescoping proof
are owned by root. This review does not duplicate either proof implementation.

Let `q` be an admissible symmetric decimal pair word of length `L`, with zero
band `[lo,hi)`, `1 <= lo`, `hi < L`, and `hi-lo >= 2`. Write `c` for actual
decimal carries, `g=c(L)`, `a=c(lo)`, and `b=c(L-hi)`.

Because a zero coefficient kills an incoming binary carry after one column,
the next zero band is `[lo+a,hi-b)` when `g=0`, and `[lo+1,hi)` when `g=1`.
For the left front put `p=q(lo-1), d=c(lo-1)`. Then `a=(p+d)/10`.
If `g=0,a=1`, the new adjacent exterior is the old index `lo`: its low
output is 1 and its reflected output is 0, so its new pair coefficient is 1.
If `g=0,a=0`, the exterior stays at `lo-1`, with new value
`(p+d)%10 + p%10`. The second summand has carry zero because it immediately
follows the reflected zero band. If `g=1`, the exterior moves to old index
`lo`, with new value `a+p%10`.

For the right front put `p=q(hi), d=c(L-hi-1)`. Symmetry gives
`b=(p+d)/10`. The same front-value map applies. The right loss is `b` when
`g=0`, and zero when `g=1`. These statements hold for nonmaximal zero bands
and overlapping reflected bands. They do not require positive adjacent values.

For `P(p)=0,1,2,3` on the intervals `[0,1],[2,3],[4,7],[8,18]`, respectively,
the proposed 76-case local inequality holds. Adding the two front inequalities
gives, with `e` the total band erosion and `S` the sum of front potentials,

    4*e + S_next <= S + 2 + 2*g.

## Stronger constant and simpler telescoping

Reuse `CarryHistory.outer_potential_step` from
`lean/P196/Foundations/LychrelDigitSums.lean`. With
`O = CarryHistory.outerPotential(q(0))`, its equivalent binary-clock form is

    2*g + O_next <= 1 + O.

Consequently the combined potential `V=S+O` satisfies the direct one-step law

    4*e + V_next <= 3 + V.

There is no need to introduce an overflow count or invoke a separate width
upper-bound theorem. As long as every input band has span at least two,

    4*E_t + V_t <= 3*t + V_0.

For the X07 phase-16 band `[8,r)`, its adjacent pair coefficients are 3 and 5,
and its outer pair coefficient is 8. The front potentials sum to 3, while
the EXISTING outer potential has `outerPotential(8)=1`. Therefore `V_0=4`,
yielding `4*E_t <= 3*t+4`. The coarser generic width estimate instead gives
the weaker constant 6.

## Essential terminal-span guard

The span-at-least-two hypothesis cannot be dropped in the induction.
The actual number `19010` has pair word `[1,10,0,10,1]` and next number
`20101`, whose pair word is `[3,0,2,0,3]`. For its singleton band `[2,3)`,
both incoming carries are 1 and final overflow is zero. The proposed new
exterior formula would give 1, whereas the actual central pair value is 2.

Thus a global statement should either retain the span guard at every step,
use a stopping-time argument, or keep a two-cell reserve. A nonempty core
alone does not justify another application of the front equations.
`ZeroFrontReview.lean` records this actual-number regression using existing
decimal definitions; verification status belongs in its compiler receipt.

## Deduplication

Searched the active Lean source trees in both the `3fdc7d6b89bc` checkout and
the `f86b97150128/publication_checkout` tree for zero-front, zero-potential,
erosion, reserve, quarter-rate, and threshold-potential statements.
No identical or stronger zero-front amortized reserve was located.

Closest existing results:

- `PaperSharpReserves/Ordinary.lean`: `ordinary_fast_reserve`, including zero,
  with the general `ceil(3*t/2)` reserve.
- `Drafts/D20261014SafePrefixOverflowSafeRuns/OverflowSafeRuns.lean`:
  `erosionCost_bound`, with `4*cost <= 7*t+lowerPotential(q(0))`.
- `Foundations/LychrelDigitSums.lean`: `DecimalZeroGap.zeroBound_next`, an
  upper bound on lengths of all zero runs under a mass hypothesis, not a
  lower bound on a designated surviving zero band.
- `reports/AgentX04ExactZeroCorridorBudget.md`: existing PAPER PROOF of the
  exact one-step law for a maximal centered zero corridor. It has no
  front-potential amortization and no Lean coverage claimed by that report.

`zero_front_review.py` checks all 76 finite potential cases and 3,876 actual
one-step decimal words of lengths 4 through 20. It checks both front equations,
all eight `(g,a,b)` combinations, zero-core transport, and the total one-step
potential inequality. No mismatch occurs under the stated span hypothesis.
These checks are finite computational review evidence, not a substitute for
the all-width Lean theorem.
