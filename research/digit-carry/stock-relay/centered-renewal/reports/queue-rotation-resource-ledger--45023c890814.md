# P53 queue rotation: exact width ledger and constructive counter criterion

Companion to QueueRotationAlternatingCharge.md, main
97f8338b946beff7e9c64c7774a10a3672835f72. Source mixed alphabet:
096e9ef61865659ec9f54aa103cb36cb40726143, verified Lean blob
13a851a7415318c4bd68a19ee1a22047559f299f.

This is an exact resource constraint and conditional induction criterion,
not a physical recurrence or existence proof.

## 1. Width ledger (all stock lengths, arbitrary finite mixed list)

Let L and S be the number of long and short tiles, and let R be the sum
of every independent nonnegative source stock parameter, including entry
u,v. Directly from the verified literal blocks, the source phase-0 lengths
are:

    |entry|     = 119 + u + v
    |longTile|  = 235 + a + b + c + d
    |shortTile| = 181 + a + b + c
    |tail|      = 4.

These constants use the original parameter+1 stock representation; they
include the minimal stock widths. The fixed block lengths are respectively
[52,61,4], [53,57,56,61,4], [57,56,61,4], plus the respective
2,4,3 one-letter stock copies. At phase 5 the same constants hold and
the tail has length 5. Both endpoint centers are odd.

Thus the exact folded pair counts at the two endpoints are

    m0 = 123 + 235*L + 181*S + R
    m5 = 124 + 235*L + 181*S + R.

The five verified clocks contain exactly two growth steps; their pair
count increment is exactly one, as required.

Every positive decimal reverse-and-add step increases digit width by
either zero or one. Let g count actual growth clocks in a physical
phase-0 to phase-0 macro. Since both endpoints are odd, g is even, and

    g/2 = 235*DeltaL + 181*DeltaS + DeltaR.        (W)

This is exact for arbitrary unequal stocks and changing tile count,
with no periodic-clock assumption. For phase-5 to phase-0 the right
side has an additional -1. No modulo reasoning or approximate
front velocity is used.

Consequences:
- Consuming L and regenerating S frees 54 units of cap/minimum-stock
  width: DeltaR = g/2+54.
- Consuming S and regenerating L costs 54: DeltaR = g/2-54.
  Without consuming existing variable stock this requires at least
  108 actual growth clocks, not merely 108 elapsed clocks.
- Adding one extra S with no change in L and no variable-stock
  depletion needs at least 362 actual growth clocks; adding one extra
  L needs at least 470.
- In a 122-clock interval, even if every clock grew the number,
  an additional short tile requires at least 120 units of net
  variable-stock depletion. In 340 clocks it still requires at least
  11 units. These bounds apply to exact returns to the stated
  phase-0 alphabet, not arbitrary transient apparent tiles.
- Any complete rotation returning to the original tile counts satisfies
  DeltaR=g_total/2, regardless of intermediate contact order. Therefore
  a claimed cap birth sequence with the same endpoints and smaller total
  R cannot be physically genuine. Conversely positive total R is not
  enough: a bottleneck stock may still be exhausted.

## 2. Exact affine rotating-counter criterion

Suppose a prospective physical rule has already established a finite
sequence of genuine CompleteSteps, with true leading and terminal
carries and center, for ALL counter vectors in a coordinatewise lower
box x>=ell. Suppose the safety witness is established for every
intermediate clock of the macro. Let the endpoint queue state have the
same finite control after a full round, possibly rotating the names of
the k counters, and suppose its endpoint counter update is

    f(x)_i = x_{pi(i)} + d_i,

where pi is a permutation and each d_i is an exact integer. Assume
the physical rule's domain is precisely a lower box or contains a lower
box on which all of these assertions hold. This is a hypothesis, not
a claim established for the P53 caps.

Then a nonempty indefinitely iterable lower-box seed class exists
if and only if every cycle C of pi has

    sum_{i in C} d_i >= 0.                         (P)

Necessity: after |C| iterations each counter on C loses or gains
the cycle sum. If negative, finite counters eventually go below the
lower bound. Increasing the initial stock only delays failure.

Sufficiency: let h be the order of pi. For each i and 0<=j<h,

    f^j(x)_i = x_{pi^j(i)} + sum_{r=0..j-1} d_{pi^r(i)}.

Choose every initial x coordinate large enough that all h of these
intermediate vectors satisfy the lower bounds. Explicitly, for each
coordinate a take the maximum of 0 and
ell_i - sum_{r<j} d_{pi^r(i)} over pairs (i,j) with pi^j(i)=a.
The h-step update is coordinatewise nonnegative by (P), so the same
h-step block may be iterated forever. The union of the h intermediate
classes is a nonempty forward invariant at macro boundaries. Physical
intermediate safety then supplies the induction across individual
reverse-and-add clocks.

If stock parameters have fixed prescribed parity classes, apply the
same criterion to x_i=(stock_i-parity_i)/2 once the complete round's
control, permutation and offsets preserve the specified parities. If
a fixed schedule switches entry/tile signatures, verify each phase
against the exact dihedral debt equation in the companion note and
compose the whole control cycle first.

For more general splitting, discarding, copying, or replacing resources,
a sufficient condition is a monotone affine endpoint map f(x)=Mx+b,
M entrywise nonnegative, together with an explicitly feasible x>=ell
such that f(x)>=x. The all-time physical assertions must hold on the
entire upper cone, not just at the proposed witness. This is a linear
postfixed-point certificate when the macro has fixed coefficients.
It is not claimed necessary for general counter systems or arbitrary
variable-duration contact laws.

For the exact source-phase alphabet, (W) imposes the additional
constraint that the sum of the counter increments of a fixed-count
permutation round equals half its true growth count. This rules out
counter updates inconsistent with physical width even if their
formal algebra looks recurrent.

## 3. Certificate obligations for the first actual candidate

A candidate must specify the exact finite control and ordered
consumption/regeneration substitutions; identify every changed
counter, including entry and terminal stocks; verify all physical
Walk/CompleteStep certificates with actual clocks and terminal
centers; check the modulo-11 queue debt and exact width ledger; and
exhibit a feasible postfixed resource class with a high or other
original-checker nonpalindrome witness at every clock. Then the
verified phase-0 realization and original reverse-and-add soundness
supply an actual finite positive seed and induction.

No candidate has yet discharged the physical substitution obligation.
The original verified five-clock ancestry alone does not do so.
The new arithmetic arguments were checked against the source literal
widths, but the Lean runtime is unavailable here, so no new
kernel-check claim is made and no uncompiled Lean file is inserted.
