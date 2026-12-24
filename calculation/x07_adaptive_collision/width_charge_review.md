# A direct width-charge potential and 6/5 return amplification

Status: BASELINE LEAN-VERIFIED. Source:
`research/lean/P196/X07AdaptiveZeros/WidthCharge.lean`.
Its exact SHA256 `b0b33df397e3736723ddcbc89a808c1ef33202b985db3048a32961ae6756b5d4`
matches the successful hosted changed-source gate at commit
`f6f382c0497d44ebeab3347bf2b8ef4a07c678c0`, run `51523558215`, attempt 2,
job `159233537309`. The gate compiled and freshly replayed 17 changed modules,
then audited 72 endpoints. This is not a full-repository rebuild claim.
Receipt: `research/verification/github_51523558215_receipt.json`.
The interrupted local attempts are retained without a local-PASS claim.
The all-time version below supersedes the earlier two-cell stopping argument,
which is retained afterward as the actual development record.

The separate terminal-sensitive refinement is in
`research/lean/P196/X07AdaptiveZeros/TargetWidthCharge.lean`, source SHA256
`4cb0d68bafa24b724789431f8f677e88385795907b930da604ace725f28a4aad`.
It compiled successfully in the hosted build at commit
`c89bb4bca40c1317b134cd09ce8bd04f25cf00e5`, run `51525864168`,
job `159240334805`. The encompassing gate failed in other modules before
the fresh project replay phase; therefore a complete replay/axiom-audit
gate for this refinement is still pending. Its compiled conclusion is
`6*r+10<=5*s`. The redundant local attempts were stopped after the hosted
compile succeeded, and their incomplete status is preserved explicitly.

## All-time live-gap derivation

For an endpoint pair `p=(lo,hi)`, put `ell(p)=hi-lo` using natural truncated
subtraction. Put `liveS(q,p)=S(q,p)` when `lo<hi`, and zero otherwise.
`LivePotential.live_gap_potential_step` handles every input span, including
a surviving singleton, a consumed singleton, an inverted descendant, and
an already empty interval. Its exact inequality is

    4*ell(p) + liveS(q_next,p_next)
      <= 4*ell(p_next) + liveS(q,p) + 2 + 2*g.

Use the established actual-width identity `L_next=L+g` and
`DecimalWidthGrowth.lower_potential_step`. With `B=lowerPotential(q(0))`,
the latter gives `B_next+1 <= B+4*g`. Define `U=liveS+2*B`.
Combining these two verified input laws gives

    4*ell(p) + U_next <= 4*ell(p_next) + U + 10*g.

Telescoping uses the existing actual `iterPairs` model, not independent
carry choices or a replacement transition:

    4*ell(p_0) + U_h + 10*L_0
      <= 4*ell(p_h) + U_0 + 10*L_h.

At X07 phase 16, `L_0=2*r+10`, `p_0=(8,r)`, and the adjacent pair values
are 3 and 5 while the outer value is 8. Thus `U_0=1+2+2*1=5`.
An actual return to `W_s` forces the transported gap to be empty by the
existing `regular_no_return_of_gap`. Canonical uniqueness fixes the actual
model width to `2*s+4` and its outer pair value to 1. Consequently the live
part is zero and `U_h=2*lowerPotential(1)=8`.

Substitution, with `r>=20`, yields

    4*(r-8) + 8 + 10*(2*r+10) <= 5 + 10*(2*s+4),
    24*r+31 <= 20*s,
    6*r+8 <= 5*s.

The last implication retains integer rounding. The imported
`early_no_return` handles positive times below 16. Therefore this is a
necessary condition at every positive return time (for target `s>=2`),
and the fixed target `s=r+c` is excluded at every positive time whenever
`5*c<r+8`. No minimum live span, first-stop choice, or bounded return time
is assumed.

This is a quantitative improvement over `7*r+11<=6*s`, not a proof of
unrestricted family nonreturn and not a decimal Lychrel seed. Previous
verified reserve/width theorems already implied weaker all-time exclusions;
there is no claim to the first variable-time consequence.

## Terminal-sensitive outer potential (compiled constant 10)

The existing lower-width potential is designed for a uniform lower bound.
For a terminal return to this particular family, replace it with the
following nonnegative scalar potential. Columns are actual outer pair sums:

| a | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|---|---|---|---|----|----|----|----|----|----|----|----|----|
| C(a) | 9 | 8 | 6 | 4 | 7 | 4 | 5 | 3 | 3 | 6 | 5 | 3 | 1 | 4 | 1 | 2 | 0 | 0 |

For each outer value `1<=a<=18` and incoming bit `b in {0,1}`, let
`g=(a+b)/10`. The existing exact outer update is `a'=2*a+b` when `g=0`
and `a'=a+1-10*(a/10)` when `g=1`. The table satisfies all 36 inequalities

    C(a')+1 <= C(a)+4*g.

The Lean source checks the finite table by `decide`, then lifts it using
the existing actual outer-column equations. It does not use freely chosen
incoming bits as a model of the actual orbit. The finite discovery and
edge slack values are reproducible with `research/target_outer_potential.py`
and saved in `research/target_outer_potential.json`.

Now define `U=liveS+2*C`. The same all-time charge telescopes, with initial
`U_0=3+2*C(8)=9` and terminal `U_h=2*C(1)=18`. Hence

    4*(r-8)+18+10*(2*r+10) <= 9+10*(2*s+4),
    24*r+37 <= 20*s,
    6*r+10 <= 5*s.

Consequently `5*c<r+10` excludes the target `N(r+c)` at every positive
ordinary return time. The gain from outer value 8 to 1 is six, versus three
for the established coarse lower-width potential.

This scalar endpoint improvement is maximal under the displayed relaxed
outer-edge laws: the six-edge abstract path

    8 -> 16 -> 7 -> 14 -> 5 -> 10 -> 1

uses incoming bit zero throughout and has three overflows. Telescoping
any integer-valued potential along it gives `F(1)<=F(8)+6`. The Lean theorem
`relaxed_outer_endpoint_gap_bound` states precisely this limitation. No
physical phase16 lift of that path is claimed. The independent-front
width-cost optimality cycle is owned separately by root; it concerns the
coefficient ten, while this certificate concerns the scalar endpoint gain.

## Historical two-cell derivation (superseded constant 5)

The following was derived before the live singleton/empty extension. It
explains the former first-stop route and preserves the stricter input guard
that was necessary for its front-emission equations.

Write `S` for the sum of the two zero-front potentials, `e` for one-step
total erosion, and `g` for actual overflow. The input band must be internal
and have span at least two. The established front calculation supplies

    4*e + S_next <= S + 2 + 2*g.

Use the EXISTING `DecimalWidthGrowth.lower_potential_step`, writing `B` for
`lowerPotential(q(0))`. After canceling the old and new physical widths,

    B_next + 1 <= B + 4*g.

Multiplying the second inequality by two and combining gives the direct law

    4*e + S_next + 2*B_next <= S + 2*B + 10*g.

Thus `U=S+2*B` charges erosion to width increase:

    4*E_t + U_t <= U_0 + 10*K_t.

For the X07 phase-16 band `[8,r)`, the adjacent pair values are 3 and 5,
and the outer pair value is 8. Consequently `U_0=1+2+2*1=5`.
This is independent of the earlier time-charge potential `S+outerPotential`.

## Stopping argument with the two-cell guard

Suppose an actual return to `W_s` occurs at phase-16-relative time `h`.
Canonical widths force `s>=r+3`. Every transported nonempty zero band has
lower endpoint at least 8 and upper endpoint at most r, and therefore lies
strictly inside the target's nonzero pair-word interior.

There must therefore be a first time `tau<=h` when the transported span is
at most one. All INPUT spans before `tau` are at least two, so the front
potential law may be telescoped through that crossing step. No singleton
front equation is applied.

The initial span is `r-8`. At the stopping time the cumulative erosion is
at least `r-9`, while actual width increase is monotone. Hence

    4*(r-9) <= 4*E_tau <= 5+10*K_tau <= 5+10*K_h.

The return itself fixes the width increment exactly:

    2*r+10+K_h = 2*s+4.

Since `r>=20`, integer arithmetic then gives

    4*r <= 10*K_h+41,
    24*r+19 <= 20*s,
    24*r+20 <= 20*s,
    6*r+5 <= 5*s.

The penultimate improvement uses divisibility by four. Thus the proposed
necessary condition is `6*r+5 <= 5*s`, and a fixed target shift `s=r+c`
requires `r+5 <= 5*c` at every positive return time. Times below sixteen
are already excluded by the existing `early_no_return` theorem.

This improved the then-proposed `7*r+8 <= 6*s` by retaining the actual
overflow count until it is replaced by the exact target width. It does not
improve the sharp 3/4 time-rate bound of the independent-carry relaxation,
and does not assert unrestricted family nonreturn or a decimal Lychrel seed.
