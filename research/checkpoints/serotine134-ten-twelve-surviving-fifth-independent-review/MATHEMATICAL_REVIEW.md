# Independent mathematical review of the surviving fifth-predecessor arms

Paired source: `2ab1cb4178a79240d543250305905d7ce26d19d3`.

This is a source/math/API assessment. It does not assert native acceptance, existence of the displayed actual196 configuration, or exclusion of both branches.

## Carry convention

For a nongrowing input, write `NgCell x lo hi y a h` for
$$
a=\lfloor(x+lo)/10\rfloor,\qquad hi=\lfloor(x+h)/10\rfloor,\qquad
y+10(a+hi)=2x+lo+h.
$$
The low and reflected cuts belong to the same input row. The source obtains these equations from the authentic symmetric folded-carry transition, rather than treating the two cuts as independent free witnesses.

For a growing input, column i>0 emits
$$
(p_i+\ell_i)\bmod10+(p_{i-1}+r_i)\bmod10.
$$
The reflected transition remains `r_i=(p_i+r_{i+1})/10`. The public theorem retains the actual-cut equalities as well as the displayed columns.

## Nongrowing scalar cells

The five new closed cells have the following exact solutions, under their stated binary and column bounds.

| Input cuts/output | (x, next-low, next-reflected) |
|---|---|
| NgCell x 0 0 6 | (3,0,0) |
| NgCell x 0 1 0 | (10,1,0) |
| NgCell x 0 1 4 | (12,1,0) |
| NgCell x 0 1 5 | (12,1,1) |
| NgCell x 1 1 9 | (14,1,0) |

For `NgCell x 0 (1-b) (9+9*b) a h`, the possibilities are:
`(b,a,x,h)=(0,0,9,1),(0,1,14,1),(1,0,9,0)`.
This is precisely `x=9+5*a`, `b+a≤1`, `h=1-b`.

For `NgCell x 1 0 (9+5*b) a h`, the possibilities are:
`(b,a,x,h)=(0,0,4,0),(0,1,9,0),(1,0,6,1)`.
The x9 wrap case is essential. These formulas follow directly by substituting the binary outgoing quotient in the displayed cell equation, with the reflected quotient restricting x+h≤9 in the second cell.

## Growing scalar correlations

The growing heads3 and6 force input outer12 and15 respectively, with low1=1. Their second output4 or9 forces input second `1+9*h` or `3+9*h`, and low2=h, where h is the actual reflected1.

For the growing [3,4,10] third cell, let lo be low2 and h reflected2. The delayed second digit is respectively 1,2,0,1 for (lo,h)=(0,0),(0,1),(1,0),(1,1). The (1,0) case would demand a low output digit10 and is impossible. The other cases give `x=9+9*h`, next-low=h, lo≤h, next-reflected≤h, and reflected contribution≥8. This proves the fourth-output lower bound used to select the actual-history arm.

For the next fourth cell, the additional relation `h≤lo` is already supplied by that SAME third-cell result. The cases (lo,h)=(0,0),(1,0),(1,1) give respectively x=0,0,9; the last case requires next-reflected=1. Thus x=9*h, next-low=h, h≤lo and h≤next-reflected.

The rejected assignment x9/a0/lo0/h1/f1 satisfies the old quotient/remainder hypotheses but falsifies a=h and h≤lo. It is excluded exactly by the newly retained same-cut relation. No public premise is introduced.

For growing [6,9,5,9], the third and fourth equations independently force `x=2+9*h` and `x=7+9*h`, with next-low=h. No extra relation between the four final bits is justified or asserted.

## Actual-history selection

The source first applies the unchanged reviewed full4 provider to obtain U@k−5 with width W−2 and prefix [12,18,1+9*b,9+9*b]. Its predecessor must nongrow, giving V@k−6:
[6,9,5*b,9+5*c], with b+c≤1 and the actual low4=c.

For b=0, a growing predecessor of V would have [15,3+9*a] and a positive delayed second digit, contradicting V's zero third coefficient. The actual nongrowing predecessor therefore has [3,4,10,4+2*c+5*j], retaining all three fourth candidates4,9,6.

An actual positive-time row beginning [3,4] must have a growing predecessor: a nongrowing predecessor would begin [1,12], contrary to the accepted Global theorem's second≤10 conclusion on the exact canonical witness. The growing [3,4,10] fourth lower bound then selects c=0,j=1. The resulting predecessor is [3,4,10,9]; its preceding growing row is [12,1+9*a,9+9*c,9*e] with all three stated inequalities among cuts.

For b=1, c=0 follows immediately. A nongrowing predecessor of [6,9,5,9] would be [3,4,12,14]. Its own actual predecessor must grow by the same Global application, but the [3,4] delayed second digit is at most2, making third output12 impossible. Thus this branch grows directly to [15,3+9*a,2+9*c,7+9*e].

## Width, time and API

Reflection excludes width5 for the zero branch's [3,4,10,9] and width4 for the one branch's growing [15,3+9*a,2+9*c,7+9*e]. These are explicit boundary arguments, not assumptions of a wide row. They imply the public W≥8 conclusion.

The time guard k≥8 supplies every positive-time predecessor call through k−7. The zero branch's final row at k−8 is not assigned another predecessor. All natural-subtraction rewrites are guarded and all full-column identities use the same canonical witnesses.

The complete raw public/audit type is identical. The full literal audit expands the private branch definitions and applies the endpoint to the exact ten original arguments. The theorem exports a necessary two-arm cover and no occurrence or universal exclusion.

The author's finite scalar diagnostics are preserved as attributed evidence; this review did not rerun their 2,204-assignment domain. The historical rejected assignment was checked once as a targeted correction test. Native acceptance remains pending.
