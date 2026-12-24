# Saved prefix edges obstruct a raw-port affine ranking

Nineteen saved edges have source mask7 at consumed depths23 or24 for the retained case (m,b)=(6,0). Their positive integer weights sum to118818. The weighted sum of their source-minus-target differences is exactly zero in every one of the30 raw low/high/delay coordinates.

This prevents any single affine functional of those30 coordinates from strictly decreasing on all19 edges. It also prevents a finite lexicographic tuple of affine functionals from strictly decreasing on all19: each first-component difference would be nonnegative; its positive weighted sum is zero, hence every first-component difference is zero. Repeat for subsequent components.

## Exact domain

The recorded prefixes use all10 original Transition/emission equations, the genuine initial ports, the fixed11 row prefixes, Route1 over I indices2 through8, binary D, plus the accumulated K/I/G high mask. All19 reconstructed paths also have I prefix84991414 and P fourth coefficient2. Three shared length19 prefix paths supply the support; each appends4 or5 cached steps before its selected ranking edge. The final arithmetic check covers467 path columns and4670 original local transition equations. No new outgoing row was queried.

This is a statement about the current consumed-prefix abstraction. The additional actual S→R predecessor is not imposed. No ordinary integer realization, actual196 occurrence, or compatible physical centre is supplied. Several targets are certified finite-dead or have unknown outgoing rows; neither status is silently converted into closure.

## A more useful refinement remains possible

Every selected edge has F port(low0,high1,delay0) and E port(low1,high1). A separate symbolic absorbing-pair argument can exclude these ports from a finite physical completion. Therefore this certificate does not obstruct a ranking restricted by physical-centre coaccessibility. It demonstrates why the full raw-prefix domain is too broad.

The old depth19 convex terminal-separator obstruction is distinct. Its UNKNOWN-to23 addendum remains unchanged. This new support genuinely reaches depths23/24 in the saved prefix model, but still lacks physical completion.

## Files and status

- certificate.json retains the positive weights, all30 deltas, original columns, shared prefix paths, exact cached-edge indices, unknown/dead distinctions.
- verify_certificate.mjs checks the explicit paths and integer balance without exploring any graph.
- AZeroAffineRankObstruction.lean is a complete source-only integer arithmetic proof of weighted_delta_zero and no_strict_integer_affine_rank. Native verification has not run.
- analysis.json retains bounded optimizer failure and partial cached-domain statistics; optimizer output is not trusted as the proof.

The original recorded-edge budget remains exactly20000. No CI, ref, native ledger, resource cap, or accepted source was changed.
