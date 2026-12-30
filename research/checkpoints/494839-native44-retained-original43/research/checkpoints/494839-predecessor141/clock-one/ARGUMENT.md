# Clock-one inward-boundary compatibility

Status: SOURCE COMPLETE; NOT_INVOKED. Independent source review and native verification remain pending.

## Exact necessary condition

For an actual edge `edgeB width t Q R = true`, retain a nonempty source prefix `q = Q.take k`, with `0 < k <= width`. Define the actual source inward carry `c = highCarry t Q k`, the actual low carry `l = (norm q (leftLow t (cut t))).2`, and the actual following inward carry `c' = highCarry u R (k - advance t)`.

When `clock t = 1`, the necessary condition is:

`not (q[last] = 9 and l != c and c' = c)`.

The physical left port is `leftLow t (cut t)`. It is not replaced by the clock. The predicate uses the actual prefix length and the actual target depth. The generic theorem permits arbitrary target-normalization time `u` exactly as the accepted tail theorems do. The caps theorem specializes it to the same consecutive cap row at `u = t+1`, with the explicit unwrapped boundary `t+1 < 240`.

At actual binary carries, the triggered condition is equivalent to `c' = l = 1-c`. This equivalence is a mathematical reading of the two excluded cases and the existing carry bounds; the new source exports the Boolean necessary condition. It is not a sufficient realization criterion.

## Two disjoint source branches

* `advance t = 1`: reuse the complete existing `MovingBoundaryCompatibility.edge_boundary_compatible` theorem from exact source75e11efc3ab1102d3d7823abd3f115f642165611. The target inward depth is `k-1`.
* `advance t = 0`: invoke the two accepted `StationaryNineTail` endpoints from exact source0364ed03dc367c9e412d96e45dea5b706295d650. The target inward depth is `k`.

The accepted definitions are `clock t = if t%2=0 then 1 else 0` and `advance t = if t%4=0 then 1 else 0`. Therefore the new branch covers phases2 modulo4. Clock-zero/odd stationary edges remain unrestricted by this theorem.

## Same-row proof obligations

The actual edge supplies source length and coefficient bounds. The existing crop lemma identifies the retained last coefficient with `Q[k-1]`; the existing normalization bounds make the two unequal source carries exactly(1,0) or(0,1). The accepted stationary theorem excludes a matching target carry in each case. Its proof propagates complementary carries to the common physical source endpoint, where low and high carries equal the same scalar carry. No freely chosen suffix, independent row, or replacement carry occurs.

The combined module has three declarations and two axiom-print commands. It introduces no N12, phase27, phase36, terminal-domain, width-extension, or saved-graph premise. It preserves the old moving source verbatim. The new module does not evaluate or filter any saved graph.

## Identity and qualification

StationaryNineTail was fetched as source text from immutable commit35b524d052c2687cc5399040701e627effee5c86 at `lean/P196/W20ScalarT240/StationaryNineTail.lean`. Its8883 bytes match the accepted source SHA2566435ddf1789342da61543c1c6c6e18630ee70f5ce62f90b4919402e9925c9298. The existing accepted191 metadata records its825392-byte original object with SHA2560efb6ac5963b386e232fe10d9db06da5c03d362842be8d48206d2a7cdba40a15. This inquiry did not read that object. The historical source-only header remains unchanged.

The existing moving-wrapper peer c8331365ba0e85273629dcdbd3b99165dcc36c8f and its83 original-import records are retained exactly. That wrapper remains NOT_INVOKED. The new combined module also remains NOT_INVOKED. Forty-eight author source/API/identity checks passed without Lean, model, scalar enumeration, payload or archive execution. Root owns any new saved-graph filtering and independent review.
