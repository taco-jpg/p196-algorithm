# Three predecessors of actual [13,5,9,15,5+9u]

Status: SOURCE_ONLY_UNCOMPILED. The complete Lean source and expanded audit are a new candidate. No Lean process, checker, accepted proof replay, object acquisition, or orbit-196 computation has been invoked.

## Exact entry and conclusion

The sole public theorem takes natural t, n, u, a digit function d, 6 <= n, u < 2, Canonical (orbit 196 t) d n, and the exact five-column head [13,5,9,15,5+9u]. It adds no age, sixth-column, or structured-fourth premise.

The conclusion retains the current canonical witness and head, proves n >= 12 and t >= 6, and selects three actual canonical predecessor rows y/K, z/R, w/W at t-1, t-2, t-3. Their widths satisfy K=n, R=K, W+1=R, and W>=11. Their full maps, raw prefix relations, physical carries, fifteen actual State cuts, and three terminal equations are retained in one existential history.

| Step backwards | Same actual source prefix | Mode | Low carries 1..5 | Far carries 1..5 |
|---|---|---|---|---|
| Current to y/K | [6,12,14,7,2+5u] | Nongrowing | 0,1,1,0,0 | 1,1,0,0,1-u |
| y/K to z/R | [3,6,7,3,11+2u] | Nongrowing | 0,0,0,0,1 | 0,0,0,1,u |
| z/R to w/W | [12,3+9a,13,9,1+2u] | Growing | 1,a,1,1,0 | a,1,0,0,k |

Both a and u are bits. The actual terminal k is another bit and is not equated with either. Its exact terminal equation is carry(1+2u,k)=0.

## Why each mode and source is selected

The first head is thirteen. The existing public forward-head-above-ten theorem forces the incoming row to be nongrowing. Existing exact nongrowing inversion handles thirteen, five, fifteen, and five-or-fourteen. The neutral-nine cell has low=high=1. Its full original cell equations uniquely give source fourteen, next low one, next far zero; the new small private lemma records precisely this boundary.

For a growing predecessor of [6,12,14,7,2+5u], the existing source balances (6,6) and (6,8) give the next sources 6+9a and 8+9b. The fourth output seven, together with the next reverse carry, forces source nine and its far input zero. The fifth output is then at least nine, contradicting 2+5u in {2,7}. The nongrowing source and all five physical ports follow by direct calls to the accepted inverse.

For [3,6,7,3,11+2u], the raw nongrowing first three cells give [1,13,3]. This is not discarded merely because a scalar row looks unusual. The already selected predecessor is actual and canonical; its own width supplies a positive clock. The existing actual-head-one/high-second exclusion applies to that SAME row.

The growing branch uses the existing prefix frame and balances (3,3), (3,4). The fourth output three fixes the second far bit to one, the following far bits to zero, and source fourth nine. The fifth equation and its reverse carry force source fifth 1+2u. The actual last far cut k remains free. All eight (a,u,k) combinations survive the local five-cell equations.

## Width boundaries and the additional coupled sixth obstruction

At oldest width five, reflection identifies source columns zero and four, contradicting twelve versus one or three. At width six, columns two and three would identify thirteen and nine. At width seven, columns two and four conflict. At width eight, columns three and four conflict. At width nine, the central fifth column is one or three, contradicting the existing admissible central-even condition.

Those checks give W>=10. The initial published argument stopped there. The final candidate adds a different argument using three SAME-row sixth columns; it does not infer a larger width merely by repeating the prior finite list.

Write v=columnSum w W, p=columnSum z R, q=columnSum y K. The retained full maps and physical cuts give

- p(5) = v(5)%10 + (1+2u+k);
- q(5) = (p(5)+1)%10 + (p(5)+carry(p,R-6))%10;
- current(5) = q(5)%10 + (q(5)+carry(q,K-6))%10;
- carry(v(5),carry(v,W-6))=k;
- carry(p(5),carry(p,R-6))=u;
- carry(q(5),carry(q,K-6))=1-u.

If W=10, the fifth low and far cuts coincide, so k=0. Reflection gives v(5)=v(4)=1+2u, hence p(5)=2+4u. Now R=K=11. The physical sixth carry of p is both u and (p(5)+1)/10=0, forcing u=0. The same sixth equation then gives q(5)=6. Its sixth carry is zero, whereas the retained far fifth cut is 1-u=1. This contradiction excludes W=10 and establishes W>=11, K=R=n>=12.

The oldest actual width is at least five, so the accepted width-five clock theorem gives 3 <= t-3. The natural-subtraction arithmetic yields t>=6, with the explicit intermediate clocks also retained.

## Surviving boundary models and limits

The reproducible local diagnostic records 136 sixth-cell profiles. Width ten has no compatible profile. Width eleven has eight necessary sixth profiles; including both a values gives sixteen complete symmetric admissible row models whose three forward column maps match all stated prefixes, modes, and physical ports. These are hypothetical admissible rows, not claims of occurrence in orbit 196. They establish that this finite boundary argument does not justify removing width eleven or either bit arm.

The theorem therefore makes no False claim and no FwdW3 membership claim. It preserves the unresolved actual occurrence question together with stronger exact sixth-column constraints.

## Reuse, provenance, and attribution

The only imports are Lean and the existing BTenEighteenZeroNineReturn module. Six existing private utilities are accessed by the official mkPrivateNameCore mechanism, with the exact supplier module and namespace. No accepted helper proof is copied into the candidate.

The source-only plan selects exactly 124 whole accepted rows from the previously qualified 136-row residual100 plan. The resulting project graph has 125 nodes and 193 project import edges, with Lean and Std as external standard roots. No pending residual100 module is required for this standalone core. Original historical three-stage qualifications are retained exactly and are not upgraded.

Root supplied the initial three-step outline and the proposed width-five through width-nine checks. The source author checked all original equations, wrote the complete Lean candidate, and added the coupled sixth-column width-ten obstruction. The author checks are not an independent peer. A distinct source/API peer and actual native gates remain pending.

The earlier partial construction chunks and preliminary width-ten argument remain preserved. The current complete source is newly assembled after the cloud runtime replacement; no unavailable prior whole-source bytes are claimed to have been recovered. The host stayed offline.
