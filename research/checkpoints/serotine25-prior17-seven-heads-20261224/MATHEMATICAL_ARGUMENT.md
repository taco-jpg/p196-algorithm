# Prior17: one further actual predecessor

Status: complete Lean source attempt; no compiler, checker, or imported audit has run for this module. Source `0070e874391534cdcb1f386eaec70ff9b6c663246787ebc3350527ee52dcc9c4` imports the frozen, still-pending PriorClockTen source `b6fe01626edef0f0d7b74e68dfc691dc2d604ff67cd6880540cbe18a2b393fbb`. The four intended theorem types 和 the expanded `SevenCases` contract are supplied in `ImportedAudit.lean.txt`.

## Exact remaining head alternatives

Let A be the actual predecessor of P. The target P has width at least3 和 paired coefficients P0=7, P1 in {1,6}. No third coefficient is assumed. The proof retains A's original width K 和 every carry from A's own scan.

| P1 | A terminal carry | A0 | A1 | carry A1 | carry A(K−1) | carry A2 | carry A(K−2) |
|---|---:|---:|---:|---:|---:|---:|---:|
|1|0|3|10|0|1|1|1|
|6|0|3|13|0|1|1|0|
|6|1|16|9|1|0|1|0|

These are necessary alternatives only. The theorem does not assert realization of arbitrary tails or that any listed finite prefix lies in orbit196. The source derives K>=3; sharper small-width observations are not needed for the selected actual196 branch 和 are not separate claims.

## Nongrowth predecessor

The original outer equation is

`7 + 10*carry(A,1) = 2*A0 + carry(A,K−1)`.

The original reflected terminal equation gives `0=(A0+carry(A,K−1))/10`, while `carry(A,1)=A0/10`. The original bit bounds therefore force A0=3, the low cut1 carry0, 和 the high cut1 carry1.

Write a=A1 和 c=carry(A,K−2). The SAME reflected transition says `1=(a+c)/10`. The actual nongrowth emission says `P1=a%10+(a+c)%10`. For 0<=a<=18 和 c in {0,1}, these imply a=10,c=1 when P1=1, 和 a=13,c=0 when P1=6. The complete 38 scalar choices are expressed as an ordinary Lean `decide` certificate. The forward recurrence on that same A1 then fixes carry(A,2)=1.

## Growth predecessor

The original outer equation is

`7 + 10*carry(A,1) = A0+1`.

Together with the actual terminal carry1, the reflected top quotient, 和 original carry bounds, this forces A0=16 和 carry(A,1)=1. Let b=carry(A,K−1), c=carry(A,K−2), a=A1. The SAME backward transition retains `b=(a+c)/10`. The delayed overflow digit from A0 is `(16+b)%10`, so

`P1=(a+1)%10+(16+b)%10`.

Output1 is impossible. Output6 forces a=9, b=0, c=0. The full 76 scalar choices are again a fixed ordinary Lean `decide` certificate; no word or graph enumeration occurs. The actual forward recurrence gives carry(A,2)=1. The target width lower bound first gives K>=2; K=2 then contradicts the original source symmetry A0=A1, hence K>=3. The two alternative width changes are both retained in the theorem.

## Same-history prior17 consumer

The existing PriorClockTen theorem supplies the same five canonical rows A→P→T→R→Q, with T growing, R nongrowing, Q0=10, Q1=17. Its original head classification gives T0=14, R0=5, P0=7, and either T1=3/P1=1 or T1=12/P1=6. The Q1=8 branch is excluded only by the supplied Q1=17 equality. The full original `Heads` 和 `PreviousCases` statements remain in the new conclusion.

The new canonical consumer applies the predecessor theorem to that SAME A→P edge. `representation_next` 和 `canonical_columns_agree` identify only physical coefficients0,1 和 the actual `nextWidth`; no off-width function equality is used. The resulting conclusion keeps the original M=L, W=V=L+1 equations, plus `nextWidth(A,K)=M` 和 the complete `SevenCases` carry record. The actual196 adapter uses literal times t,t+1,t+2,t+3,t+4; no extra clock, first-hit, or third-coefficient assumption is introduced.

## Scope, provenance, and remaining obligations

Root10 confirmed this exact surviving-17 continuation unassigned. Researcher18 retains its different full-scan T14,9 elimination 和 its frozen priorclock10 six. This module does not touch either source. Existing Foundation equations 和 PrefixObstruction16c are reused through the priorclock10 import.

The current mathematical proof argument is complete at source level. Actual strict compilation, SAME-object official replay, full intended-type 和 axiom audit, dependency byte binding, 和 permanent GitHub checkpoint publication remain required. The initial publication was delayed by the shared GitHub API's real rate-limit403; no alternate credentials or publisher were used. Full source/audit/argument/status were retained locally, in this agent's persistent tool store, 和 as the complete Serotine3258 source checkpoint. An ordinary necessary GitHub read later succeeded, allowing normal immutable checkpoint publication. Earlier accepted proofs are not being rebuilt or replayed.
