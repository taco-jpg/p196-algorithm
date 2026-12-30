# Original31 obstruction through the SAME28/29/30 history

Status: complete Lean source with independent source/math/API review PASS at `6df2727871241274f11918062d60941ce38cfc8d`. Compilation, official replay 和 endpoint audit remain pending. No census, solver, native constructor, compiler, cache operation or ref mutation was performed.

## Exact public statement

For original `capsB width rows=true` 和 an independent offset b=0/80/160,
`(rows.getD (b+31) []).take 4 ≠ [8,10,11,13]`.
There is no additional width, family, lower-bound or selected-carry hypothesis. Accepted WidthSix supplies the necessary four- 和 five-cell projections.

## Actual phase30 inverse

Assume actual31.take4=[8,10,11,13]. Write the SAME actual30 four-prefix as[15,a,z,w] 和 retain its actual suffix carry c30 at depth4. The phase30 stationary equations fix
a∈{4,13}, z∈{7,16}, w∈{6,15}.
The already-bounded quotients are split into0/1 before modulo normalization; the original30 fourth carry is never identified with an earlier row's carry.

## Actual phase29 inverse

Write the SAME actual29 four-prefix as[17,A,B,C] with its own actual depth4 inlet. Clock0 和 low inlet0 give head equation7+(17+H29(1))%10=15, hence H29(1)=1.

The second target a fixes either A=11 with actualH29(2)=1, or A=16 with actualH29(2)=0. In the A=11 arm, the third target z fixes B=13 with actualH29(3)=0, or B=17. In the B=13 arm, the fourth target w forces C≤7. In the A=16 arm, the third target gives B≤7.

Consequently the actual29 row satisfies one of:
1. A=16 和 B≤7;
2. A=11 和 B=17;
3. A=11, B=13 和 C≤7.

The private scalar lemmas retain both ninth-coefficient exceptions: high-one with x9/c1 produces target0; high-zero with x9/c0 produces target9. These exceptions are removed only where the actual target domain excludes that exact value.

## SAME moving28 contradiction

Write actual28.take5=[9,p,q,r,s] 和 c=actualH28(5). Its original low inlet1 sends head9 to low carry1. The first target17 forces p=7. Define k=(s+c)/10 和 j=(r+k)/10; both are the actual nested suffix quotients, bounded by1. The remaining target coordinates are

```text
A = q%10 + (7+(q+j)/10)%10
B = (r+q/10)%10 + (q+j)%10
C = (s+(r+q/10)/10)%10 + (r+k)%10.
```

If A=16, then q=9 with j=0, or q=18. The first case gives the high contribution9 to B; the second gives8 or9. Thus B≥8, contradicting case1.

If A=11, then q=4 or13. The high contribution to B is at most5, while its low contribution is at most9, so B≤14. This contradicts case2.

If additionally B=13, exact quotient normalization gives either q=4,r=9,k=0, or r=18. The coefficient9 branch retains the actual k=0 correlation; its high contribution to C is9. The r18 branch has high contribution8 or9. Hence C≥8, contradicting case3. The possible r9/k1 wrap is not discarded generically; it is incompatible with the preceding SAME-row equations.

## Physical binding 和 dependencies

The public proof projects exactly three original edges: phase30 depth4→31 depth4, phase29 depth4→30 depth4, 和 moving phase28 depth5→29 depth4. Each projection uses `caps_window_partial_edge` with the actual `highCarry (b+s) (rows.getD (b+s) []) k`. Accepted HeadDomains fixes original heads28=9,29=17,30=15 separately for b0/80/160. The source never substitutes a free partial-edge inlet for an actual carry.

Direct imports are only accepted PrefixWindowCaps, HeadDomains, WidthSix 和 JointPhysical. Seven structural helpers 和 the earlier phase30 two-coordinate proof are copied with exact attribution; no pending theorem is imported. Nine new finite lemmas provide the source30/29 classification 和 moving28 obstruction. The public theorem composes them once.

## Scope

This is a generic original31 prefix exclusion. Root's separate downstream composition may use its consequence for the A family; this source does not assert that composition or a global P196 result. Frozen31/43 source identities remain untouched.

## Independent review

The exact-source review checked all eight copied declaration bodies, all nine new finite lemmas, both coefficient9 exceptions, the three original29 cases 和 the complete original28/29/30 adapter. Its verdict is PASS_SOURCE_ONLY_UNCOMPILED_UNREPLAYED. This does not supply a Lean elaboration, kernel replay or endpoint axiom receipt.
