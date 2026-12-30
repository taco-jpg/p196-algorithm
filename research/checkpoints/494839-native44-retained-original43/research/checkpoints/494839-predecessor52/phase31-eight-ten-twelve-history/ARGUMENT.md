# SAME28/29/30 history behind original31 [8,10,12]

Status: complete source with independent source/math/API review PASS. Compilation, official replay 和 endpoint audit remain pending.

Q_s denotes the actual row at b+s; H_s(d) is its actual suffix high carry. The offset b is independently0,80 or160.

## Original30 domain

The actual30 head is15. Its depth3 edge, with actual inlet k=H_30(3), gives

```text
(a+1)%10+(15+(a+(z+k)/10)/10)%10=10,
(z+(a+1)/10)%10+(a+(z+k)/10)%10=12.
```

Coefficient bounds≤18 和 the same actual quotient bits give a∈{4,13}, z∈{8,17}. This is symbolic arithmetic, without a new domain table.

## Original29 cases

The actual29 head is17. Write Q_29.take3=[17,A,B], c=H_29(3). Its head equation forces (A+(B+c)/10)/10=1. The second output gives (A,(B+c)/10)=(11,1) for a=4, or(16,0) for a=13. The third output then gives all four cases:

| Actual30 prefix | Actual29 prefix | H_29(3) |
|---|---|---:|
| [15,4,8] | [17,11,13] | 1 |
| [15,4,17] | [17,11,18] | 0 |
| [15,13,8] | [17,16,3] | 1 |
| [15,13,17] | [17,16,8] | 0 |

The copied high-one/high-zero inverses retain the coefficient9 wraps; their outputs0/9 cannot equal these third outputs8/17.

## Same-history elimination

The actual28 depth4 moving projection targets the SAME29 triple. Its head equation fixes source second7. Two existing symbolic bounds are copied with their exact proofs: target second16 forces third≥8, while target second11 forces third≤14. They remove the third 和 second table rows respectively.

The fourth row supplies actual29.take3=[17,16,8] 和 H_29(3)=0. The independently source-reviewed new29 cut applies to those exact rows 和 carry. It uses the complete original28 edge 和 the accepted regular moving-nine-tail theorem at source depth4/target depth3.

Only the first table row remains. The public adapter returns SAME30.take3=[15,4,8], SAME29.take3=[17,11,13] 和 actualH_29(3)=1.

## Scope

Accepted WidthSix supplies every depth bound. Source30 depth3, source29 depth3 和 source28 depth4 inlets remain distinct actual suffix normalizations. No unknown-row periodicity, selected inlet, extra width premise, realizability claim, whole31 exclusion or global P196 claim is introduced.

Four imports are accepted foundations. The direct new29 dependency has independent source review PASS but remains uncompiled/unreplayed. Eleven private helpers are copied exactly; three private lemmas are new. Frozen priority8 和 frozen43 remain unchanged. No compiler, checker, replay, census, solver, cache, ledger or ref operation was performed.
