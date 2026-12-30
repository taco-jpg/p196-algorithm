# Conditional early inversion of high13 fifth12

Premise: w=fifth17(x,a,b,c,d) lies in {10,11,14,15,16}. This is explicitly assumed; this packet does not prove or import the late cover. The bits a,b,c,d are independent, and the two actual gates are (x+a)/10=1 and (sixth15(x,a,b)+c)/10=1.

The following is a hand simplification of the accepted scalar definitions, not a diagnostic or witness search.

| x | Scalar possibilities before the five-value premise | Consequence of the explicit premise |
|---|---|---|
| 12 | a=0 gives w=9+c; a=1 gives w=11+c | c=1-a |
| 13 | a=0 gives w=13+c; a=1 gives w=15+c | a=0 implies c=1 |
| 14 | The phase15 gate forces a=0. With b=0, w is9,17,or18. With b=1, w=10+c. | b=1 |
| 16 | a=0 forces c=1 by the phase15 gate and gives w=8. With a=1, w=9+c. | a=c=1 |
| 17 | a=0 gives w=11+c; a=1 gives w=13+c | c=a |
| 18 | a=0 gives w=15+c. With a=1, w is9,17,or18. | a=0 |

Each of the six pure proof obligations is a closed theorem over four Fin2 bits, with16 assignments and the original two quotient gates. The full cover predicate is unfolded before decide+kernel. No compiler or diagnostic was invoked in the author lane.

The actual module applies the accepted SAME-row ActualProfile from original low11 plus actual H13cut4one. It projects phase17 fifth from the exact prefix through a typed local equality, transfers the explicit FiveValues premise to the scalar w, and invokes the new pure theorem.

The existential endpoint retains x,y and all six bits a,b,c,d,e,f together with the complete original ActualProfile. The pointwise endpoint rewrites only the already recorded x/a/b/c identities. There is no extra width hypothesis and no identification of distinct omitted-suffix carries.
