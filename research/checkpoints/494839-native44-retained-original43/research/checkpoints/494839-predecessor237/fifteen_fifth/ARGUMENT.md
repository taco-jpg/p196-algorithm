# Fifth-column compatibility for the remaining third15 branch

Write a,b,c,d for the actual fifth coefficients at phases73,74,75,76. Let h be the phase73 reverse cut5, v the phase74 reverse cut4, k the phase74 reverse cut5, and l the phase75 reverse cut5. These are distinct ports of the same outgoing Run.

The previous one-cut theorem fixes the fourth coefficients to13,8,11 and the phase73/75 reverse cut4 values to1. The fourth-column equations give low carries at cut4 equal to1,0,1 and delayed phase74 digit8+v. The fifth-column equations are a≤16, (a+h)/10=1, b=(a+1)%10+(a+h)%10, v=(b+k)/10, c=b%10+8+v, (c+l)/10=1, and d=(c+1)%10+(c+l)%10.

The bound a≤16 comes from the existing incoming SAME-row theorem. The late SAME-row theorem restricts d to1,2,3,4,5,9,10,11,12,13,14. All four ports are binary. The new arithmetic theorem keeps these assumptions explicit.

The a=9 case would force h=1,b=0,v=0,c=8, contradicting (c+l)/10=1. Thus10≤a≤16. The remaining proof splits the stated binary values and seven possible a values. This is Lean proof source, not a new numerical-query result. The a=14 case gives only forbidden d values and disappears.

| a | h | v | b | c | d | extra |
|---|---|---|---|---|---|---|
| 10 | 1 | 0 | 2 | 10 | 1+l | |
| 11 | binary | 0 | 3+h | 11+h | 3+2h+l | h=1 implies l=0 |
| 12 | 1 | 0 | 6 | 14 | 9+l | |
| 13 | binary | 0 | 7+h | 15+h | 11+2h+l | |
| 15 | binary | 1 | 11+h | 10+h | 1+2h+l | |
| 16 | 0 | 1 | 13 | 12 | 5 | l=0 |

The actual wrapper supplies every premise from identical caps rows, base and actual traces. Its width premise is6 because the inherited incoming fifth bound consumes the next incoming column. The generic outgoing Core itself only needs width5.

The Core imports only the accepted SuffixDefs and Spec chain. Runtime owns its released first invocation. The actual wrapper remains held. Full earlier source/API records include historical proof versions under distinct source-specific paths; no merged accepted native cone is claimed. No consumed numerical computation or physical predicate was replayed.
