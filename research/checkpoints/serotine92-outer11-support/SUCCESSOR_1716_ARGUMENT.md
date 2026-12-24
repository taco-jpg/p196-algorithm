# Actual successor prefix (1,7,16)

Status: complete excluded source; four endpoints remain uncompiled, unreplayed 和 unaudited.

For one admissible source q of width L, output prefix (1,7,16) with physical output width at least three forces source width at least four by the already accepted input_width_ge_four. The accepted no-overflow outer bound rules out terminal carry zero. Thus the actual source grows, its output width is at least five, 和 the physical fourth output position is legitimate.

For the overflow proof, the outer equation gives q0=10 和 low carry1=1. Let h1,h2,h3 be the actual reflected carries at L-1,L-2,L-3. They lie in {0,1}, with h1=(q1+h2)/10. The second output equation forces q1=6 or15. In the15 case, the delayed digit is at most6 和 the other output digit at most9, contradicting the third output coefficient16.

Hence q1=6 和 low carry2=0. The third output equation forces h2=1 和 q2=9. The actual backward transition forces h3=1; the low recurrence gives low carry3=0. The delayed digit in the fourth output is then (9+1)%10=0. The other digit is the actual bounded decimal output digit, giving output3<=9.

The canonical endpoint transports via representation_next 和 canonical_columns_agree. It derives N>=5 before requesting agreement at index3. The orbit endpoint reconstructs the SAME predecessor orbit n(t-1), retaining n>0 和 t>=1.

The sole import is the accepted PrefixObstruction module, with its original Foundation dependency. This leaf is separate from the lower-extremal equality C1=C2+2. No generic enumeration, independent inverse, unrestricted P196 claim, branch mutation or native process is introduced.

Source: SuccessorPrefix1716.lean.txt.
Expected types: SuccessorPrefix1716ImportedAudit.lean.txt, four explicit examples 和 four imported axiom queries.
