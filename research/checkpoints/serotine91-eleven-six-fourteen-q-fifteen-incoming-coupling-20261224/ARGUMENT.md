# Q15 actual incoming coupling

Both accepted parent conclusions are retained in full on the same canonical current row d/L. Write u=columnSum d L, T=nextColumns u L, R=nextColumns T L, Q=nextColumns R L. All indices are zero-based. Every bit is an actual carry on that same row.

The public premises are byte-identical to SixthCoupling's actual endpoint: current canonical row, width>=6, prefix[1,7,15,11,6,14], and three NG premises. Q5=15 occurs only inside the new conditional conclusion. No age, palindrome, later growth, first-hit, free bit or replacement-row premise is added.

The retained identity Q5=14+2*Tback6+Rback6 and the two bit bounds force Tback6=0,Rback6=1. The current u5=14 gives ulow6=1. The two parents also give uback6=0,Tlow6=0,Rlow6=1 and u6<=3 or u6=9. The accepted incoming theorem derives L>=10, providing interior room without a new premise.

Set eta=uback7,theta=Tback7,phi=Rback7. Actual emissions give:

T6=(u6+1)%10+(u6+eta)%10;
R6=T6%10+(T6+theta)%10;
Q6=(R6+1)%10+(R6+phi)%10.

Actual reflected recurrences give 0=(u6+eta)/10, 0=(T6+theta)/10, 1=(R6+phi)/10. All three bits are at most1. Therefore T6<=9, giving Tlow7=0; also9<=R6<=18, giving Rlow7=1. If u6=0, then T6<=2 and R6<=5, contradicting the last reflected equation. Thus u6 is1,2,3 or9.

| u6 | Correlated coefficients and reflected bits | ulow7 |
| --- | --- | --- |
| 1 | eta=theta=phi=1; T6=4; R6=9; Q6=0 | 0 |
| 2 | T6=5+eta; R6=10+2eta+theta; Q6=1+4eta+2theta+phi | 0 |
| 3 | T6=7+eta; R6=14+2eta+theta; Q6=9+4eta+2theta+phi | 0 |
| 9 | eta=theta=0; T6=9; R6=18; Q6=17+phi | 1 |

For u6=1, R6=6+2eta+theta and R6+phi>=10 force all three bits to1. For u6=2, the ranges T6=5..6 and R6=10..13 make both Q remainders explicit. For u6=3 the corresponding ranges are7..8 and14..17. For u6=9, the reflected u equation forces eta=0 and T6=9; the reflected T equation forces theta=0. The phi alternatives remain actual correlated R-row bits.

Five small private scalar lemmas isolate these calculations. A private physical helper obtains all scalar premises from actual admissibility, carry and NG equations. The two transport helpers are copied verbatim from accepted SixthCoupling R1. The public proof returns both full parents before the conditional result.

Only source construction, API/text comparisons and full1 audit regeneration were executed. No finite assignment census, inverse/orbit query, old proof/object reintake, Lean/native execution or ref mutation occurred. The separate generic Q15 obstruction is not imported or reconstructed. Independent source review and an original native gate remain outstanding.
