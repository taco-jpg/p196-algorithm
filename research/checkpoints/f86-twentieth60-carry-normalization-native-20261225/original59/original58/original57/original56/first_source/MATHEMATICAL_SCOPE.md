# SAME U14 = 3: correlated column 15 and incoming column 16

Status: SOURCE_ONLY_UNCOMPILED. This is a new consumer of the frozen ThreeZeroCut endpoint, whose generic mirror-tail supplier and specialized consumer are pending native evidence. The entire prior conclusion, all 17 original binders, 14 premises and five branch implications remain literal conjuncts. The additional assumptions U10 = 14 and U14 = 3 occur only as conclusion antecedents.

## New column-15 restrictions

The retained Fourth formula and ThreeZeroCut carry give T14 = 8, R14 = 17 + b15 and Q14 = 15 + 2*b15 + c15. Bounded low carries therefore give the actual low U/T/R carries at 15 as (0,0,1).

Let x = U15 and let a,b,c be the actual U/T/R reflected carries at L-16. The SAME nongrowing transitions give

    1 = (x+a)/10,
    T15 = x%10 + (x+a)%10,
    b15 = (T15+b)/10,
    R15 = T15%10 + (T15+b)%10,
    c15 = (R15+c)/10,
    Q15 = (R15+1)%10 + (R15+c)%10.

All cuts are the actual row carries, bounded by one. These equations imply the following correlated ranges, using symbolic quotient splits only:

| Q14 | Necessary U15 values |
|---|---|
| 15 | 10 through 12 |
| 16 | 9, or 12 through 14 |
| 18 | 9, 14, 17, or 18 |

In particular U15 is neither 15 nor 16. In that excluded interval T15 is between 10 and 13, so b15 = 1 and R15 is at most 7. Hence c15 = 0 and Q14 = 17, contrary to the retained support. This is a necessary-support result; no listed value is claimed realizable.

If U15 = 9, the actual U reflected carry at L-16 is 1 and T15 = 9. The next two cuts give exactly one of these two alternatives:

- Q14 = 16, R15 = 18, reflected T carry at L-16 = 0, and Q15 is 17 or 18.
- Q14 = 18, R15 = 9, reflected T and R carries at L-16 both equal 1, and Q15 = 0.

## SAME incoming predecessor

The copied current extraction returns the SAME canonical predecessor p,W with L = W+1, P0 = 10, P14 = 9, low carry P15 = 1 and reflected carry P(W-15) = 0. It is not combined with an independently chosen ancestor.

W = 16 would identify that reflected zero with carry P1 = (10+0)/10 = 1. Thus W is at least 17 and L is at least 18; column 16 is genuinely internal to the predecessor.

The reflected recurrence gives P15 at most 9. Growing emission gives U15 = (P15+1)%10 + 9. Therefore U15 = 9 forces P15 = 9 and the next reflected P cut to zero, yielding U16 at least 9. If U15 is at least 10, then P15 is at most 8 and U15 = P15+10. The SAME next emission is bounded by 9+(P15+1), so U16 is at most U15.

No generic mirror-tail induction is re-proved. Root179/CG's existing supplier is used only through the retained ThreeZeroCut endpoint. No numerical model, census, Lean process, native replay, original endpoint or ref operation is used in this source preparation.
