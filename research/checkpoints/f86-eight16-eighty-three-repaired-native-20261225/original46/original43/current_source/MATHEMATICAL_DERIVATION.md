# Same-history derivation

## One predecessor pair

The proof takes a single canonical a,p,V,W witness from accepted EightContinuation, retaining its complete growing-column equalities and eight-column prefixes. Exact helpers copied from accepted Eight49 derive the incoming facts on that same witness. Eight49's public theorem supplies only U/Q alternatives; its separate existential witnesses are not combined with the chosen pair.

Symmetry gives V>=15. Since W=V+1 and L=W+1, W>=16 and L>=17. The prefixes give low A8=1 and low P8=0. On U9=16, the same incoming helpers give A8 in {6,15} and P8=P9=8.

## Incoming tenth column

With z=A9 and b=carry A(V-10), actual high transition gives carry A(V-9)=(z+b)/10. Growing emission at 9 gives

    8 = (z+(A8+1)/10)%10 + (A8+(z+b)/10)%10.

The private Nat proof explicitly separates the quotient (z+b)/10 into 0 or 1 before arithmetic normalization. It derives A9=2 or 11 without falsely assigning one A9 to each A8. At the next emission, the first digit is at most9 and the delayed term lies in1..3, giving1<=P10<=12. The same P prefix gives low P9=low P10=0. The actual growing P-to-U boundary is

    U10=P10%10+8+carry P(W-10),
    carry P(W-10)=(P10+carry P(W-11))/10.

The inner carry is a bit. Splitting P10<10 versus P10>=10 proves U10>=9. Admissibility gives U10<=18.

## Actual future carries

Let a=carry U(L-10), b=carry T(L-10), c=carry R(L-10). The same U prefix U5=8,U6=3,U7=4,U8=9,U9=16 gives low U9=0 and low U10=1. The three actual non-growing updates give

    T9=12+a, R9=4+2*a+b, Q9=9+4*a+2*b+c,
    low T10=1, low R10=0.

For actual inner bits u=carry U(L-11), s=carry T(L-11), r=carry R(L-11), write w=U10, v=T10, x=R10. The physical boundaries supply

    a=(w+u)/10,
    v=(w+1)%10+(w+u)%10,
    b=(v+s)/10,
    x=(v+1)%10+(v+s)%10,
    c=(x+r)/10,
    Q10=x%10+(x+r)%10.

The last equation uses derived low R10=0.

## Q2=7 and low Q9

canonical_successor_two_forces_third_seven is applied to the SAME p at orbit196(t-1) and target d. The original ht gives t-1+1=t; orbit_add transports the actual step and the original palindrome to the required eight-step statement. This yields Q2=7. Q0=11, Q1=2 and Q3 through Q8 all9 then derive carry Q9=0 recursively. No low-Q premise is added.

## Excluding Q9=9

If Q9=9, its expression forces a=b=c=0. The incoming lower bound and actual equations then force w=9,u=0,v=9,s=0,x=9,r=0 and Q10=18. Actual high Q10 and high Q9 are1, while low Q10 is0. Growing emission therefore gives B9=9 and B10=8. Canonical transport through the original three following non-growing steps and palindrome implies Compatible B9 B10. The accepted decidable relation rejects(9,8), yielding a contradiction on the same future rows.

## Residual support

The small Nat proof splits the ten possible w values and three carry bits, substitutes dependent values in order, and uses the accepted Q9 alternatives. The resulting necessary support is:

| U10 | Q9 |
| --- | --- |
|9|10,11|
|11|14|
|12|14|
|13|14|
|14|14,15|
|15|15|
|16|15,16|
|17|16|
|18|16|

Thus U10=10 is excluded. This source proof construction is not a run of a numerical model or finite census. The module remains uncompiled.
