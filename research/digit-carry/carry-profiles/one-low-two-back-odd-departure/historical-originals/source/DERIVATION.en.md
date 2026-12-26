> **English reading copy.** This is a translated presentation of [the preserved source](DERIVATION.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Matched E1/10 departure from low100/back011

## Exact scope

The new module is P196.Direct196Nongrowth.OneLowTwoBackOddDeparture. Its sole literal import is OneLowTwoBackBoundary. The current supplier source is 139d6701, its full6 source review is ac17f41e, and its original three-stage evidence review is 86020af3. A distinct Root admission is bound separately; this author does not invent it.

At the current column i, E grows to U of width L=E+1. U,T,R remain at width L. The actual current U/T/R low carries are100; their outer reflected carries are011. The growing predecessor satisfies

    e(i-1) = 1 + 9 B,     carry e i = B,
    B = carry e (E-(i-1)).

All symbols below refer to these SAME rows. No free carry bit is added to the public statements.

## Matched incoming equation

Let b=carry e(E-i), l=carry e(i+1), d=output e i. Foundation growth and the forward column equation give

    u_i + 10 B = d + (1 + 9 B) + b,
    d + 10 l = e_i + B.

Hence

    e_i + b = (u_i-1) + 10 l.

For the current U4/U6 branches, the exact copied incoming_a_base lemma gives

    U4: e_i = 3 + 9 b,  l=b;
    U6: e_i = 5 + 9 b,  l=b.

Both E3/12 and E5/14 aliases are retained. The predecessor's matched low assumption is explicit in every public interface.

## Internal room

For any nongrowing admissible row q of width N, if j<N, its low carry at j is0, and its reflected carry at N-j is1, then j+1<N.

If j+1=N, the reflected transition gives 1=q_j/10 because the inner carry is carry q0=0. The forward transition with low0 and terminal carry0 gives 0=q_j/10. This contradiction handles the last-column alternative directly.

At j=i+1, the U6 branch supplies this zero/one pair in U; the U4 branch supplies it in T. Thus j<E follows from L=E+1. No future-room premise is added.

## U6 obstruction

The accepted current seven-row table gives U6/T14/R9, next low010, and next reflected111.

At the successor, write x=U_j,t=T_j,r=R_j with actual inner reflected bits eta,theta,phi. The physical equations are

    1=(x+eta)/10,  1=(t+theta)/10,  1=(r+phi)/10,
    t=x%10+(x+eta)%10,
    r=(t+1)%10+(t+theta)%10.

All coefficients are at most18; all actual carries are at most1.

x=9 forces eta1,t9,theta1,r0, contradicting R-back1.
Otherwise x>=10. Then t+20=2x+eta with9<=t<=17.
t=9 again gives r0.
Otherwise r+20=2t+1+theta. R-back1 gives r>=9, hence t>=14, hence x>=17.

The SAME E5/14 predecessor gives

    U_j + 10 B = output(e,j) + (5+9B) + b_j.

Since output(e,j)<=9 and b_j<=1, U_j<=15. Thus U6 is impossible. The proof does not use a future Q cover.

## U4 successor rows

The accepted current U4 row gives U4/T9/R9, next low000, and next reflected011. At j=i+1 the SAME selected-Q cover yields these six rows.

| U_j | T_j | R_j | Q_j | Inner U/T/R backs | Following U/T/R lows | E_j base |
|---:|---:|---:|---:|:---:|:---:|---:|
| 4 | 9 | 9 | 9 | 111 | 000 | 1 |
| 7 | 14 | 9 | 9 | 011 | 010 | 4 |
| 8 | 17 | 14 | 9 | 101 | 011 | 5 |
| 8 | 17 | 15 | 10 | 110 | 011 | 5 |
| 8 | 17 | 15 | 11 | 111 | 011 | 5 |
| 9 | 18 | 17 | 14 | 010 | 011 | 6 |

The exact successor ancestor equation is

    e_j = (U_j-3) + 9 carry e(E-j),
    carry e(j+1) = carry e(E-j).

Thus the displayed bases mean E1/10, E4/13, E5/14, E5/14, E5/14, E6/15 respectively. No alias is discarded.

Completeness is deductive: use the zero U-back to normalize t=2x+eta; split t=9; otherwise normalize r+20=2t+theta; split r=9; otherwise use q+20=2r+phi with the four supplied Q alternatives. The author substitutes only the six declared rows as corroboration; no assignment search is performed.

## SAME selected boundary

The third public endpoint retains the supplied selected index, its room, the full Q9 prefix, and its Q10/11/14 exit certificate.

Because i<selected, j=i+1 is either strict or equal to selected. Strictness retains U4/U7/U8 with Q9. Equality retains U8/Q10, U8/Q11, or U9/Q14. The equality arm is never replaced by a strict inequality, and no exit witness is reselected.

## Public audit

Three full literal endpoint types are emitted with argument counts24,26,29. Row predicates and FourFollowing are expanded in the audit. The new source has not been compiled, replayed, or independently admitted. Native execution, provider originals, and ref mutation counts are zero.

