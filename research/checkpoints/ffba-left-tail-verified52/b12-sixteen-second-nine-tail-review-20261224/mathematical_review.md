# Same-word late-F16 exclusion

Review target: RootEightThirteenTwelveSixteenNineExclusion, current source SHA256 50a1aff38b9129871269f803c4b2ae9adfb2ed1c611291084807626ce7979ff2. Static source and API review; native compilation is pending.

## The preserved witnesses

The first public theorem preserves the complete returning_phase10_twelve_one_sixteen_next_head conclusion and the same witnesses r,s,A,T,D,p,b,a,x,E,k,U,u,v,F,l. Its 71 original constructor entries remain in the same order; the final hnot adds the condition F.headD 0=16 implies D.tail.headD 0≠9. The second endpoint translates these positions back to the original Q7 and Q9.

## From the proposed D prefix to the same A and T

The existing F16 implication gives D.headD 0=10 and, under the contradictory assumption D.tail.headD 0=9, gives exitCarry D.tail.tail.reverse 1=1. The full source-front equation has A++[z,14]=aligned D 1 1 with z=5 or14. Expanding D=10::9::H with the actual reverse carry of H equal to1 gives:

    A++[z,14] = 2::0::aligned H 1 1.

The two short-A cases are rejected by the actual appended z,14. Thus A=2::0::A2, and the exact remaining equation A2++[z,14]=aligned H 1 1 is retained.

The same source-front row has s=8, so T=residualImage A 8 z. The actual carry of A2.reverse at (z+1)/10 is at most1. Consequently the reverse carry through 0::A2 is0, and the second coefficient of this same T is2.

## From T to the fourth coefficient of Q13

The existing nine late rows for D.head10 give T.head10, exitCarry T.tail.reverse 1=0 and Q13.third5. Write T=10::2::P. The actual carry c=exitCarry P.reverse 1 is a bit, so

    W=aligned T 1 1 = 1::w::K,
    w=5 or6,
    K=aligned P 0 1.

The bound on W supplies a bound on K. Its reverse inlet0 carry is at most1; since w≤6, exitCarry (w::K).reverse 0=0. Applying the complete phase12 equation Q13=phase12Prefix (0::4::W) yields Q13.fourth=w+1, hence6 or7.

This conclusion concerns the original Q13 from the preserved trace. The nonzero first four coefficients reject every shorter Q13 case.

## The complete phase14 word forces reverse carry0

The preserved trace fixes Q13.head2 and second4. Therefore Q13=2::4::5::f::H for f=6 or7. Let c=exitCarry H.reverse 0. The actual bound gives c≤1, so exitCarry (f::H).reverse 0=0 and

    Q14 = aligned Q13 0 0
        = 4::8::10::j::aligned H 0 0,
    j=2*f+c, 12≤j≤15.

Keep the full phase14 equation:

    phase14Prefix Q14 = (11::B)++[16].

Its length forces B to contain at least three coefficients. If B=b0::b1::b2::B3, the fourth output position gives b2=(j+1)%10+1≤7. The actual exitCarry B3.reverse 1 is at most1; hence exitCarry (b2::B3).reverse 1=0. This is precisely exitCarry B.tail.tail.reverse 1=0. B3 may be empty: exitCarry [] 1=1 still makes (b2+1)/10=0, so no empty-tail shortcut is used.

## The same B must have reverse carry1

The original phase14 third-cell state uses Q13.second4, Q13.third5 and the already established reverse-tail inlet0 carry0. Its accepted state table forces this same B.second9.

The accepted TwelveOneSourceSecondState has only one row with first coordinate9, namely (9,1,0,6,0,3). In the preserved physical trace its second coordinate is exitCarry B.tail.tail.reverse 1. Thus that same quantity equals1, contradicting the full phase14 conclusion0.

The proof excludes D.second9 under F.head16. It does not claim a complete F16 branch exclusion or realization of any remaining scalar row.

## Preventive source normalization

The author retained the earlier 5ef2 and413c sources as unexecuted history. Seven short-list simplification sites were normalized before this review. The review identified one dependent-case witness: after cases hword : Q13, the terminal existential equality is reflexive. The final source uses rfl at that site. All16 declaration headers, imports, options and two audits remain unchanged. No observed compiler failure is attributed to these preventive changes.
