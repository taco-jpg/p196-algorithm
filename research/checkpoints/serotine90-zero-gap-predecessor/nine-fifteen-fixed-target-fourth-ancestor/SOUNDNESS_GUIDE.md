# Actual-row soundness of the fixed-target carry certificate

Source: 234f7aeaa514df3b858cae14fcdfc8c30afd19aa.
Original packet: bf93aaa82320f4f6964f596338bc5f9414f0ccc4. Exact deterministic-substitution correction: 76794a317613411fb9d10e10a658fa40bc343162. Public types 和 mathematics are unchanged.
Status: complete source, native pending. This guide explains the source; it introduces no additional theorem or broader claim.

## State semantics

The17-argument core has the SAME rows q47 → a48 → b48 → p48 → T48 with clocks G/NG/NG/NG 和 all full finite joins. Write c_r(t)=carry r t. At cut i, actualStack is:

| State field | Actual value |
| --- | --- |
| previous | q(i−1) |
| qLow / qHigh | c_q(i) / c_q(47−i) |
| aLow / aHigh | c_a(i) / c_a(48−i) |
| bLow / bHigh | c_b(i) / c_b(48−i) |
| pLow / pHigh | c_p(i) / c_p(48−i) |

The state is a function of the supplied physical rows. No existentially chosen carry replaces an actual cut. The proof advances columns1–22, so every use has 1≤i<47.

## Physical column → finite cell → actual next state

In physical_transfer, x=q(i), zq=c_q(47−(i+1)), 和 za,zb,zp are the a,b,p cuts at48−(i+1). Admissibility 和 carry_bounded give x≤18 和 zq,za,zb,zp≤1, exactly the ranges checked by the table.

The scalar intermediate rows are:

    A = (x+s.qLow)%10 + (s.previous+s.qHigh)%10
    B = (A+s.aLow)%10 + (A+za)%10
    P = (B+s.bLow)%10 + (B+zb)%10

The source derives hA:a(i)=A, hB:b(i)=B 和 hP:p(i)=P from the SAME full joins.

The growing q reflection is delayed by one coefficient. folded_emission_overflow gives the reflected digit at47−i. Since i≥1, this is an old-width position. Symmetry gives q(47−i)=q(i−1). Hence the reflected digit is exactly (s.previous+s.qHigh)%10. It uses the CURRENT high cut c_q(47−i), not the next cut zq.

The nongrowing a,b,p reflections align with the current coefficient. The arithmetic identity48−1−i=48−(i+1) converts folded_emission_no_overflow into the three displayed expressions 和 the final output.

The four backward carry equations are:

    s.qHigh = (x+zq)/10
    s.aHigh = (A+za)/10
    s.bHigh = (B+zb)/10
    s.pHigh = (P+zp)/10

Together with (P+s.pLow)%10+(P+zp)%10=out, these are precisely ValidCell's five conjuncts, named hQH,hAH,hBH,hPH,hOut. No physical equation is omitted.

Four forward carry recurrences then prove hn:

    nextStack s x zq za zb zp = actualStack q a b p (i+1).

The previous coefficient becomes q(i); the low cuts advance by their quotients; the high cuts become the SAME actual inward cuts selected above. A finite table conclusion therefore becomes membership of the SAME actual four rows at the next cut.

The proof requires only this soundness direction. The table may overapproximate physical histories. No completeness theorem for the separate whole-row inverse enumerator is assumed.

## Initialization 和 branch filter

The outer target coefficient9 和 the actual NG terminal equations force:

| Row | coefficient0 | low cut1 | inward high cut |
| --- | ---: | ---: | ---: |
| p | 4 | 0 | 1 |
| b | 2 | 0 | 0 |
| a | 1 | 0 | 0 |

The qG outer equation 和 q0>0 force q0=10 和 c_q1=1. The bit c_q46 is0 or1. Hence cut1 is one of:

    (10,1,0,0,0,0,0,0,1)
    (10,1,1,0,0,0,0,0,1)

At column1 alone, needNine=true adds P=9. This is justified by hP 和 the public input p1=9. All later needNine values are false; no later p coefficient is silently fixed.

## Certificate indices

- first_certificate: column1, cut1→cut2, output9, with the coefficient-nine filter.
- prefix_certificate: columns2–13, ending at cut14.
- stable_certificate: the130-state table preserves itself under9; used at columns14–16 only.
- suffix_certificate: columns17–22, outputs4,8,7,5,9,13.
- final_cuts_equal: every cut23 state has pLow=pHigh.

certificate_at selects these22 certificates. The bounded induction proves membership at cuts1–23. Column0 is used for initialization; column23 is used for the central contradiction. The full48-entry target remains a public hypothesis.

The20 literal tables contain336 distinct states. The source binding is29bd85697008347ef3b863d092d91cd56d9453a3; generator d6156025061ac5ea56aa84107d66633d7a1fe46b; data7ed87bd5b0b2e242caedb8802e55e0b3a4546560. All396,112 bounded forward cells agree with the independent inverse scalar construction. This arithmetic evidence does not replace pending kernel acceptance.

## Terminal contradiction

The last six states have forms, h∈{0,1}:

    (6,0,h,1,1,0,1,1,1)
    (11,1,h,0,0,0,0,0,0)
    (15,1,h,1,1,0,1,1,1)

Thus c_p23=c_p25. Let x=p23,u=c_p23,v=c_p24. Actual central recurrences give:

    v = (x+u)/10
    u = (x+v)/10

The bounded omega proof gives u=v. Consequently the actual central output is2*((x+u)%10), which cannot be11. Neither q-centre parity nor an invented central condition is used.

## Deriving the earlier clocks

The20-argument public endpoint reuses accepted nine_nine_ten_nine_two_predecessor_structure exactly once.

The bG alternative has width47. Its retained correlated entry/profile places actualPair at one of the three allowed inlets of the six-state G/NG nine table. pair_physical_transfer uses the same delayed reflection calculation. The fixed4,8,7,5 suffix has frontiers8,8,4,0, ruling out bG.

For bNG, accepted coefficient-nine support fixes b's prefix2,4,17. If a were growing, its coefficient0 would be11. This deduction uses BOTH the outer emission 和 the reflected terminal equation1=(a0+c_a(L−1))/10: the low emission alone would not exclude a0=1. Output4 then forces a1=2 or11; its next delayed digit is at most3, preventing output17. Therefore aNG.

The aNG outer equation gives a0=1. No positive NG row can emit outer1, forcing qG. Width equalities yield47/48/48/48, 和 the public endpoint applies the17-argument core. No earlier clock or width has been assumed in the generic endpoint.

## Scope

The statement fixes j17,L48 和 suffix4,8,7,5,9,13,11. Both p fourth alternatives4/9 are retained. CG's alternate4,17,16,5,9,13,2 target 和 j47 qNG/aNG/bG/pNG control are outside the theorem. No uniform9/15, all-j, all-suffix, actual196 occurrence, or P196 resolution is asserted.

The source remains unchanged. No controller, native run, replay, ref mutation, log acquisition, or payload acquisition accompanies this guide.
