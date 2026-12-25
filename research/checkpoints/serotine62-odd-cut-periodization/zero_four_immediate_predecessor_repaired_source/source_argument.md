# Exact immediate predecessor of the zero-four fourth branch

Status: SOURCE_ONLY_UNCOMPILED. The Lean source and full imported audit are saved; no kernel acceptance is claimed.

Let P be admissible of width K >= 4, and U = nextColumns P K. Assume U begins 1,7,10 and U3 <= 3. The same actual P and U are retained throughout.

Nongrowth cannot emit outer coefficient 1: the positive outer coefficient a and actual reflected carry h satisfy (a+h)/10=0, so a%10+(a+h)%10 >= 2. Thus the transition grows. The original outer growth equation forces P0=10.

Write b=P1, c=P2, d=P3, h_i=carry P(K-i). The original growth equations give:

- 7 = (b+1)%10 + (10+h1)%10, with h1=(b+h2)/10; hence b=6 or 15.
- 10 = (c+(b+1)/10)%10 + (b+h2)%10, with h2=(c+h3)/10; hence c=4 or 13.
- U3 = (d+(c+(b+1)/10)/10)%10 + (c+h3)%10, with h3=(d+h4)/10.

If c=4 the last sum is at least 4. Therefore c=13. Its delayed digit is 3+h3, so U3<=3 forces h3=0 and (d+1)%10=0. The admissible bound d<=18 gives d=9. Then h3=(9+h4)/10 gives h4=0. Thus U3=3 and the two predecessor prefixes are [10,6,13,9] or [10,15,13,9].

This necessary condition does not assert that every listed prefix extends to a full admissible history. It removes U3=1 and U3=2 from the separate same-word zero-four past/future theorem once both sources are accepted and the actual predecessor is supplied. That composition and any canonical actual196 age/width transport remain separate obligations.

The sole import is accepted Foundation ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57. No inverse/orbit census is run. No other incoming lane is modified. Source ownership was announced as event5887 after bounded existing-API no-match5871.
