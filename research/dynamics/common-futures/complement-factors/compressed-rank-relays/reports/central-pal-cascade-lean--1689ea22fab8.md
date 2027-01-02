# Central-block same-future and palindrome-lag cascade

The two input aliases are from the independently verified [adjacent-block alias packet](../pal-rank-swap-growth/adjacent-block-alias.md) and original `AdjacentBlockAlias.lean`. This module extends that actual common-next identity through the four pal-lag roles.

For every v,m≥6 define

    U=10^(2v+m+2), W=10^v(10^m−1),
    poly(A,B)=A(U+1)+BW.

The unequal-width nonpalindromic sources poly(29,3212) and poly(110,10090) share their actual original reverse-add successor Y1=poly(121,12089). Source widths are u+2 and u+3, respectively, with u=2v+m+2.

There are four genuine literal palindromic quotients P_i:

    P1=poly(11,1099)
    P2=poly(22,2188)
    P4=poly(44,4366)
    P8=poly(88,8722).

All 10P_i are positive nonpalindromic sources of width u+3. Write Y_i=11P_i. The nine independently checked actual original step identities are

    poly(29,3212) → Y1
    poly(110,10090) → Y1
    10P1 → Y1 → Y2
    10P2 → Y2 → Y4
    10P4 → Y4 → Y8
    10P8 → Y8.

Every displayed source and intermediate/target state (the ten numerals other than the four P_i themselves) is nonpalindromic. The Y_i literal coefficients are respectively (121,12089), (242,24068), (484,48026), (968,95942).

The original block reversal proof normalizes the middle factor B(10^m−1) into the actual high block B−1 and low block 10^m−B, surrounded by the true outer caps. For a-digit A and (a+2)-digit B under the stated exact width bounds it proves

    reverse10 poly(A,B)
      = poly(paddedReverse a A, 10^(a+2)−paddedReverse (a+2)(B−1)).

Consequently each step is a literal numeric equality; no abstract folded-word surrogate is used. Underlying P_i are genuinely palindromic, while their trailing-zero source representatives 10P_i are not.

`CentralPalCascade.lean` exact source SHA `31bea0c0671874815ef28fba88f8c71274271cbc` independently passed hash-matched strict Lean 4.19, warnings-as-errors, and the official kernel checker (exit 0). All four printed endpoints (`poly_rev`, `pal_Ps`, `cascade_steps`, `cascade_safe`) use only `propext, Quot.sound`. The dependency is the verified `IndependentGapRankRelay` original factor reversal and its `CompressedRankBridge` block pack.

This gives actual safe component joins across the two differently sized first sources and the four fixed-width pal-lag roles. It does not establish a growing rank return to this family, an unbounded component, or a decimal Lychrel seed.
